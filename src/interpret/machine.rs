//! The hierarchical interpreter.

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::fmt;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

use compact_str::CompactString;

use super::domain::{Taken, effective_domain, substitute};
use super::{
    ActionRef, Available, Blocked, By, Candidate, Configuration, Diagnosis, Env, Event,
    GuardContext, Micro, Microstep, Outcome, Phase, Produced, Raised, Shown, Snapshot, StepError,
    StepResult, Verdict, Written, check, content,
};
use crate::model::{HistoryKind, StateKind};
use crate::resolve::entry_exit::{Enter, initial_of, may_overlap, real_kids};
use crate::resolve::index::IndexTables;
use crate::resolve::{
    ActionId, Domain, EventDescriptor, Fingerprint, IrError, IrIndex, IrTable, ResolveLimits,
    ResolvedChart, ResolvedState, ResolvedTransition, StateId, TransitionId,
};

/// A pair of active states and history records, by position.
pub(super) type Pair = (BTreeSet<usize>, BTreeMap<usize, BTreeSet<usize>>);

/// A transition selected in one atomic state.
#[derive(Debug, Clone, Copy)]
struct Cand {
    /// The transition. A transition inherited by several active states is
    /// one id, so it is recognised as one.
    transition: TransitionId,
    /// The state that defines the transition.
    source: usize,
    /// The domain the microstep exits from and enters below: `None` when
    /// the row exits nothing, `Some(None)` for the chart root, `Some(Some(d))`
    /// for the state at `d`. For a row through a history state it is the
    /// domain Appendix D's `getTransitionDomain` takes from the effective
    /// targets (see [`effective_domain`]), so it is computed once, when the
    /// candidate is selected, before the microstep's exits change any
    /// record.
    domain: Option<Option<usize>>,
}

/// The verdicts a selection asks and the transitions it takes, one slot per
/// transition of the chart, so that a selection hashes nothing and allocates
/// nothing: a slot holds for the selection whose stamp it carries, and a new
/// stamp clears every slot at once.
#[derive(Debug)]
struct Marks {
    /// For each transition, the stamp of the selection that asked it and
    /// the verdict it gave.
    asked: Vec<(u32, Verdict)>,
    /// For each transition, the stamp of the selection that took it.
    taken: Vec<u32>,
    /// The stamp of the selection in progress; no slot carries it before
    /// the selection marks it.
    stamp: u32,
}

impl Marks {
    /// The marks of a chart of `transitions` transitions, none set.
    fn new(transitions: usize) -> Self {
        Self {
            asked: vec![(0, Verdict::Holds); transitions],
            taken: vec![0; transitions],
            stamp: 0,
        }
    }

    /// Begin a selection: a stamp no slot carries. When the stamps run out,
    /// every slot is cleared once and they start again.
    fn begin(&mut self) {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.asked.iter_mut().for_each(|slot| slot.0 = 0);
            self.taken.iter_mut().for_each(|slot| *slot = 0);
            self.stamp = 1;
        }
    }

    /// The verdict this selection asked of `transition`, if it asked it.
    fn asked(&self, transition: TransitionId) -> Option<Verdict> {
        self.asked
            .get(transition.index())
            .filter(|slot| slot.0 == self.stamp)
            .map(|slot| slot.1)
    }

    /// Keep the verdict this selection asked of `transition`.
    fn ask(&mut self, transition: TransitionId, verdict: Verdict) {
        if let Some(slot) = self.asked.get_mut(transition.index()) {
            *slot = (self.stamp, verdict);
        }
    }

    /// Mark `transition` taken by this selection: true when it was not.
    fn take(&mut self, transition: TransitionId) -> bool {
        match self.taken.get_mut(transition.index()) {
            Some(slot) if *slot == self.stamp => false,
            Some(slot) => {
                *slot = self.stamp;
                true
            }
            None => false,
        }
    }
}

/// The marks a run holds, lent by its machine and given back when the run
/// ends, so that the calls of one machine reuse them; a call that finds none
/// free, as when several threads step one machine at once, builds its own.
struct Lease<'r> {
    pool: &'r Mutex<Vec<Marks>>,
    marks: Option<Marks>,
}

impl<'r> Lease<'r> {
    /// Marks from `pool`, or new ones for a chart of `transitions`.
    fn of(pool: &'r Mutex<Vec<Marks>>, transitions: usize) -> Self {
        let lent = pool.try_lock().ok().and_then(|mut free| free.pop());
        Self {
            pool,
            marks: Some(lent.unwrap_or_else(|| Marks::new(transitions))),
        }
    }
}

impl Drop for Lease<'_> {
    fn drop(&mut self) {
        if let (Some(marks), Ok(mut free)) = (self.marks.take(), self.pool.lock()) {
            free.push(marks);
        }
    }
}

/// The entry of the chart that holds an index, for a refusal that names it.
#[derive(Debug, Clone, Copy)]
pub(super) enum Holder {
    /// The chart itself.
    Chart,
    /// The state at this position.
    State(usize),
    /// This transition.
    Transition(TransitionId),
}

/// The refusal of an index outside `table`, naming the entry that holds it.
pub(super) fn out_of_range(table: IrTable, index: usize, holder: Holder) -> StepError {
    let (state, transition) = match holder {
        Holder::Chart => (None, None),
        Holder::State(s) => (Some(state_id(s)), None),
        Holder::Transition(t) => (None, Some(t)),
    };
    StepError::Ir(IrError::OutOfRange {
        table,
        index: position(index),
        state,
        transition,
    })
}

/// A position as the IR's ids store it.
fn position(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

/// The id of the state at position `i`.
fn state_id(i: usize) -> StateId {
    StateId::new(position(i))
}

/// The configuration of the active states `active` and the history records
/// `history`, positions in `ir`, written out as ids, or the refusal of a
/// position outside the chart.
pub(super) fn write_ids(
    ir: &ResolvedChart,
    active: &BTreeSet<usize>,
    history: &BTreeMap<usize, BTreeSet<usize>>,
) -> Result<Configuration, StepError> {
    note_view_built();
    let id = |i: usize| {
        note_view_id();
        ir.state(state_id(i))
            .map(|state| state.id.clone())
            .ok_or_else(|| out_of_range(IrTable::States, i, Holder::Chart))
    };
    let active = active
        .iter()
        .map(|&i| id(i))
        .collect::<Result<Vec<_>, _>>()?;
    let history = history
        .iter()
        .map(|(&h, rec)| {
            let recorded = rec.iter().map(|&i| id(i)).collect::<Result<Vec<_>, _>>()?;
            Ok((id(h)?, recorded))
        })
        .collect::<Result<BTreeMap<_, _>, StepError>>()?;
    Ok(Configuration { active, history })
}

/// The answer to one row: its verdict, and whether an evaluator's error
/// stands behind it, which only
/// [`Limits::guard_errors_as_false`](super::Limits::guard_errors_as_false)
/// takes as a false answer.
#[derive(Debug, Clone, Copy)]
struct Answer {
    verdict: Verdict,
    failed: bool,
}

impl Answer {
    /// The answer of a row whose guard and quorum answered.
    fn of(verdict: Verdict) -> Self {
        Self {
            verdict,
            failed: false,
        }
    }
}

/// Ask one row's guard, then, when it holds or there is none, its quorum,
/// with a context that shows the configuration `shown`. The context answers
/// whether a state is active from `positions`, the positions of the active
/// states of that configuration with the machine's index, when the caller
/// holds them. An evaluator's error refuses the call as [`StepError::Guard`],
/// or under
/// [`Limits::guard_errors_as_false`](super::Limits::guard_errors_as_false)
/// blocks the row as a false answer would, the answer marked failed.
fn ask(
    ir: &ResolvedChart,
    env: &Env<'_>,
    transition: TransitionId,
    row: &ResolvedTransition,
    event: Option<&Event>,
    shown: Shown<'_>,
    positions: Option<(&BTreeSet<usize>, &IrIndex<'_>)>,
) -> Result<Answer, StepError> {
    let as_false = env.limits.guard_errors_as_false();
    let mut ctx = GuardContext::showing(event, shown, transition, row.source, row.quorum);
    if let Some((active, index)) = positions {
        ctx = ctx.with_positions(active, index);
    }
    if let Some(id) = row.guard_id {
        let text = ir.guard(id).ok_or_else(|| {
            out_of_range(IrTable::Guards, id.index(), Holder::Transition(transition))
        })?;
        let blocked = Verdict::Blocked(Blocked::Guard {
            transition,
            guard: id,
        });
        match env.guards.holds(id, text, &ctx) {
            Ok(true) => {}
            Ok(false) => return Ok(Answer::of(blocked)),
            Err(_) if as_false => {
                return Ok(Answer {
                    verdict: blocked,
                    failed: true,
                });
            }
            Err(error) => {
                return Err(StepError::Guard {
                    transition,
                    guard: Some(id),
                    error,
                });
            }
        }
    }
    if let Some(required) = row.quorum {
        let blocked = Verdict::Blocked(Blocked::Quorum {
            transition,
            required,
        });
        match env.guards.quorum_met(transition, required, &ctx) {
            Ok(true) => {}
            Ok(false) => return Ok(Answer::of(blocked)),
            Err(_) if as_false => {
                return Ok(Answer {
                    verdict: blocked,
                    failed: true,
                });
            }
            Err(error) => {
                return Err(StepError::Guard {
                    transition,
                    guard: None,
                    error,
                });
            }
        }
    }
    Ok(Answer::of(Verdict::Holds))
}

/// The event a selection queues for each evaluator error it takes as false.
const ERROR_EXECUTION: &str = "error.execution";

/// Whether the row waits for its timer: it has a delay and no event, so it is
/// never selected as an eventless transition and is taken only when the
/// caller fires it ([`Machine::fire`]).
fn waits(row: &ResolvedTransition) -> bool {
    row.descriptors.is_empty() && row.delay.is_some()
}

/// Whether every event the descriptors `b` take is taken by the
/// descriptors `a`. An empty list is eventless: it covers an empty list and
/// nothing else.
fn covers(a: &[EventDescriptor], b: &[EventDescriptor]) -> bool {
    if a.is_empty() || b.is_empty() {
        return a.is_empty() && b.is_empty();
    }
    b.iter().all(|d| {
        a.iter().any(|c| match d {
            EventDescriptor::Any => *c == EventDescriptor::Any,
            EventDescriptor::Prefix(name) => c.matches(name),
        })
    })
}

/// The descriptors that take the event `name`: the name itself and each part
/// of it that ends before a `.`, as [`EventDescriptor::matches`] reads them.
fn names_taking(name: &str) -> impl Iterator<Item = &str> {
    name.match_indices('.')
        .filter_map(move |(i, _)| name.get(..i))
        .chain(std::iter::once(name))
}

/// The rows [`Machine::available`] found to hold for the state it lists, kept
/// for its shadow test: whether one is eventless, whether one takes every
/// event, and each other one under each name among its descriptors. A row
/// that covers another takes each of that one's events, so it is kept under
/// a name that takes each of its descriptors: the test reads only the rows
/// kept under the names that take one descriptor, the one with the fewest
/// such rows, not every row that holds.
#[derive(Default)]
struct Holding<'r> {
    eventless: bool,
    any: bool,
    by_name: HashMap<&'r str, Vec<&'r ResolvedTransition>>,
}

impl<'r> Holding<'r> {
    /// Keep `row`, which holds.
    fn push(&mut self, row: &'r ResolvedTransition) {
        if row.descriptors.is_empty() {
            self.eventless = true;
        } else if row.descriptors.contains(&EventDescriptor::Any) {
            self.any = true;
        } else {
            for name in row.descriptors.iter().filter_map(EventDescriptor::name) {
                self.by_name.entry(name).or_default().push(row);
            }
        }
    }

    /// Whether a row kept covers `row`, as [`covers`] reads it.
    ///
    /// Only the rows kept under the names that take the descriptor of `row`
    /// with the fewest of them are tested, so a row that shares its first
    /// name with many rows kept, and adds a name none of them takes, is
    /// tested against none.
    fn shadows(&self, row: &ResolvedTransition) -> bool {
        if row.descriptors.is_empty() {
            return self.eventless;
        }
        if self.any {
            return true;
        }
        let mut fewest: Option<(usize, &str)> = None;
        for d in &row.descriptors {
            // Only a row that takes every event covers one that does.
            let Some(name) = d.name() else {
                return false;
            };
            let kept: usize = names_taking(name)
                .map(|n| {
                    note_select_step();
                    self.by_name.get(n).map_or(0, Vec::len)
                })
                .sum();
            if kept == 0 {
                return false;
            }
            if fewest.is_none_or(|(least, _)| kept < least) {
                fewest = Some((kept, name));
            }
        }
        let Some((_, rarest)) = fewest else {
            return false;
        };
        names_taking(rarest).any(|name| {
            self.by_name.get(name).is_some_and(|kept| {
                kept.iter()
                    .inspect(|_| note_select_step())
                    .any(|earlier| covers(&earlier.descriptors, &row.descriptors))
            })
        })
    }
}

/// The states of a row's entry set that have none of their children in it,
/// in document order; a history target is listed as itself.
fn entry_leaves(index: &IrIndex<'_>, row: &ResolvedTransition) -> Vec<StateId> {
    let entry: HashSet<StateId> = row.exit_entry.entry.iter().copied().collect();
    row.exit_entry
        .entry
        .iter()
        .copied()
        .filter(|&e| !index.children(e).iter().any(|c| entry.contains(c)))
        .collect()
}

/// Whether the active state at `i` selects transitions: an atomic or a final
/// state with no active child. A history pseudo-state, or a compound state
/// none of whose children is active, selects nothing. A position outside the
/// state table is refused.
fn selects(
    ir: &ResolvedChart,
    index: &IrIndex<'_>,
    active: &BTreeSet<usize>,
    i: usize,
) -> Result<bool, StepError> {
    let state = ir
        .state(state_id(i))
        .ok_or_else(|| out_of_range(IrTable::States, i, Holder::Chart))?;
    Ok(matches!(state.kind, StateKind::Atomic | StateKind::Final)
        && !index
            .children(state_id(i))
            .iter()
            .any(|k| active.contains(&k.index())))
}

/// The identity of the next machine built, so that a configuration held by
/// position is read by the machine that checked it alone.
static NEXT_MACHINE: AtomicU64 = AtomicU64::new(0);

/// A held configuration that another machine checked.
const OTHER_MACHINE: &str = "a configuration another machine holds";

/// A configuration a [`Machine`] checked, held by the positions of its
/// states in the chart: what [`Machine::hold`] and
/// [`Machine::hold_snapshot`] return, and what [`Machine::step_held`] takes
/// and gives back.
///
/// A step from it runs no check of the configuration and writes no id, so a
/// caller that steps one machine through many steps has each configuration
/// checked once, when it is held, and written out as ids only when it asks
/// ([`Machine::configuration_of`], [`Machine::snapshot_of`]), at the edge
/// where it stores or sends it. Its fields are private, so no caller can
/// change what the machine checked; only the machine that checked it reads
/// it, and every other machine refuses it as
/// [`StepError::Configuration`].
///
/// A configuration is held only on a chart the full tier of the check
/// admits ([`ResolvedChart::check_with`], under the limits the machine was
/// built with). On such a chart every configuration a step returns passes
/// the check ([`check`](Machine::check)), since a microstep that would
/// enter an illegal one is refused as [`StepError::IllegalEntry`]. The
/// first call that holds one ([`Machine::hold`], [`Machine::hold_snapshot`],
/// [`Machine::initial_held`]) runs that tier once, linear in the chart.
/// Each such call refuses a chart the tier refuses, as [`StepError::Ir`].
/// The reason: on a chart only the structural tier admits, a step may
/// return a configuration the next check refuses, and a held step runs no
/// check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeldConfiguration {
    machine: u64,
    active: BTreeSet<usize>,
    history: BTreeMap<usize, BTreeSet<usize>>,
}

/// What [`Machine::step_held`] and [`Machine::initial_held`] return: a
/// [`StepResult`] whose configuration is held by position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HeldStep {
    /// The configuration after the macrostep, held by position.
    pub held: HeldConfiguration,
    /// The actions to run, in order.
    pub actions: Vec<ActionRef>,
    /// What the external event did.
    pub outcome: Outcome,
    /// The active top-level final state, when the configuration is halted.
    pub halted: Option<StateId>,
    /// What blocked the transitions that matched the external event, in the
    /// order they were tried.
    pub blocked: Vec<Blocked>,
    /// The microsteps, in order, as [`StepResult::microsteps`] records them.
    pub microsteps: Vec<Microstep>,
}

impl HeldStep {
    /// Whether the external event fired a transition ([`Outcome::Taken`]).
    pub fn fired(&self) -> bool {
        self.outcome == Outcome::Taken
    }
}

/// What [`Machine::step_lean`] returns: what [`StepResult`] holds but the
/// microsteps.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanStepResult {
    /// The configuration after the macrostep.
    pub configuration: Configuration,
    /// The actions to run, in order.
    pub actions: Vec<ActionRef>,
    /// What the external event did.
    pub outcome: Outcome,
    /// The active top-level final state, when the configuration is halted.
    pub halted: Option<StateId>,
    /// What blocked the transitions that matched the external event, in the
    /// order they were tried.
    pub blocked: Vec<Blocked>,
}

impl LeanStepResult {
    /// Whether the external event fired a transition ([`Outcome::Taken`]).
    pub fn fired(&self) -> bool {
        self.outcome == Outcome::Taken
    }
}

/// What the machine finds of one row, or of the chart's initial entry, the
/// first time a call needs it, and keeps: the compound states its entry set
/// enters by default ([`Entering::defaults_of`]), the leaves of its entry set
/// ([`entry_leaves`]), and whether its targets can stand for a state and one
/// below it ([`may_overlap`]). Each is a function of the row alone.
#[derive(Debug, Default)]
struct Facts {
    by_default: OnceLock<Box<[usize]>>,
    leaves: OnceLock<Box<[StateId]>>,
    may_overlap: OnceLock<bool>,
}

/// The facts of each row of `ir`, then of its initial entry, from `cell`,
/// whose table is built at the first read.
fn facts_table<'a>(cell: &'a OnceLock<Box<[Facts]>>, ir: &ResolvedChart) -> &'a [Facts] {
    cell.get_or_init(|| {
        (0..=ir.transitions.len())
            .map(|_| Facts::default())
            .collect()
    })
}

/// The most active states a selection reads whole, without the lookup of
/// the states whose rows take the event (`Takers`).
const READ_WHOLE: usize = 32;

/// The states whose own rows can take an event, by what their descriptors
/// name, so that a selection for an event no row takes reads no active
/// state, and one for an event the rows of a single state take reads only
/// the active states of that state's subtree. Each list holds positions in
/// document order, each once.
#[derive(Debug, Default)]
struct Takers {
    /// For each name a descriptor of a row gives, the states with such a row.
    by_name: HashMap<CompactString, Box<[usize]>>,
    /// The states with a row whose descriptor is `*`.
    any: Box<[usize]>,
    /// The states with an eventless row that does not wait for a timer.
    eventless: Box<[usize]>,
}

/// The active states a selection reads, from [`Takers::of`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Takes {
    /// None: no state has a row that takes the event.
    Nothing,
    /// The active states of the subtree of the one state at this position
    /// with rows that take the event.
    Below(usize),
    /// Every active state.
    All,
}

impl Takers {
    /// The lists of `ir`, from the rows each state lists as its own, as
    /// [`ResolvedChart::effective_transitions`] reads them, in one pass over
    /// the states in document order.
    fn build(ir: &ResolvedChart) -> Self {
        let mut by_name: HashMap<CompactString, Vec<usize>> = HashMap::new();
        let (mut any, mut eventless) = (Vec::new(), Vec::new());
        let push = |list: &mut Vec<usize>, s: usize| {
            if list.last() != Some(&s) {
                list.push(s);
            }
        };
        let own = ir.states.iter().enumerate().flat_map(|(s, state)| {
            state
                .transitions
                .iter()
                .filter_map(move |&t| ir.transition(t).map(|row| (s, row)))
        });
        for (s, row) in own {
            if row.descriptors.is_empty() {
                if !waits(row) {
                    push(&mut eventless, s);
                }
                continue;
            }
            for d in &row.descriptors {
                match d {
                    EventDescriptor::Any => push(&mut any, s),
                    EventDescriptor::Prefix(name) => {
                        push(by_name.entry(name.clone()).or_default(), s);
                    }
                }
            }
        }
        Self {
            by_name: by_name
                .into_iter()
                .map(|(name, list)| (name, list.into_boxed_slice()))
                .collect(),
            any: any.into_boxed_slice(),
            eventless: eventless.into_boxed_slice(),
        }
    }

    /// The active states a selection for `event` (`None` for eventless rows)
    /// reads: a row that takes it belongs to a state of these lists, and is
    /// read only from that state or an active state below it. The name's
    /// lists are found by a lookup per name that takes it ([`names_taking`]),
    /// and each is read up to its second state, which differs from its
    /// first, so the work is linear in the name, not in the chart.
    fn of(&self, event: Option<&str>) -> Takes {
        let mut one = None;
        let mut many = false;
        let mut read = |list: &[usize]| {
            for &s in list {
                match one {
                    _ if many => return,
                    None => one = Some(s),
                    Some(o) if o == s => {}
                    Some(_) => many = true,
                }
            }
        };
        match event {
            None => read(&self.eventless),
            Some(name) => {
                read(&self.any);
                for taking in names_taking(name) {
                    if let Some(list) = self.by_name.get(taking) {
                        read(list);
                    }
                }
            }
        }
        match (one, many) {
            (_, true) => Takes::All,
            (Some(s), false) => Takes::Below(s),
            (None, false) => Takes::Nothing,
        }
    }
}

/// The run [`Machine::mover`] keeps for the moves of the reachability
/// search.
pub(super) struct Mover<'r> {
    run: Run<'r>,
}

impl Mover<'_> {
    /// The pair after one microstep that takes `transition` alone from
    /// `pair`, with no guard asked and nothing settled after it, for
    /// [`reachable`](super::reachable). The run starts each move from
    /// `pair` with nothing queued, no action and no transition taken, as a
    /// run built for the move does.
    pub(super) fn move_pair(
        &mut self,
        pair: &Pair,
        transition: TransitionId,
    ) -> Result<Pair, StepError> {
        let run = &mut self.run;
        run.active.clone_from(&pair.0);
        run.history.clone_from(&pair.1);
        run.queue.clear();
        run.actions.clear();
        run.trace.clear();
        run.microsteps.clear();
        run.produced_at.clear();
        run.micro = 0;
        run.view = None;
        let row = run
            .ir
            .transition(transition)
            .ok_or_else(|| out_of_range(IrTable::Transitions, transition.index(), Holder::Chart))?;
        let cand = Cand {
            transition,
            source: row.source.index(),
            domain: run.domain(transition, row)?,
        };
        run.microstep(&[cand], None)?;
        Ok((
            std::mem::take(&mut run.active),
            std::mem::take(&mut run.history),
        ))
    }
}

/// The interpreter for one chart: the chart, owned or borrowed, and the
/// tables of the index of its hierarchy.
///
/// `C` is anything that borrows a [`ResolvedChart`]: `&ResolvedChart` to
/// borrow it, `ResolvedChart` or `Arc<ResolvedChart>` to own it, so that a
/// machine can be kept in a registry beside others or moved to another
/// thread. Its `borrow` must return the same chart on every call (see
/// [`Machine::try_new`]). Building a `Machine` checks the chart and indexes
/// it, each linear in the chart; build one and reuse it. Each call then reads
/// the index over the tables it holds, in O(1). What the machine finds of
/// the chart's rows and states the first time a call needs it, it keeps for
/// the calls after: the states each row's entry enters by default and the
/// leaves of its entry set, each a part of the entry set the chart stores
/// for the row, the name of each state's done event, the states whose own
/// rows take each event, by the names their descriptors give (at the first
/// selection in a configuration of more than 32 active states), and the
/// tables a selection marks its verdicts in, one slot per transition, lent
/// to one call at a time. So what it keeps is linear in the chart, the
/// entry sets it stores included. The first call that needs one of these
/// tables builds it.
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use scxml::interpret::{Env, Event, Machine, guards_by_text};
/// use scxml::{parse_xml, resolve};
///
/// let ir = resolve(&parse_xml(r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="draft">
///         <state id="draft"><transition event="submit" target="review"/></state>
///         <state id="review"/>
///     </scxml>
/// "#).unwrap()).unwrap();
/// let machine = Machine::try_new(&ir).unwrap();
/// let guards = guards_by_text(|_| true, |_| true);
/// let env = Env::new(&guards);
/// let start = machine.initial(&env).unwrap().configuration;
/// let next = machine.step(&start, &Event::new("submit"), &env).unwrap();
/// assert!(next.fired());
/// assert_eq!(next.configuration.active, ["review"]);
/// # }
/// ```
pub struct Machine<C> {
    chart: C,
    /// The machine's identity, which the configurations it holds carry.
    id: u64,
    tables: IndexTables,
    /// For each entry of the chart's action table, whether a plain call
    /// refuses to return it ([`content::marking`]).
    content: Vec<bool>,
    /// For each entry of the chart's action table, whether the interpreter
    /// queues its event itself ([`content::queued_event`]).
    queues: Vec<bool>,
    /// The chart's fingerprint, computed at the first snapshot or restore.
    fingerprint: OnceLock<Fingerprint>,
    /// The limits the machine checked the chart under.
    limits: ResolveLimits,
    /// The full tier of the check under `limits`, run at the first call that
    /// holds a configuration.
    full: OnceLock<Result<(), IrError>>,
    /// The marks of the selections, free between calls.
    marks: Mutex<Vec<Marks>>,
    /// The facts of each row, at its transition's position, then those of
    /// the chart's initial entry; the table is built at the first call that
    /// needs it.
    facts: OnceLock<Box<[Facts]>>,
    /// The name of the event `done.state.<id>` of each state, at its
    /// position, written at the first event of that state; the table is
    /// built at the first call that needs it.
    done: OnceLock<Box<[OnceLock<CompactString>]>>,
    /// The states whose rows take each event, built at the first selection
    /// in a configuration of more than `READ_WHOLE` active states.
    takers: OnceLock<Takers>,
}

impl<C: Borrow<ResolvedChart>> Machine<C> {
    /// Prepare to interpret `chart`, after the structural tier of its check.
    ///
    /// It runs the structural tier of [`ResolvedChart::check`] first, its
    /// rules 1 to 9 under the default [`ResolveLimits`], and returns its
    /// refusal unchanged: every index inside the table it indexes, every id
    /// present and used once, the states in pre-order, depths within the limit,
    /// children and own transitions as the states record them, kinds that
    /// agree with children, no transition on a final or history state, and
    /// initial lists inside the state table. So no walk of the machine
    /// starts on a chart whose positions do not hold together.
    ///
    /// The full tier of the check is not run: a chart whose derived fields
    /// (the domains and entry sets of its transitions, the defaults of its
    /// history states) disagree with its primary fields is run as stored.
    /// On every chart the structural tier admits, the machine never panics,
    /// and a step ends within the bounds of [`Limits`](super::Limits).
    ///
    /// The machine calls `borrow` on `chart` again in every later call, and
    /// these promises rest on its returning the chart checked here, as the
    /// standard library's implementations do (`&ResolvedChart`,
    /// `ResolvedChart`, `Box`, `Rc`, `Arc`). A `Borrow` that returns another
    /// chart voids them: the machine then reads a chart the check never saw.
    pub fn try_new(chart: C) -> Result<Self, IrError> {
        let ir: &ResolvedChart = chart.borrow();
        let limits = ResolveLimits::default();
        ir.check_structure_with(&limits)?;
        Ok(Self::build(chart, limits))
    }

    /// [`try_new`](Self::try_new) under `limits`: the check applies their
    /// depth limit, so a chart that [`resolve_with`](crate::resolve_with)
    /// built deeper than the default can be interpreted.
    pub fn try_new_with(chart: C, limits: &ResolveLimits) -> Result<Self, IrError> {
        let ir: &ResolvedChart = chart.borrow();
        ir.check_structure_with(limits)?;
        Ok(Self::build(chart, limits.clone()))
    }

    /// The machine of a chart the check admitted.
    fn build(chart: C, limits: ResolveLimits) -> Self {
        note_machine_built();
        let ir: &ResolvedChart = chart.borrow();
        let tables = IndexTables::new(&ir.states);
        let content = content::marking(&ir.actions);
        let queues = ir
            .actions
            .iter()
            .map(|a| content::queued_event(a).is_some())
            .collect();
        Self {
            chart,
            id: NEXT_MACHINE.fetch_add(1, Ordering::Relaxed),
            tables,
            content,
            queues,
            fingerprint: OnceLock::new(),
            limits,
            full: OnceLock::new(),
            marks: Mutex::new(Vec::new()),
            facts: OnceLock::new(),
            done: OnceLock::new(),
            takers: OnceLock::new(),
        }
    }

    /// Refuse to hold a configuration of a chart the full tier of the check
    /// refuses, with its refusal, which the machine finds once.
    pub(super) fn fully_checked(&self) -> Result<(), StepError> {
        self.full
            .get_or_init(|| self.ir().check_with(&self.limits))
            .clone()
            .map_err(StepError::Ir)
    }

    /// The chart's fingerprint, computed once.
    pub(super) fn fingerprint(&self) -> Fingerprint {
        *self.fingerprint.get_or_init(|| self.ir().fingerprint())
    }

    /// Whether [`step`](Self::step), [`fire`](Self::fire) and
    /// [`initial`](Self::initial) refuse to return the action `action` of
    /// the chart's action table, as [`StepError::NeedsContent`]: it holds,
    /// at any depth below an `<if>` branch or a `<foreach>`, a `<raise>` or
    /// a `<send>` whose target is the value `#_internal`, or it is itself a
    /// send to `#_internal` whose event is an expression or whose message is
    /// content. Its events are the caller's to report through
    /// [`begin`](Self::begin) and [`resume`](Self::resume).
    ///
    /// The marking over-approximates: a branch the caller would never take
    /// still marks its action. It is computed once, when the machine is
    /// built, in a walk linear in the action nodes. False for an id outside
    /// the table.
    pub fn needs_content(&self, action: ActionId) -> bool {
        self.content.get(action.index()).copied().unwrap_or(false)
    }

    /// The chart the machine interprets.
    pub fn ir(&self) -> &ResolvedChart {
        self.chart.borrow()
    }

    /// The facts of each row, then of the chart's initial entry.
    fn facts(&self) -> &[Facts] {
        facts_table(&self.facts, self.ir())
    }

    /// The index of the chart's hierarchy, over the tables the machine
    /// holds.
    pub(crate) fn index(&self) -> IrIndex<'_> {
        IrIndex::with_tables(&self.ir().states, &self.tables)
    }

    /// A run with nothing active yet.
    fn run<'r>(&'r self, env: &'r Env<'r>) -> Run<'r> {
        Run {
            content: &self.content,
            queues: &self.queues,
            hands_content: false,
            ir: self.ir(),
            index: self.index(),
            env,
            active: BTreeSet::new(),
            history: BTreeMap::new(),
            queue: VecDeque::new(),
            actions: Vec::new(),
            micro: 0,
            trace: Vec::new(),
            microsteps: Vec::new(),
            records: true,
            produced_at: Vec::new(),
            marks: Lease::of(&self.marks, self.ir().transitions.len()),
            facts: &self.facts,
            done: &self.done,
            takers: &self.takers,
            view: None,
        }
    }

    /// A run from `cfg`, after [`check`](Self::check), whose ids are turned
    /// into positions.
    fn run_from<'r>(&'r self, cfg: &Configuration, env: &'r Env<'r>) -> Result<Run<'r>, StepError> {
        let positions = check::checked(self.ir(), &self.index(), cfg)?;
        let mut run = self.run(env);
        run.active = positions.active;
        run.history = positions.history;
        Ok(run)
    }

    /// The configuration after entering the chart's
    /// [`initial_entry`](ResolvedChart::initial_entry), the entry set of the
    /// states of its `initial` list, and running eventless transitions to a
    /// fixpoint.
    ///
    /// The set is entered as a microstep enters a transition's (see the
    /// module's Semantics), below the root: a history state that the set
    /// holds, because the chart's `initial` names it or because a compound
    /// state's `initial` names it, is replaced by its default (its record is
    /// empty before the first step), whose actions run after the entry
    /// actions, and every parallel state above the default's targets enters
    /// all of its regions. No history state is ever active. The walk up
    /// from the default's targets ends at the root whatever domain the set
    /// stores, since the chart's initial transition has the chart itself as
    /// its domain.
    pub fn initial(&self, env: &Env<'_>) -> Result<StepResult, StepError> {
        let mut run = self.run(env);
        run.first_entry()?;
        run.settle()?;
        run.finish(Outcome::Taken, Vec::new())
    }

    /// The pair of active states and records, by position, that the chart's
    /// first entry gives, before any eventless transition, for
    /// [`reachable`](super::reachable). No action is refused.
    pub(super) fn first_pair(&self, env: &Env<'_>) -> Result<Pair, StepError> {
        let mut run = self.run(env);
        run.hands_content = true;
        run.first_entry()?;
        Ok((run.active, run.history))
    }

    /// Whether the active states at `active` hold a top-level final state.
    /// The first active position is the one read, as in a step's halt test.
    pub(super) fn halted_pair(&self, active: &BTreeSet<usize>) -> bool {
        let ir = self.ir();
        active.first().is_some_and(|&s| {
            ir.state(state_id(s))
                .is_some_and(|s| s.parent.is_none() && s.kind == StateKind::Final)
        })
    }

    /// A run that moves the pairs of [`reachable`](super::reachable) one
    /// at a time, kept for the whole search, so that each move reuses the
    /// lists the last one grew rather than building a run of its own. It
    /// records no microstep, since a move returns only its pair, and no
    /// action is refused.
    pub(super) fn mover<'r>(&'r self, env: &'r Env<'r>) -> Mover<'r> {
        let mut run = self.run(env);
        run.hands_content = true;
        run.records = false;
        Mover { run }
    }

    /// The chart's first entry alone: what [`initial`](Self::initial) takes
    /// first, before the eventless transitions and internal events that
    /// follow, which [`resume`](Self::resume) takes one at a time.
    /// `initial` is that loop with no event raised by the caller.
    ///
    /// The returned [`Micro`] holds the first configuration before any
    /// eventless transition, and the entry's ordered actions, an action
    /// [`needs_content`](Self::needs_content) marks among them, for the
    /// caller to run before it resumes. It is the one way to start a chart
    /// whose first entry runs content that raises below an `<if>` or a
    /// `<foreach>`.
    pub fn begin_initial(&self, env: &Env<'_>) -> Result<Micro, StepError> {
        let mut run = self.run(env);
        run.hands_content = true;
        run.first_entry()?;
        run.into_micro(Outcome::Taken, Vec::new())
    }

    /// One macrostep for one external event.
    ///
    /// Conflicts between the transitions enabled in different atomic states
    /// are resolved by the W3C rule. Taking the enabled transitions in
    /// selection order, a transition is dropped when an earlier kept one
    /// exits a state it would also exit and its source is not a descendant of
    /// that one's source (the earlier, document-order transition wins).
    /// Otherwise, if its source is a descendant, it replaces the earlier ones
    /// it overlaps (the more specific transition wins). Transitions with
    /// disjoint exit sets, as in separate parallel regions, all fire.
    ///
    /// A step is [`begin`](Self::begin) followed by
    /// [`resume`](Self::resume) until it answers `None`, with no event raised
    /// by the caller: it is exact only when no guard reads what an action of
    /// the same macrostep writes (see the module's Semantics).
    pub fn step(
        &self,
        configuration: &Configuration,
        event: &Event,
        env: &Env<'_>,
    ) -> Result<StepResult, StepError> {
        let mut run = self.run_from(configuration, env)?;
        if run.halted()? {
            return run.finish(Outcome::Halted, Vec::new());
        }
        let (cands, blocked, _) = run.select(Some(event))?;
        let outcome = if cands.is_empty() {
            Outcome::NoTransition
        } else {
            run.microstep(&cands, Some(event))?;
            Outcome::Taken
        };
        run.settle()?;
        run.finish(outcome, blocked)
    }

    /// [`step`](Self::step) without the record of each microstep: the
    /// configuration, the actions, the outcome, the halted state and what
    /// blocked the external event, each as `step` gives it. It suits a
    /// caller that reads no [`Microstep`] and asks no
    /// [`StepResult::timers`]: no microstep writes out the ids of the states
    /// it exits and enters.
    pub fn step_lean(
        &self,
        configuration: &Configuration,
        event: &Event,
        env: &Env<'_>,
    ) -> Result<LeanStepResult, StepError> {
        let mut run = self.run_from(configuration, env)?;
        run.records = false;
        if run.halted()? {
            return run.finish_lean(Outcome::Halted, Vec::new());
        }
        let (cands, blocked, _) = run.select(Some(event))?;
        let outcome = if cands.is_empty() {
            Outcome::NoTransition
        } else {
            run.microstep(&cands, Some(event))?;
            Outcome::Taken
        };
        run.settle()?;
        run.finish_lean(outcome, blocked)
    }

    /// `configuration`, checked once and held by position for
    /// [`step_held`](Self::step_held); the check is
    /// [`check`](Self::check)'s, with its refusals. A chart the full tier of
    /// the check refuses is refused first, as [`HeldConfiguration`] says.
    pub fn hold(&self, configuration: &Configuration) -> Result<HeldConfiguration, StepError> {
        self.fully_checked()?;
        let positions = check::checked(self.ir(), &self.index(), configuration)?;
        Ok(self.held(positions.active, positions.history))
    }

    /// The held configuration of positions this machine read.
    pub(super) fn held(
        &self,
        active: BTreeSet<usize>,
        history: BTreeMap<usize, BTreeSet<usize>>,
    ) -> HeldConfiguration {
        HeldConfiguration {
            machine: self.id,
            active,
            history,
        }
    }

    /// The configuration `held` holds, written out as ids, as a step returns
    /// it. A configuration another machine holds is refused.
    pub fn configuration_of(&self, held: &HeldConfiguration) -> Result<Configuration, StepError> {
        self.mine(held)?;
        let ir = self.ir();
        let id = |i: &usize| check::at(ir, *i).map(|s| s.id.clone());
        let mut history = BTreeMap::new();
        for (h, record) in &held.history {
            history.insert(id(h)?, record.iter().map(id).collect::<Result<_, _>>()?);
        }
        Ok(Configuration {
            active: held.active.iter().map(id).collect::<Result<_, _>>()?,
            history,
        })
    }

    /// The snapshot of `held`, as [`snapshot`](Self::snapshot) writes it, with
    /// no check: the machine checked it when it was held. A configuration
    /// another machine holds is refused.
    pub fn snapshot_of(&self, held: &HeldConfiguration) -> Result<Snapshot, StepError> {
        let configuration = self.configuration_of(held)?;
        Ok(Snapshot {
            fingerprint: self.fingerprint(),
            fingerprint_version: crate::resolve::FINGERPRINT_VERSION,
            active: configuration.active,
            history: configuration.history,
        })
    }

    /// Refuse a configuration another machine holds.
    fn mine(&self, held: &HeldConfiguration) -> Result<(), StepError> {
        if held.machine == self.id {
            Ok(())
        } else {
            Err(StepError::Configuration {
                reason: OTHER_MACHINE,
                state: None,
            })
        }
    }

    /// [`initial`](Self::initial), its configuration held by position. A
    /// chart the full tier of the check refuses is refused, as
    /// [`HeldConfiguration`] says.
    pub fn initial_held(&self, env: &Env<'_>) -> Result<HeldStep, StepError> {
        self.fully_checked()?;
        let mut run = self.run(env);
        run.first_entry()?;
        run.settle()?;
        run.finish_held(self.id, Outcome::Taken, Vec::new())
    }

    /// [`step`](Self::step) from a configuration this machine holds, run
    /// with no check of the configuration and with its configuration held
    /// by position. The macrostep and its result are the same as `step`'s,
    /// since a configuration is held only on a chart the full tier of the
    /// check admits ([`HeldConfiguration`]). It takes `held` by value, since
    /// the step changes it; a caller that keeps the configuration before the
    /// step clones it first. A configuration another machine holds is
    /// refused.
    pub fn step_held(
        &self,
        held: HeldConfiguration,
        event: &Event,
        env: &Env<'_>,
    ) -> Result<HeldStep, StepError> {
        self.mine(&held)?;
        let mut run = self.run(env);
        run.active = held.active;
        run.history = held.history;
        if run.halted()? {
            return run.finish_held(self.id, Outcome::Halted, Vec::new());
        }
        let (cands, blocked, _) = run.select(Some(event))?;
        let outcome = if cands.is_empty() {
            Outcome::NoTransition
        } else {
            run.microstep(&cands, Some(event))?;
            Outcome::Taken
        };
        run.settle()?;
        run.finish_held(self.id, outcome, blocked)
    }

    /// Whether `event` would fire anything in `configuration`, and what stood
    /// in the way. It asks guards and quorums as a step would, and changes
    /// nothing.
    ///
    /// ```rust
    /// # #[cfg(feature = "xml")]
    /// # {
    /// use scxml::interpret::{Blocked, Env, Event, Machine, guards_by_text};
    /// use scxml::{parse_xml, resolve};
    ///
    /// let ir = resolve(&parse_xml(r#"
    ///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="review">
    ///         <state id="review"><transition event="approve" cond="signed" target="done"/></state>
    ///         <final id="done"/>
    ///     </scxml>
    /// "#).unwrap()).unwrap();
    /// let machine = Machine::try_new(&ir).unwrap();
    /// let unsigned = guards_by_text(|_| false, |_| true);
    /// let env = Env::new(&unsigned);
    /// let at = machine.initial(&env).unwrap().configuration;
    /// let diagnosis = machine.diagnose(&at, &Event::new("approve"), &env).unwrap();
    /// assert!(!diagnosis.fires);
    /// assert!(matches!(diagnosis.blocked.as_slice(), [Blocked::Guard { .. }]));
    /// # }
    /// ```
    pub fn diagnose(
        &self,
        configuration: &Configuration,
        event: &Event,
        env: &Env<'_>,
    ) -> Result<Diagnosis, StepError> {
        let mut run = self.run_from(configuration, env)?;
        if run.halted()? {
            return Ok(Diagnosis {
                fires: false,
                blocked: Vec::new(),
            });
        }
        // A diagnosis takes no step, so it queues no `error.execution`.
        let (cands, blocked, _) = run.choose(Some(event))?;
        Ok(Diagnosis {
            fires: !cands.is_empty(),
            blocked,
        })
    }

    /// The positions of the active states of `cfg`, after
    /// [`check`](Self::check).
    fn active_of(
        &self,
        index: &IrIndex<'_>,
        cfg: &Configuration,
    ) -> Result<BTreeSet<usize>, StepError> {
        Ok(check::checked(self.ir(), index, cfg)?.active)
    }

    /// Every transition of every active atomic and final state with no
    /// active child, in document order of the states and, for each, in
    /// priority order: its own transitions, then each ancestor's. A
    /// transition inherited by several of those states is listed once for
    /// each. No guard is asked.
    pub fn candidates(&self, cfg: &Configuration) -> Result<Vec<Candidate>, StepError> {
        let index = self.index();
        let active = self.active_of(&index, cfg)?;
        self.candidates_at(&index, &active)
    }

    /// The candidates of the configuration whose active states are at the
    /// positions `active`, read with `index`, the machine's index.
    fn candidates_at(
        &self,
        index: &IrIndex<'_>,
        active: &BTreeSet<usize>,
    ) -> Result<Vec<Candidate>, StepError> {
        let ir = self.ir();
        let mut out = Vec::new();
        for &a in active {
            if !selects(ir, index, active, a)? {
                continue;
            }
            for transition in ir.effective_transitions(state_id(a)) {
                let row = ir.transition(transition).ok_or_else(|| {
                    out_of_range(IrTable::Transitions, transition.index(), Holder::State(a))
                })?;
                if ir.state(row.source).is_none() {
                    return Err(out_of_range(
                        IrTable::States,
                        row.source.index(),
                        Holder::Transition(transition),
                    ));
                }
                out.push(Candidate {
                    transition,
                    state: state_id(a),
                    source: row.source,
                });
            }
        }
        Ok(out)
    }

    /// The rows of [`candidates`](Self::candidates), each with what the chart
    /// says of it and with its [`Verdict`].
    ///
    /// The guard and the quorum of each row are asked at most once, with no
    /// event in the context (`event: None`), whatever events the row takes.
    /// A row that an earlier row of the same state shadows is not asked for
    /// that state: the earlier row holds and takes every event this one
    /// takes, so this one is never selected there. An eventless row with a
    /// delay waits for its timer, so it shadows no row and no row shadows
    /// it. A row is tested only against the earlier rows that hold and are
    /// kept under a name that takes one of its descriptors, the one with the
    /// fewest such rows, so that a state of many rows on events of their
    /// own, or of rows that share a first name and each add one of their
    /// own, is listed in time linear in its rows. A guard that asks whether
    /// a state is active is answered from the positions of the active
    /// states, as in a step.
    ///
    /// ```rust
    /// # #[cfg(feature = "xml")]
    /// # {
    /// use scxml::interpret::{Env, Machine, Verdict, guards_by_text};
    /// use scxml::{parse_xml, resolve};
    ///
    /// let ir = resolve(&parse_xml(r#"
    ///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="review">
    ///         <state id="review">
    ///             <transition event="approve" cond="signed" target="done"/>
    ///             <transition event="reject" target="done"/>
    ///         </state>
    ///         <final id="done"/>
    ///     </scxml>
    /// "#).unwrap()).unwrap();
    /// let machine = Machine::try_new(&ir).unwrap();
    /// let unsigned = guards_by_text(|_| false, |_| true);
    /// let env = Env::new(&unsigned);
    /// let at = machine.initial(&env).unwrap().configuration;
    /// let open: Vec<_> = machine
    ///     .available(&at, &env)
    ///     .unwrap()
    ///     .into_iter()
    ///     .filter(|row| row.verdict == Verdict::Holds)
    ///     .map(|row| row.descriptors[0].to_string())
    ///     .collect();
    /// assert_eq!(open, ["reject"]);
    /// # }
    /// ```
    pub fn available(
        &self,
        cfg: &Configuration,
        env: &Env<'_>,
    ) -> Result<Vec<Available<'_>>, StepError> {
        let index = self.index();
        let active = self.active_of(&index, cfg)?;
        let ir = self.ir();
        let mut asked: HashMap<TransitionId, Verdict> = HashMap::new();
        let mut holding = Holding::default();
        let mut leaf = None;
        let mut out = Vec::new();
        for candidate in self.candidates_at(&index, &active)? {
            if leaf != Some(candidate.state) {
                leaf = Some(candidate.state);
                holding = Holding::default();
            }
            let row = ir.transition(candidate.transition).ok_or_else(|| {
                out_of_range(
                    IrTable::Transitions,
                    candidate.transition.index(),
                    Holder::Chart,
                )
            })?;
            let verdict = if !waits(row) && holding.shadows(row) {
                Verdict::Shadowed
            } else {
                note_select_step();
                let verdict = match asked.get(&candidate.transition) {
                    Some(verdict) => *verdict,
                    None => {
                        let positions = Some((&active, &index));
                        let verdict = ask(
                            ir,
                            env,
                            candidate.transition,
                            row,
                            None,
                            Shown::Given(cfg),
                            positions,
                        )?
                        .verdict;
                        asked.insert(candidate.transition, verdict);
                        verdict
                    }
                };
                if verdict == Verdict::Holds && !waits(row) {
                    holding.push(row);
                }
                verdict
            };
            out.push(Available {
                candidate,
                descriptors: &row.descriptors,
                targets: &row.targets,
                entry_leaves: match self.facts().get(candidate.transition.index()) {
                    Some(facts) => facts
                        .leaves
                        .get_or_init(|| entry_leaves(&index, row).into())
                        .to_vec(),
                    None => entry_leaves(&index, row),
                },
                guard: row.guard_id,
                quorum: row.quorum,
                verdict,
            });
        }
        Ok(out)
    }

    /// Fire one chosen transition: one macrostep whose first microstep takes
    /// that transition alone, with no event, then the eventless transitions
    /// and internal events that follow, as [`step`](Self::step) settles.
    /// It is the one call that takes an eventless row with a delay, which no
    /// step selects: the caller fires it when its timer runs out.
    ///
    /// In order, it answers a halted configuration with [`Outcome::Halted`];
    /// refuses an id outside the table as [`StepError::UnknownTransition`], a
    /// transition whose source state is not active as
    /// [`StepError::NotActive`], and one whose guard or quorum answers false
    /// as [`StepError::Blocked`], each leaving the configuration as it was.
    /// The guard and the quorum are asked with no event in the context.
    ///
    /// In a parallel configuration only the chosen transition fires, not the
    /// others its event would enable in other regions. A caller that stores
    /// one leaf per region builds the [`Configuration`] from each leaf and
    /// all its ancestors, in document order.
    ///
    /// ```rust
    /// # #[cfg(feature = "xml")]
    /// # {
    /// use scxml::interpret::{Env, Machine, guards_by_text};
    /// use scxml::{TransitionId, parse_xml, resolve};
    ///
    /// let ir = resolve(&parse_xml(r#"
    ///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="waiting">
    ///         <state id="waiting">
    ///             <transition event="expire" target="expired" delay="PT30M"/>
    ///         </state>
    ///         <final id="expired"/>
    ///     </scxml>
    /// "#).unwrap()).unwrap();
    /// let machine = Machine::try_new(&ir).unwrap();
    /// let guards = guards_by_text(|_| true, |_| true);
    /// let env = Env::new(&guards);
    /// let at = machine.initial(&env).unwrap().configuration;
    /// // The timer of the delayed transition fired: fire it by its id.
    /// let fired = machine.fire(&at, TransitionId::new(0), &env).unwrap();
    /// assert_eq!(fired.configuration.active, ["expired"]);
    /// # }
    /// ```
    pub fn fire(
        &self,
        cfg: &Configuration,
        transition: TransitionId,
        env: &Env<'_>,
    ) -> Result<StepResult, StepError> {
        let mut run = self.run_from(cfg, env)?;
        if run.halted()? {
            return run.finish(Outcome::Halted, Vec::new());
        }
        let ir = run.ir;
        let Some(row) = ir.transition(transition) else {
            return Err(StepError::UnknownTransition { transition });
        };
        let source = run.state(row.source, Holder::Transition(transition))?;
        if !run.active.contains(&row.source.index()) {
            return Err(StepError::NotActive {
                transition,
                state: source.id.clone(),
            });
        }
        let positions = Some((&run.active, &run.index));
        if ask(ir, env, transition, row, None, Shown::Given(cfg), positions)?.verdict
            != Verdict::Holds
        {
            return Err(StepError::Blocked { transition });
        }
        let cand = Cand {
            transition,
            source: row.source.index(),
            domain: run.domain(transition, row)?,
        };
        run.microstep(&[cand], None)?;
        run.settle()?;
        run.finish(Outcome::Taken, Vec::new())
    }

    /// The external event's microstep alone: what [`step`](Self::step) takes
    /// first, before the eventless transitions and internal events that
    /// follow, which [`resume`](Self::resume) takes one at a time.
    ///
    /// The returned [`Micro`] holds the configuration after that microstep
    /// and its ordered actions, for the caller to run before it resumes. A
    /// halted configuration, or an event that enables nothing, takes no
    /// microstep; [`Micro::outcome`] says which.
    pub fn begin(
        &self,
        configuration: &Configuration,
        event: &Event,
        env: &Env<'_>,
    ) -> Result<Micro, StepError> {
        let mut run = self.run_from(configuration, env)?;
        run.hands_content = true;
        if run.halted()? {
            return run.into_micro(Outcome::Halted, Vec::new());
        }
        let (cands, blocked, _) = run.select(Some(event))?;
        if cands.is_empty() {
            return run.into_micro(Outcome::NoTransition, blocked);
        }
        run.microstep(&cands, Some(event))?;
        run.into_micro(Outcome::Taken, blocked)
    }

    /// The next eventless or internal-event microstep after `micro`, or
    /// `None` when the configuration of `micro` is halted, or stable with no
    /// internal event left: then it is the configuration the macrostep ends
    /// in, so keep it before the call.
    ///
    /// `raised` names the events the caller's own running of `micro`'s
    /// actions raised, each after the action at the index it gives. They join
    /// the internal queue in the order of those actions, together with the
    /// events the interpreter queued in that microstep itself (a top-level
    /// `<raise>`, a `done.state.<id>`); at the same place the caller's come
    /// first. The interpreter queues the events of top-level `<raise>`
    /// actions, and of top-level sends to `#_internal` whose event is a
    /// value, itself, so a caller does not pass them again. The events of
    /// an action [`needs_content`](Self::needs_content) marks are the
    /// caller's to pass. The event of an action the caller did not run is
    /// left out by [`Micro::skip`] before the call.
    ///
    /// Guards and quorums are asked here, and the microstep counts against
    /// [`Limits::max_microsteps`](super::Limits::max_microsteps), as in a
    /// step.
    ///
    /// A host that runs each microstep's actions on its own store before the
    /// next is selected:
    ///
    /// ```rust
    /// # #[cfg(feature = "xml")]
    /// # {
    /// use std::sync::atomic::{AtomicBool, Ordering};
    ///
    /// use scxml::interpret::{Env, Event, Machine, guards_by_text};
    /// use scxml::{ActionKind, parse_xml, resolve};
    ///
    /// let ir = resolve(&parse_xml(r#"
    ///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="idle">
    ///         <state id="idle">
    ///             <transition event="load" target="loading"><assign location="ready" expr="true"/></transition>
    ///         </state>
    ///         <state id="loading"><transition cond="ready" target="running"/></state>
    ///         <state id="running"/>
    ///     </scxml>
    /// "#).unwrap()).unwrap();
    /// let machine = Machine::try_new(&ir).unwrap();
    /// let ready = AtomicBool::new(false);
    /// let guards = guards_by_text(|guard| guard == "ready" && ready.load(Ordering::SeqCst), |_| true);
    /// let env = Env::new(&guards);
    /// let idle = machine.initial(&env).unwrap().configuration;
    ///
    /// let mut micro = machine.begin(&idle, &Event::new("load"), &env).unwrap();
    /// let end = loop {
    ///     for action in micro.actions() {
    ///         if let Some(ActionKind::Assign { .. }) = ir.action(action.id).map(|a| &a.kind) {
    ///             ready.store(true, Ordering::SeqCst);
    ///         }
    ///     }
    ///     let here = micro.configuration().clone();
    ///     match machine.resume(micro, &[], &env).unwrap() {
    ///         Some(next) => micro = next,
    ///         None => break here,
    ///     }
    /// };
    /// assert_eq!(end.active, ["running"]);
    /// # }
    /// ```
    pub fn resume(
        &self,
        micro: Micro,
        raised: &[Raised],
        env: &Env<'_>,
    ) -> Result<Option<Micro>, StepError> {
        let outcome = micro.outcome;
        let mut run = self.run_from(&micro.configuration, env)?;
        run.hands_content = true;
        run.micro = micro.count;
        run.trace = micro.trace;
        let mut fresh: Vec<(usize, u8, Event)> = raised
            .iter()
            .map(|r| (r.after.saturating_add(1), 0, r.event.clone()))
            .chain(micro.produced.into_iter().map(|p| (p.after, 1, p.event)))
            .collect();
        fresh.sort_by_key(|&(at, rank, _)| (at, rank));
        run.queue = micro.queue;
        for (_, _, event) in fresh {
            run.enqueue(event, By::Engine)?;
        }
        if !run.advance()? {
            return Ok(None);
        }
        Ok(Some(run.into_micro(outcome, Vec::new())?))
    }
}

impl<C: Borrow<ResolvedChart>> fmt::Debug for Machine<C> {
    /// The chart's name and the numbers of its states and transitions; the
    /// tables are not written.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let ir = self.ir();
        f.debug_struct("Machine")
            .field("name", &ir.name)
            .field("states", &ir.states.len())
            .field("transitions", &ir.transitions.len())
            .finish()
    }
}

/// What a selection found so far: the candidates, the rows blocked, in the
/// order tried, and the number of rows whose evaluator failed under
/// [`Limits::guard_errors_as_false`](super::Limits::guard_errors_as_false).
#[derive(Default)]
struct Found {
    cands: Vec<Cand>,
    blocked: Vec<Blocked>,
    failed: usize,
}

/// The state of one macrostep in progress.
struct Run<'r> {
    /// The machine's marking of the action table.
    content: &'r [bool],
    /// The actions whose events the interpreter queues itself.
    queues: &'r [bool],
    /// Whether the call returns a marked action to the caller (a microstep
    /// call) rather than refusing it (a plain call).
    hands_content: bool,
    ir: &'r ResolvedChart,
    index: IrIndex<'r>,
    env: &'r Env<'r>,
    active: BTreeSet<usize>,
    history: BTreeMap<usize, BTreeSet<usize>>,
    queue: VecDeque<Event>,
    actions: Vec<ActionRef>,
    micro: usize,
    /// The transitions taken, oldest first.
    trace: Vec<TransitionId>,
    /// What each microstep did, in order.
    microsteps: Vec<Microstep>,
    /// Whether a microstep is recorded in `microsteps`: false for a lean
    /// step, which returns none.
    records: bool,
    /// For each internal event the current microstep queued, the number of
    /// its actions before it and what raised it; those events are the last of
    /// `queue`.
    produced_at: Vec<(usize, By)>,
    /// The marks of the run's selections.
    marks: Lease<'r>,
    /// The machine's facts of each row, then of the chart's initial entry,
    /// built at the first entry or list of available transitions that reads
    /// them.
    facts: &'r OnceLock<Box<[Facts]>>,
    /// The configuration written out as ids, for the guard context of a
    /// selection or for the result, kept until a microstep changes the
    /// configuration. A selection writes it only when a guard reads it, so
    /// that a step whose guards do not read it writes it once, for the
    /// result.
    view: Option<Configuration>,
    /// The machine's names of the events `done.state.<id>`, by state, built
    /// at the first done event.
    done: &'r OnceLock<Box<[OnceLock<CompactString>]>>,
    /// The machine's states whose rows take each event, built at the first
    /// selection in a configuration of more than `READ_WHOLE` active states.
    takers: &'r OnceLock<Takers>,
}

impl<'r> Run<'r> {
    /// The position of the state named `id`.
    #[cfg(test)]
    fn pos_of(&self, id: &str) -> Option<usize> {
        self.index.state_id(id).map(StateId::index)
    }

    /// The id of the state at position `i`, which the run holds.
    fn id(&self, i: usize) -> Result<CompactString, StepError> {
        Ok(self.at(i)?.id.clone())
    }

    /// The state at `id`, read from the chart, or the refusal of an id
    /// outside the table.
    fn state(&self, id: StateId, holder: Holder) -> Result<&'r ResolvedState, StepError> {
        self.ir
            .state(id)
            .ok_or_else(|| out_of_range(IrTable::States, id.index(), holder))
    }

    /// The state at position `i`, which the run holds, or the refusal of a
    /// position outside the table.
    fn at(&self, i: usize) -> Result<&'r ResolvedState, StepError> {
        self.state(state_id(i), Holder::Chart)
    }

    /// The row of a candidate.
    fn row(&self, c: &Cand) -> Result<&'r ResolvedTransition, StepError> {
        self.ir
            .transition(c.transition)
            .ok_or_else(|| out_of_range(IrTable::Transitions, c.transition.index(), Holder::Chart))
    }

    /// The configuration as ids, written now.
    fn snapshot(&self) -> Result<Configuration, StepError> {
        write_ids(self.ir, &self.active, &self.history)
    }

    /// The configuration as ids: the one kept since the last change, or one
    /// written now.
    fn view(&mut self) -> Result<Configuration, StepError> {
        match self.view.take() {
            Some(view) => Ok(view),
            None => self.snapshot(),
        }
    }

    /// The result of the run, its configuration held by position for the
    /// machine `machine`.
    fn finish_held(
        self,
        machine: u64,
        outcome: Outcome,
        blocked: Vec<Blocked>,
    ) -> Result<HeldStep, StepError> {
        let halted = self.final_state()?.map(state_id);
        Ok(HeldStep {
            held: HeldConfiguration {
                machine,
                active: self.active,
                history: self.history,
            },
            actions: self.actions,
            outcome,
            halted,
            blocked,
            microsteps: self.microsteps,
        })
    }

    fn finish_lean(
        mut self,
        outcome: Outcome,
        blocked: Vec<Blocked>,
    ) -> Result<LeanStepResult, StepError> {
        let halted = self.final_state()?.map(state_id);
        Ok(LeanStepResult {
            configuration: self.view()?,
            actions: self.actions,
            outcome,
            halted,
            blocked,
        })
    }

    fn finish(mut self, outcome: Outcome, blocked: Vec<Blocked>) -> Result<StepResult, StepError> {
        let halted = self.final_state()?.map(state_id);
        Ok(StepResult {
            configuration: self.view()?,
            actions: self.actions,
            outcome,
            halted,
            blocked,
            microsteps: self.microsteps,
        })
    }

    /// The active top-level final state. In a configuration the machine
    /// admits one top-level state is active, and every other active state
    /// lies below it, after it in document order, so the first active
    /// position is the one read.
    fn final_state(&self) -> Result<Option<usize>, StepError> {
        let Some(&i) = self.active.first() else {
            return Ok(None);
        };
        note_microstep_step();
        let s = self.at(i)?;
        Ok((s.parent.is_none() && s.kind == StateKind::Final).then_some(i))
    }

    fn halted(&self) -> Result<bool, StepError> {
        Ok(self.final_state()?.is_some())
    }

    /// When a top-level final state is active, run the exit actions of every
    /// active state, innermost first, and record those states as exited by
    /// the last microstep. They stay in the configuration: it is halted.
    fn exit_if_halted(&mut self) -> Result<(), StepError> {
        if !self.halted()? {
            return Ok(());
        }
        let order: Vec<usize> = self.active.iter().rev().copied().collect();
        for &s in &order {
            let state = self.at(s)?;
            self.push_actions(&state.on_exit_ids, Phase::Exit, s, Holder::State(s))?;
        }
        if let Some(last) = self.microsteps.last_mut() {
            last.exited.extend(order.iter().map(|&s| state_id(s)));
        }
        Ok(())
    }

    /// Whether the active state at `i` selects transitions; see [`selects`].
    fn selects(&self, i: usize) -> Result<bool, StepError> {
        selects(self.ir, &self.index, &self.active, i)
    }

    /// Count one microstep against the bound, refusing the one that would
    /// pass it.
    fn tick(&mut self) -> Result<(), StepError> {
        self.micro += 1;
        let bound = self.env.limits.max_microsteps();
        if self.micro > bound {
            let from = self.trace.len().saturating_sub(8);
            return Err(StepError::Livelock {
                bound,
                configuration: self
                    .active
                    .iter()
                    .map(|&i| self.id(i))
                    .collect::<Result<_, _>>()?,
                transitions: self.trace[from..].to_vec(),
            });
        }
        Ok(())
    }

    /// Ask one row's guard, then its quorum; see [`ask`].
    fn verdict(
        &self,
        transition: TransitionId,
        row: &ResolvedTransition,
        event: Option<&Event>,
        shown: Shown<'_>,
    ) -> Result<Answer, StepError> {
        let positions = Some((&self.active, &self.index));
        ask(self.ir, self.env, transition, row, event, shown, positions)
    }

    /// The enabled, conflict-free transitions for `event` (`None` = eventless),
    /// what blocked the rows that matched, in the order tried, and whether
    /// the selection queued `error.execution`: under
    /// [`Limits::guard_errors_as_false`](super::Limits::guard_errors_as_false)
    /// it queues one for each row whose evaluator failed, before any
    /// microstep it selects queues an event.
    ///
    /// The configuration the guard context shows is written out as ids at
    /// most once between two changes of the configuration, and only when a
    /// guard or a quorum reads it; later selections on the same
    /// configuration, and the result, read the same one. A transition that
    /// several active states inherit is taken once, recognised by one read
    /// of its slot in the run's marks, so the work does not grow with the
    /// number of candidates nor with the chart's transition table.
    fn select(
        &mut self,
        event: Option<&Event>,
    ) -> Result<(Vec<Cand>, Vec<Blocked>, bool), StepError> {
        let (cands, blocked, failed) = self.choose(event)?;
        for _ in 0..failed {
            self.enqueue(Event::new(ERROR_EXECUTION), By::Engine)?;
        }
        Ok((cands, blocked, failed > 0))
    }

    /// [`select`](Self::select) without queuing: the transitions, what
    /// blocked the rows that matched, and the number of rows whose evaluator
    /// failed under
    /// [`Limits::guard_errors_as_false`](super::Limits::guard_errors_as_false),
    /// for a caller that takes no step, as
    /// [`Machine::diagnose`] does.
    fn choose(
        &mut self,
        event: Option<&Event>,
    ) -> Result<(Vec<Cand>, Vec<Blocked>, usize), StepError> {
        let ir = self.ir;
        let kept = self.view.take();
        let mut found = Found::default();
        // Each transition is asked once per selection, however many active
        // states inherit it: the verdicts are kept by transition, not by
        // guard, since the context names the transition.
        let mut marks = self
            .marks
            .marks
            .take()
            .unwrap_or_else(|| Marks::new(ir.transitions.len()));
        marks.begin();
        let shown = Written::new(kept, ir, &self.active, &self.history);
        let selected = self.select_marked(event, &shown, &mut found, &mut marks);
        let kept = shown.into_kept();
        self.marks.marks = Some(marks);
        selected?;
        self.view = kept?;
        Ok((
            self.remove_conflicting(found.cands)?,
            found.blocked,
            found.failed,
        ))
    }

    /// The loop of [`select`](Self::select) over the active states, with the
    /// marks it keeps its verdicts and taken transitions in.
    fn select_marked(
        &self,
        event: Option<&Event>,
        shown: &Written<'_>,
        found: &mut Found,
        marks: &mut Marks,
    ) -> Result<(), StepError> {
        // Only an active state at or below a state whose own rows take the
        // event can select a row that takes it, so past `READ_WHOLE` active
        // states the states outside that subtree are not read, and nothing
        // at all is read when no row takes the event, as for a done event of
        // a state no row names. A configuration of at most `READ_WHOLE`
        // states is read whole, by the loop the lookup would otherwise
        // stand before, which costs less than the lookup of the event's
        // name.
        let below = if self.active.len() <= read_whole() {
            None
        } else {
            let takers = self.takers.get_or_init(|| Takers::build(self.ir));
            match takers.of(event.map(|e| e.name.as_str())) {
                Takes::Nothing => return Ok(()),
                Takes::Below(s) => Some(s..self.below(s, Holder::State(s))?.end),
                Takes::All => None,
            }
        };
        match below {
            None => {
                for &a in &self.active {
                    self.select_at(a, event, shown, found, marks)?;
                }
            }
            Some(read) => {
                for &a in self.active.range(read) {
                    self.select_at(a, event, shown, found, marks)?;
                }
            }
        }
        Ok(())
    }

    /// The part of [`select_marked`](Self::select_marked) for the active
    /// state at position `a`: its first row, its own or an ancestor's, that
    /// takes `event` and holds, among the candidates once.
    #[inline]
    fn select_at(
        &self,
        a: usize,
        event: Option<&Event>,
        shown: &Written<'_>,
        found: &mut Found,
        marks: &mut Marks,
    ) -> Result<(), StepError> {
        let ir = self.ir;
        note_select_step();
        if !self.selects(a)? {
            return Ok(());
        }
        for transition in ir.effective_transitions(state_id(a)) {
            note_select_step();
            let row = ir.transition(transition).ok_or_else(|| {
                out_of_range(IrTable::Transitions, transition.index(), Holder::State(a))
            })?;
            let matches = match event {
                None => row.descriptors.is_empty() && !waits(row),
                Some(e) => row.descriptors.iter().any(|d| d.matches(&e.name)),
            };
            if !matches {
                continue;
            }
            let verdict = match marks.asked(transition) {
                Some(verdict) => verdict,
                None if row.guard_id.is_none() && row.quorum.is_none() => Verdict::Holds,
                None => {
                    let Answer { verdict, failed } =
                        self.verdict(transition, row, event, Shown::Written(shown))?;
                    marks.ask(transition, verdict);
                    if let Verdict::Blocked(b) = verdict {
                        found.blocked.push(b);
                    }
                    found.failed += usize::from(failed);
                    verdict
                }
            };
            match verdict {
                Verdict::Blocked(_) | Verdict::Shadowed => {}
                Verdict::Holds => {
                    self.state(row.source, Holder::Transition(transition))?;
                    note_select_step();
                    if marks.take(transition) {
                        found.cands.push(Cand {
                            transition,
                            source: row.source.index(),
                            domain: self.domain(transition, row)?,
                        });
                    }
                    return Ok(());
                }
            }
        }
        Ok(())
    }

    /// The states a candidate exits: the active proper descendants of its
    /// domain ([`Cand::domain`]), every active state for the root, none for
    /// a row that exits nothing.
    ///
    /// The proper descendants of a state are one run of positions
    /// ([`below`](Self::below)), so the active ones are read as one range
    /// of the active set, and the work is linear in the states returned.
    fn exit_set(&self, c: &Cand) -> Result<BTreeSet<usize>, StepError> {
        Ok(match c.domain {
            None => BTreeSet::new(),
            Some(None) => self
                .active
                .iter()
                .copied()
                .inspect(|_| note_microstep_step())
                .collect(),
            Some(Some(d)) => self
                .active
                .range(self.below(d, Holder::Transition(c.transition))?)
                .copied()
                .inspect(|_| note_microstep_step())
                .collect(),
        })
    }

    /// The positions of the proper descendants of the state at `s`: those
    /// after it and before the end of its subtree, one run on the charts
    /// [`Machine::check`] admits, whose states are in pre-order (see
    /// [`IrIndex`]). Its end is never before its start, and a
    /// position outside the chart is refused, naming `holder`.
    fn below(&self, s: usize, holder: Holder) -> Result<std::ops::Range<usize>, StepError> {
        let end = self
            .index
            .subtree_end(state_id(s))
            .ok_or_else(|| out_of_range(IrTable::States, s, holder))?;
        Ok(s + 1..end.max(s + 1))
    }

    /// The record a history child of the state at `s`, which the microstep
    /// exits, keeps: the active leaves below `s` for a deep history, the
    /// active children of `s` for a shallow one.
    ///
    /// The active states below `s` are one range of the active set
    /// ([`below`](Self::below)). A deep record reads that range, so its work
    /// is linear in the active states below `s`: an active state is a leaf
    /// when the next one in the range lies outside its subtree, since the
    /// active states of a configuration hold the parent of each, so no
    /// state's children are probed. A shallow record steps over the subtree
    /// of each active state it meets, so its work is linear in the children
    /// it records.
    fn record(&self, s: usize, kind: HistoryKind) -> Result<BTreeSet<usize>, StepError> {
        let below = self.below(s, Holder::State(s))?;
        Ok(match kind {
            HistoryKind::Deep => {
                let mut recorded = BTreeSet::new();
                let mut read = self.active.range(below).copied().peekable();
                while let Some(x) = read.next() {
                    note_microstep_step();
                    let end = self.below(x, Holder::State(s))?.end;
                    if read.peek().is_none_or(|&next| next >= end) {
                        recorded.insert(x);
                    }
                }
                recorded
            }
            HistoryKind::Shallow => {
                let mut recorded = BTreeSet::new();
                let mut from = below.start;
                while from < below.end {
                    let Some(&x) = self.active.range(from..below.end).next() else {
                        break;
                    };
                    note_microstep_step();
                    if self.index.parent(state_id(x)) == Some(state_id(s)) {
                        recorded.insert(x);
                    }
                    from = self.below(x, Holder::State(s))?.end;
                }
                recorded
            }
        })
    }

    /// The domain `row`, the row of `transition`, exits from and enters
    /// below, from the records as they are now: `None` when it exits
    /// nothing, `Some(None)` for the chart root, `Some(Some(d))` for the
    /// state at `d`. A domain through a history state is the domain
    /// Appendix D's `getTransitionDomain` takes from the effective targets
    /// ([`effective_domain`]), `upper` or a state below it, so that the row
    /// exits and enters only below the states the history state restores
    /// or its default enters.
    fn domain(
        &self,
        transition: TransitionId,
        row: &ResolvedTransition,
    ) -> Result<Option<Option<usize>>, StepError> {
        let holder = Holder::Transition(transition);
        Ok(match &row.exit_entry.domain {
            Domain::Targetless => None,
            Domain::Root => Some(None),
            Domain::State(d) => {
                self.state(*d, holder)?;
                Some(Some(d.index()))
            }
            Domain::ThroughHistory { upper } => {
                if let Some(u) = upper {
                    self.state(*u, holder)?;
                }
                let upper = upper.map(StateId::index);
                Some(effective_domain(
                    &self.index,
                    &self.history,
                    row,
                    transition,
                    upper,
                )?)
            }
        })
    }

    /// Remove the conflicting candidates, by the rule stated on
    /// [`Machine::step`].
    ///
    /// Two candidates conflict exactly when the domain of one is the domain
    /// of the other or an ancestor of it; the root is an ancestor of every
    /// domain, and a candidate that exits nothing conflicts with none. In a
    /// legal configuration this is the W3C test that the exit sets
    /// intersect: the exit set of the deeper domain lies inside the
    /// shallower one's, and it is not empty, because it holds the active
    /// state the candidate was selected from.
    ///
    /// The domains of the kept candidates never nest, so their subtrees are
    /// disjoint ranges of positions. Kept by the position of the domain, a
    /// candidate meets at most one kept domain that holds its own (the
    /// nearest before it) and the run of kept domains inside its own (those
    /// after it, while they are its descendants), each found by one
    /// comparison of positions.
    ///
    /// Each kept candidate met is asked at once whether it preempts the new
    /// one, and the scan stops at the first that does. When every source
    /// lies inside its own domain, as `resolve` writes them, the sources of
    /// the kept candidates lie in disjoint subtrees too, so a source descends
    /// from at most one of them, and a candidate that loses stops at the
    /// second kept candidate it meets at the latest. The kept candidates a
    /// winner meets are removed, each once, so the work is linear in the
    /// candidates.
    fn remove_conflicting(&self, cands: Vec<Cand>) -> Result<Vec<Cand>, StepError> {
        let mut kept: Vec<Option<Cand>> = Vec::with_capacity(cands.len());
        let mut by_domain: BTreeMap<usize, usize> = BTreeMap::new();
        let mut at_root: Option<usize> = None;
        let descends = |d: usize, a: usize| {
            note_select_step();
            self.index.is_descendant(state_id(d), state_id(a))
        };
        for t1 in cands {
            let Some(domain) = t1.domain else {
                kept.push(Some(t1));
                continue;
            };
            let preempts =
                |slot: usize| kept[slot].is_some_and(|t2: Cand| !descends(t1.source, t2.source));
            let mut conflicting: Vec<(Option<usize>, usize)> = Vec::new();
            let preempted = 'scan: {
                if let Some(slot) = at_root {
                    if preempts(slot) {
                        break 'scan true;
                    }
                    conflicting.push((None, slot));
                }
                match domain {
                    None => {
                        for (&d, &slot) in &by_domain {
                            note_select_step();
                            if preempts(slot) {
                                break 'scan true;
                            }
                            conflicting.push((Some(d), slot));
                        }
                    }
                    Some(d) => {
                        if let Some((&outer, &slot)) = by_domain.range(..=d).next_back()
                            && (outer == d || descends(d, outer))
                        {
                            if preempts(slot) {
                                break 'scan true;
                            }
                            conflicting.push((Some(outer), slot));
                        }
                        for (&inner, &slot) in by_domain.range(d + 1..) {
                            if !descends(inner, d) {
                                break;
                            }
                            if preempts(slot) {
                                break 'scan true;
                            }
                            conflicting.push((Some(inner), slot));
                        }
                    }
                }
                false
            };
            if preempted {
                continue;
            }
            for (at, slot) in conflicting {
                match at {
                    None => at_root = None,
                    Some(d) => {
                        by_domain.remove(&d);
                    }
                }
                kept[slot] = None;
            }
            match domain {
                None => at_root = Some(kept.len()),
                Some(d) => {
                    by_domain.insert(d, kept.len());
                }
            }
            kept.push(Some(t1));
        }
        Ok(kept.into_iter().flatten().collect())
    }

    /// Append the actions `ids` owned by the state at `owner`, and queue the
    /// event of each top-level `<raise>`, and of each top-level send to
    /// `#_internal` whose event is a value, among them
    /// ([`content::queued_event`]). A marked action is refused as
    /// [`StepError::NeedsContent`] unless the call hands it to the caller.
    /// `holder` is the entry of the chart that lists the ids. An empty list
    /// reads nothing, not even the owner's id, and whether an action queues
    /// an event is read from the machine's table, found once.
    fn push_actions(
        &mut self,
        ids: &[ActionId],
        phase: Phase,
        owner: usize,
        holder: Holder,
    ) -> Result<(), StepError> {
        if ids.is_empty() {
            return Ok(());
        }
        let ir = self.ir;
        let state = self.id(owner)?;
        for id in ids {
            let action = ir
                .action(*id)
                .ok_or_else(|| out_of_range(IrTable::Actions, id.index(), holder))?;
            if !self.hands_content && self.content.get(id.index()).copied().unwrap_or(false) {
                return Err(StepError::NeedsContent { action: *id });
            }
            let bound = self.env.limits.max_actions();
            if self.actions.len() >= bound {
                return Err(StepError::TooManyActions { bound });
            }
            self.actions.push(ActionRef {
                id: *id,
                phase,
                state: state.clone(),
            });
            if self.queues.get(id.index()).copied().unwrap_or(false)
                && let Some(event) = content::queued_event(action)
            {
                self.enqueue(Event::new(event.clone()), By::Action)?;
            }
        }
        Ok(())
    }

    /// The event `done.state.<id>` of the state at `s`, whose id is `id`:
    /// its name is written once per machine and cloned after.
    fn done_event(&self, s: usize, id: &str) -> Event {
        let done = self
            .done
            .get_or_init(|| (0..self.ir.states.len()).map(|_| OnceLock::new()).collect());
        match done.get(s) {
            Some(name) => Event::new(
                name.get_or_init(|| compact_str::format_compact!("done.state.{id}"))
                    .clone(),
            ),
            None => Event::new(format!("done.state.{id}")),
        }
    }

    /// Queue an internal event, refusing one past the bound. `by` says what
    /// raised it.
    fn enqueue(&mut self, event: Event, by: By) -> Result<(), StepError> {
        let bound = self.env.limits.max_queued_events();
        if self.queue.len() >= bound {
            return Err(StepError::TooManyQueuedEvents { bound });
        }
        self.produced_at.push((self.actions.len(), by));
        self.queue.push_back(event);
        Ok(())
    }

    /// Enter the chart's [`initial_entry`](ResolvedChart::initial_entry), the
    /// first microstep, recorded with no transition.
    fn first_entry(&mut self) -> Result<(), StepError> {
        self.view = None;
        let ir = self.ir;
        let entered = {
            let mut entering = Entering::new(&*self);
            entering.stored(&ir.initial_entry.entry, None, Holder::Chart)?;
            entering.stored_defaults(ir.transitions.len(), &ir.initial_entry.entry, &ir.initial)?;
            entering.finish()
        };
        self.check_entry(&[], true, &entered.set)?;
        self.microsteps.push(Microstep {
            event: None,
            transitions: Vec::new(),
            exited: Vec::new(),
            entered: entered.set.iter().map(|&s| state_id(s)).collect(),
        });
        self.enter_states(entered)?;
        self.exit_if_halted()
    }

    /// Take one microstep with `cands`, selected for `event` (`None` for
    /// eventless transitions), and record what it did.
    fn microstep(&mut self, cands: &[Cand], event: Option<&Event>) -> Result<(), StepError> {
        self.tick()?;
        self.view = None;
        self.produced_at.clear();
        self.trace.extend(cands.iter().map(|c| c.transition));

        // Exit: every active proper descendant of each domain, reverse
        // document order; history is recorded before anything leaves.
        let mut exit: BTreeSet<usize> = BTreeSet::new();
        for c in cands {
            exit.extend(self.exit_set(c)?);
        }
        let order: Vec<usize> = exit.iter().rev().copied().collect();
        for &s in &order {
            for &h in self.index.children(state_id(s)) {
                if let StateKind::History(kind) = self.state(h, Holder::State(s))?.kind {
                    let recorded = self.record(s, kind)?;
                    self.history.insert(h.index(), recorded);
                }
            }
        }
        for &s in &order {
            let state = self.at(s)?;
            self.push_actions(&state.on_exit_ids, Phase::Exit, s, Holder::State(s))?;
            self.active.remove(&s);
        }

        // Transition content, in the document order of the transitions
        // (section 3.13), which is the order of their rows; selection,
        // conflict removal, exit and entry keep the selection order. The
        // two orders differ only when a state's transition is taken with one
        // of a state below it, so the candidates are copied only then.
        let by_row: std::borrow::Cow<'_, [Cand]> = if cands.is_sorted_by_key(|c| c.transition) {
            std::borrow::Cow::Borrowed(cands)
        } else {
            let mut copy = cands.to_vec();
            copy.sort_by_key(|c| c.transition);
            std::borrow::Cow::Owned(copy)
        };
        for c in by_row.iter() {
            let row = self.row(c)?;
            self.push_actions(
                &row.action_ids,
                Phase::Transition,
                c.source,
                Holder::Transition(c.transition),
            )?;
        }

        // Entry, with history substituted, below each candidate's domain:
        // the subtree its exits left.
        let entered = {
            let mut entering = Entering::new(&*self);
            for c in cands {
                let row = self.row(c)?;
                let holder = Holder::Transition(c.transition);
                entering.stored(&row.exit_entry.entry, c.domain.flatten(), holder)?;
                entering.stored_defaults(
                    c.transition.index(),
                    &row.exit_entry.entry,
                    &row.targets,
                )?;
            }
            entering.finish()
        };
        self.check_entry(cands, false, &entered.set)?;
        if self.records {
            self.microsteps.push(Microstep {
                event: event.cloned(),
                transitions: cands.iter().map(|c| c.transition).collect(),
                exited: order.iter().map(|&s| state_id(s)).collect(),
                entered: entered.set.iter().map(|&s| state_id(s)).collect(),
            });
        }
        self.enter_states(entered)?;
        self.exit_if_halted()
    }

    /// Refuse the microstep of `cands` as [`StepError::IllegalEntry`] when
    /// the states it enters, `entered`, with the active states its exits
    /// left, are not a legal configuration, or when the targets of a
    /// candidate, each history state replaced, hold a state and one below it
    /// ([`target_below`](Self::target_below)), which section 3.11 does not
    /// allow even where the states entered are legal. `start` marks the
    /// chart's first entry, which has no candidate: `resolve` refuses every
    /// initial list some records make so.
    ///
    /// The configuration before the microstep is legal, so only the states
    /// whose children change are read, in this order: the domain of each
    /// candidate, the chart when it is a domain or `start` holds, then each
    /// entered state in document order. The chart and a compound state need
    /// one active child, a parallel state every region, an entered state an
    /// active parent. The active states below a state are one range of each
    /// set ([`below`](Self::below)), so a compound state costs two lookups,
    /// the work is linear in the states entered and their regions, and
    /// nothing is allocated unless the microstep is refused or the targets of
    /// a candidate can overlap.
    fn check_entry(
        &self,
        cands: &[Cand],
        start: bool,
        entered: &BTreeSet<usize>,
    ) -> Result<(), StepError> {
        let holds = |s: usize| self.active.contains(&s) || entered.contains(&s);
        let next_in = |span: std::ops::Range<usize>| {
            let a = self.active.range(span.clone()).next().copied();
            let b = entered.range(span).next().copied();
            a.into_iter().chain(b).min()
        };
        let refuse = |reason: &'static str, state: Option<usize>| -> Result<(), StepError> {
            Err(StepError::IllegalEntry {
                transitions: cands.iter().map(|c| c.transition).collect(),
                reason,
                state: state.map(|s| self.id(s)).transpose()?,
            })
        };
        let kids = |s: usize| -> Result<(), StepError> {
            let holder = Holder::State(s);
            match self.at(s)?.kind {
                StateKind::Compound => {
                    let span = self.below(s, holder)?;
                    let Some(c) = next_in(span.clone()) else {
                        return refuse(check::COMPOUND, Some(s));
                    };
                    if next_in(self.below(c, holder)?.end..span.end).is_some() {
                        return refuse(check::COMPOUND, Some(s));
                    }
                }
                StateKind::Parallel if real_kids(&self.index, s).any(|r| !holds(r)) => {
                    return refuse(check::PARALLEL, Some(s));
                }
                _ => {}
            }
            Ok(())
        };
        let mut top = start;
        for c in cands {
            match c.domain {
                Some(None) => top = true,
                Some(Some(d)) if self.active.contains(&d) => kids(d)?,
                _ => {}
            }
        }
        if top {
            let end = self.index.states().len();
            let Some(s) = next_in(0..end) else {
                return refuse(check::EMPTY, None);
            };
            if next_in(self.below(s, Holder::State(s))?.end..end).is_some() {
                return refuse(check::SECOND_TOP, None);
            }
        }
        for &s in entered {
            let parent = self.index.parent(state_id(s)).map(StateId::index);
            if parent.is_some_and(|p| !holds(p)) {
                return refuse(check::ORPHAN, Some(s));
            }
            kids(s)?;
        }
        for c in cands {
            if let Some(s) = self.target_below(c)? {
                return refuse(check::TARGET_BELOW, Some(s));
            }
        }
        Ok(())
    }

    /// The first state, in document order, among the targets of `c` that has
    /// another one below it, each history state replaced by its record after
    /// the exits or by its default; `None` when they lie apart, as they do
    /// under every record on a row whose facts say so ([`may_overlap`]). The
    /// states are sorted, and one with another of them below it is followed
    /// by one, its subtree being one run of positions.
    fn target_below(&self, c: &Cand) -> Result<Option<usize>, StepError> {
        let row = self.row(c)?;
        let holder = Holder::Transition(c.transition);
        let read = || may_overlap(&self.index, &row.targets);
        let overlaps = facts_table(self.facts, self.ir)
            .get(c.transition.index())
            .map_or_else(read, |facts| *facts.may_overlap.get_or_init(read));
        if !overlaps {
            return Ok(None);
        }
        let mut states = Vec::new();
        substitute(
            &self.index,
            &self.history,
            &row.targets,
            holder,
            |taken| match taken {
                Taken::State(s) => states.push(s),
                Taken::Record(record) => states.extend(record.iter().copied()),
                Taken::Default(..) => {}
            },
        )?;
        states.sort_unstable();
        states.dedup();
        for pair in states.windows(2) {
            if let &[upper, next] = pair
                && self.below(upper, holder)?.contains(&next)
            {
                return Ok(Some(upper));
            }
        }
        Ok(None)
    }

    /// Enter the states of `entered` in document order, as Appendix D's
    /// `enterStates` does: for each state its `onentry`; then, for a
    /// compound state entered by default, its initial content, owned by the
    /// state; then the actions of the defaults its history children took,
    /// each owned by its history state, in the document order of the history
    /// states, as section 3.13 runs the content of several transitions taken
    /// together, whatever order the entry took them in (a default that names
    /// another history state of the parent is taken before it). A default
    /// whose history state's parent this microstep does not enter runs no
    /// action.
    ///
    /// Entering a final state queues `done.state.<id>` of its parent. Then,
    /// walking up from that parent, each parallel ancestor whose regions are
    /// all final queues its own `done.state.<id>`, innermost first, and the
    /// walk stops at the first ancestor that is not a parallel state or not
    /// final. Section 3.1.3 of the Recommendation counts a parallel state
    /// whose children are all final as final itself, so a parallel state
    /// completes whichever region finishes last, a region that is itself a
    /// parallel state included. Appendix D's `enterStates` looks at the
    /// grandparent only, and would leave such a state active for good.
    fn enter_states(&mut self, entered: Entered) -> Result<(), StepError> {
        let Entered {
            set,
            mut defaults,
            by_default,
        } = entered;
        // A stable sort: the actions of one default keep their order.
        defaults.sort_by_key(|&(h, _)| h);
        let mut by_parent: HashMap<usize, Vec<(usize, ActionId)>> = HashMap::new();
        let mut known_final: HashMap<usize, usize> = HashMap::new();
        for (h, id) in defaults {
            if let Some(p) = self.index.parent(state_id(h)) {
                by_parent.entry(p.index()).or_default().push((h, id));
            }
        }
        for &s in &set {
            let state = self.at(s)?;
            self.active.insert(s);
            self.push_actions(&state.on_entry_ids, Phase::Entry, s, Holder::State(s))?;
            if by_default.contains(&s) {
                self.push_actions(
                    &state.initial_action_ids,
                    Phase::Transition,
                    s,
                    Holder::State(s),
                )?;
            }
            for (h, id) in by_parent.remove(&s).unwrap_or_default() {
                self.push_actions(&[id], Phase::Transition, h, Holder::State(h))?;
            }
            if state.kind != StateKind::Final {
                continue;
            }
            let Some(p) = self.index.parent(state_id(s)) else {
                continue;
            };
            let parent = self.state(p, Holder::State(s))?;
            self.enqueue(self.done_event(p.index(), &parent.id), By::Engine)?;
            let mut below = p;
            while let Some(g) = self.index.parent(below) {
                let grand = self.state(g, Holder::State(below.index()))?;
                if grand.kind != StateKind::Parallel
                    || !self.in_final(g.index(), &mut known_final)?
                {
                    break;
                }
                self.enqueue(self.done_event(g.index(), &grand.id), By::Engine)?;
                below = g;
            }
        }
        Ok(())
    }

    /// W3C `isInFinalState`, asked while a microstep enters its states.
    ///
    /// A compound state is final when one of its active children is a final
    /// state. Its active children are read from the active set below it,
    /// stepping over the subtree of each, so the test reads its active
    /// children (one, in a configuration the machine admits), not all its
    /// children.
    ///
    /// A parallel state is final when each of its regions is. Entry only
    /// adds states to the active set, so a region found final stays final
    /// for the rest of the microstep: `known` keeps, for each parallel state
    /// tested, how many of its children from the last are final or are not
    /// regions, and a test resumes at the child before them. Over a
    /// microstep each region is read as final once, and each test reads at
    /// most one region that is not, at each level of nested parallel states,
    /// so the tests take time linear in the regions and the tests, whichever
    /// regions reached their final states before the microstep. The walk
    /// runs from the last region, as the generated engine's does.
    fn in_final(&self, s: usize, known: &mut HashMap<usize, usize>) -> Result<bool, StepError> {
        note_microstep_step();
        match self.at(s)?.kind {
            StateKind::Compound => {
                let below = self.below(s, Holder::State(s))?;
                let mut from = below.start;
                while let Some(&x) = self.active.range(from..below.end).next() {
                    note_microstep_step();
                    if self.index.parent(state_id(x)) == Some(state_id(s))
                        && self.at(x)?.kind == StateKind::Final
                    {
                        return Ok(true);
                    }
                    from = self.below(x, Holder::State(s))?.end;
                }
                Ok(false)
            }
            StateKind::Parallel => {
                let kids = self.index.children(state_id(s));
                let mut left = kids
                    .len()
                    .saturating_sub(known.get(&s).copied().unwrap_or(0));
                let mut all = true;
                while let Some(&k) = left.checked_sub(1).and_then(|i| kids.get(i)) {
                    let region = self.index.is_descendant(k, state_id(s))
                        && !matches!(self.at(k.index())?.kind, StateKind::History(_));
                    if region && !self.in_final(k.index(), known)? {
                        all = false;
                        break;
                    }
                    left -= 1;
                }
                known.insert(s, kids.len() - left);
                Ok(all)
            }
            _ => Ok(false),
        }
    }

    /// Take the next eventless or internal-event microstep: eventless
    /// transitions first, else the internal events in their order, an event
    /// that enables nothing being dropped. False when the configuration is
    /// halted, or stable with an empty queue.
    ///
    /// It ends: each pass either takes a microstep, which counts against the
    /// bound, or removes one event from the internal queue, which only
    /// microsteps, the finite entry before and selections that count against
    /// the bound fill: a selection that queues `error.execution` and takes
    /// no transition counts as one microstep.
    fn advance(&mut self) -> Result<bool, StepError> {
        while !self.halted()? {
            let (cands, _, failed) = self.select(None)?;
            if !cands.is_empty() {
                self.microstep(&cands, None)?;
                return Ok(true);
            }
            if failed {
                self.tick()?;
            }
            let Some(ev) = self.queue.pop_front() else {
                break;
            };
            let (cands, _, failed) = self.select(Some(&ev))?;
            if !cands.is_empty() {
                self.microstep(&cands, Some(&ev))?;
                return Ok(true);
            }
            if failed {
                self.tick()?;
            }
        }
        Ok(false)
    }

    /// Run eventless transitions and queued internal events until neither
    /// remains, within the bound.
    fn settle(&mut self) -> Result<(), StepError> {
        while self.advance()? {}
        Ok(())
    }

    /// The run after one microstep, as the caller holds it between
    /// microsteps.
    fn into_micro(mut self, outcome: Outcome, blocked: Vec<Blocked>) -> Result<Micro, StepError> {
        let produced = self.queue.len().saturating_sub(self.produced_at.len());
        let fresh: Vec<Event> = self.queue.drain(produced..).collect();
        Ok(Micro {
            configuration: self.view()?,
            microstep: self.microsteps.pop(),
            actions: self.actions,
            outcome,
            blocked,
            queue: self.queue,
            produced: self
                .produced_at
                .into_iter()
                .zip(fresh)
                .map(|((after, by), event)| Produced { after, by, event })
                .collect(),
            count: self.micro,
            trace: self.trace,
        })
    }
}

/// What a live entry gives: the states entered, in document order; the
/// actions of the history defaults taken, each with its history state; and
/// the compound states entered by default.
struct Entered {
    set: BTreeSet<usize>,
    defaults: Vec<(usize, ActionId)>,
    by_default: HashSet<usize>,
}

/// One visit of a live entry: a procedure of the W3C algorithm's Appendix D,
/// kept on the stack of [`Entering`] in place of a recursive call, so that
/// no chart and no recorded history nests calls past the thread's stack.
#[derive(Debug, Clone, Copy)]
enum Visit {
    /// `addDescendantStatesToEnter` of the state at the position.
    Descend(usize),
    /// One ancestor that `addAncestorStatesToEnter` meets: it is entered,
    /// and when it is a parallel state each of its regions is visited.
    Ancestor(usize),
    /// A region of a parallel state, descended into unless a state of its
    /// subtree is entered already.
    Region(usize),
}

/// The live entry of one microstep, or of the first configuration: section
/// 3.13's entry set over the entry sets the chart stores, with every history
/// state replaced before the set is built.
///
/// A stored set holds a history state as itself, and it holds back the
/// regions of each parallel state at or below the parent of a history state
/// it enters (see [`ExitEntry`](crate::resolve::ExitEntry)). For each set,
/// [`Self::stored`] takes four steps:
///
/// 1. it enters the states of the set that are not history states and lie
///    inside the domain;
/// 2. it replaces the history states of the set whose parent the domain
///    holds, lies inside or is, all at once, by [`substitute`]: each by the
///    states its record holds, or else by its default, a history state that
///    default names replaced in turn; and descends into each state that
///    replaced them, in document order, as Appendix D's
///    `addDescendantStatesToEnter` does, a compound state by its initial
///    list replaced in the same way, as a whole;
/// 3. it walks the ancestors of each of those states up to the domain (the
///    root for the chart's initial entry), entering every region of a
///    parallel ancestor that no entered state covers, as
///    `addAncestorStatesToEnter` does;
/// 4. it completes the states of the set: each region of a parallel state
///    the set holds back that no entered state covers is entered by
///    default, and a compound state of the set with no entered child takes
///    its default entry (3.13, clause 2), which adds nothing on a chart the
///    check admits.
///
/// Replacing every history state first is what sections 3.10.2 and 3.13
/// say: the transition behaves "as if" it had taken the stored or default
/// configuration "as its target", and the effective targets are the targets
/// "with any history states being replaced". Appendix D's pseudocode
/// instead completes the parent's parallel states after each history state,
/// so a region completed by default for one history state gets a second
/// child from the next, and its result depends on the order the list is
/// written in.
///
/// The entry holds only proper descendants of the domain, the subtree the
/// microstep exits, as `computeEntrySet`'s prose says: "Ancestors outside
/// of the domain of the transition will not have been exited." Every state
/// that replaces a history state lies inside the domain: a record changes
/// only when its parent is exited, which puts the domain above the parent.
///
/// Three rules bound the work. A history state is replaced once per list
/// replaced, so a default that names another history state, or a cycle of
/// defaults on an edited IR, cannot loop, and the content of its default is
/// noted once per entry. The regions of a parallel state are visited once,
/// since a later visit would find each of them covered, the set only
/// growing. A compound or atomic state that is entered, or that has an
/// entered descendant, is not descended into again.
struct Entering<'t, 'r> {
    run: &'t Run<'r>,
    /// The states entered; whether the subtree of a state holds an entered
    /// state is one lookup, [`Enter::covered`].
    enter: Enter<'t, 'r>,
    /// The history states whose default the entry took, each noted once.
    substituted: HashSet<usize>,
    /// The parallel states whose regions were visited.
    completed: HashSet<usize>,
    /// The actions of the defaults taken, each with its history state, in
    /// the order the defaults were taken.
    defaults: Vec<(usize, ActionId)>,
    /// The visits to make, the next one last.
    stack: Vec<Visit>,
    /// The domain of the set being entered, `None` for the root: every
    /// walk up ends below it.
    domain: Option<usize>,
    /// The compound states entered by default: those Appendix D's
    /// `addDescendantStatesToEnter` adds to `statesForDefaultEntry`, whose
    /// initial content runs after their entry actions.
    by_default: HashSet<usize>,
}

impl<'t, 'r> Entering<'t, 'r> {
    /// An entry of nothing yet, reading the records of `run`.
    fn new(run: &'t Run<'r>) -> Self {
        Self {
            run,
            enter: Enter::new(&run.index),
            substituted: HashSet::new(),
            completed: HashSet::new(),
            defaults: Vec::new(),
            stack: Vec::new(),
            domain: None,
            by_default: HashSet::new(),
        }
    }

    /// Note which compound states of the stored set `entry`, whose row (or
    /// the chart's `initial`) writes `targets`, the set enters by default,
    /// as Appendix D's `addDescendantStatesToEnter` would: a target; a state
    /// that the default entry of a compound state of the set entered by
    /// default names (its initial list, or its first child); and a region of
    /// a parallel state of the set below which no such state lies. A
    /// compound state above a target, or between a compound state entered by
    /// default and a deeper state its default entry names, is entered as an
    /// ancestor (`addAncestorStatesToEnter`) and is not. A history target
    /// counts as a target here; what its record or default enters is noted
    /// by the descent of the states that replace it ([`Self::by_default_entry`]),
    /// and a region of a parallel state the set holds back by the completion
    /// of [`Self::stored`]. The set is in
    /// document order, so a state entered by default is met before the
    /// states its default entry names and the regions between, and the walk
    /// is linear in the set and the depth of the states named.
    ///
    /// The states are a function of the row alone, so the machine finds
    /// them once, at the first microstep that takes the row, and keeps them
    /// in its facts at `slot`: the row's transition's position, or one past
    /// the last for the chart's initial entry.
    fn stored_defaults(
        &mut self,
        slot: usize,
        entry: &[StateId],
        targets: &[StateId],
    ) -> Result<(), StepError> {
        let run: &'t Run<'r> = self.run;
        let Some(facts) = facts_table(run.facts, run.ir).get(slot) else {
            let found = Self::defaults_of(run, entry, targets)?;
            self.by_default.extend(found);
            return Ok(());
        };
        if facts.by_default.get().is_none() {
            let found = Self::defaults_of(run, entry, targets)?;
            facts.by_default.get_or_init(|| found.into());
        }
        if let Some(found) = facts.by_default.get() {
            self.by_default.extend(found.iter().copied());
        }
        Ok(())
    }

    /// The compound states of the stored set `entry`, whose row writes
    /// `targets`, that the set enters by default; see
    /// [`stored_defaults`](Self::stored_defaults).
    fn defaults_of(
        run: &'t Run<'r>,
        entry: &[StateId],
        targets: &[StateId],
    ) -> Result<Vec<usize>, StepError> {
        let index = &run.index;
        let mut found = Vec::new();
        let set: BTreeSet<usize> = entry.iter().map(|s| s.index()).collect();
        let written: HashSet<usize> = targets.iter().map(|t| t.index()).collect();
        let mut above: HashSet<usize> = HashSet::new();
        for &t in targets {
            for a in index.ancestors(t) {
                note_entry_step();
                if !set.contains(&a.index()) || !above.insert(a.index()) {
                    break;
                }
            }
        }
        let mut named: HashSet<usize> = HashSet::new();
        for &s in &set {
            note_entry_step();
            if run.at(s)?.kind != StateKind::Compound {
                continue;
            }
            let parent_kind = match index
                .parent(state_id(s))
                .map(StateId::index)
                .filter(|p| set.contains(p))
            {
                Some(p) => Some(run.at(p)?.kind),
                None => None,
            };
            let by_default = written.contains(&s)
                || (!above.contains(&s)
                    && (named.contains(&s) || parent_kind == Some(StateKind::Parallel)));
            if !by_default {
                continue;
            }
            found.push(s);
            for n in initial_of(index, s) {
                named.insert(n);
                for a in index.ancestors(state_id(n)) {
                    note_entry_step();
                    if a.index() == s || !set.contains(&a.index()) || !above.insert(a.index()) {
                        break;
                    }
                }
            }
        }
        Ok(found)
    }

    /// Enter the stored set `entry` below `domain` (`None` for the root),
    /// by the four steps of [`Entering`]: its states that are not history
    /// states inside the domain; the states that replace its history states,
    /// each descended into; their ancestors below the domain, parallel ones
    /// completed; then the states of the set completed. A state of the set
    /// that is not a proper descendant of the domain is not entered, nor is
    /// a history state whose parent lies outside the domain and does not
    /// hold it. `holder` is what a refusal of a position outside the chart
    /// names.
    fn stored(
        &mut self,
        entry: &[StateId],
        domain: Option<usize>,
        holder: Holder,
    ) -> Result<(), StepError> {
        self.domain = domain;
        let mut history = Vec::new();
        let mut kept = Vec::new();
        for &e in entry {
            if matches!(self.run.state(e, holder)?.kind, StateKind::History(_)) {
                if self.reaches(e.index()) {
                    history.push(e);
                }
            } else if self.inside(e.index()) {
                self.insert(e.index());
                kept.push(e.index());
            }
        }
        let replaced = self.substitute(&history, holder)?;
        let mut visits: Vec<Visit> = replaced.iter().map(|&s| Visit::Descend(s)).collect();
        for &s in &replaced {
            visits.extend(self.walk(s, domain));
        }
        self.schedule(visits);
        self.drain()?;
        for s in kept {
            match self.run.at(s)?.kind {
                // A region left out: the set held the parallel state back.
                StateKind::Parallel
                    if real_kids(&self.run.index, s).any(|r| !self.enter.covered(r)) =>
                {
                    self.regions(s);
                }
                StateKind::Compound if !self.enter.holds_below(s) => self.by_default_entry(s)?,
                _ => {}
            }
            self.drain()?;
        }
        Ok(())
    }

    /// Whether the state at `i` is a proper descendant of the domain.
    fn inside(&self, i: usize) -> bool {
        self.domain
            .is_none_or(|d| self.run.index.is_descendant(state_id(i), state_id(d)))
    }

    /// Whether the history state at `h` is replaced under the domain: its
    /// parent is the domain, lies inside it, or holds it.
    fn reaches(&self, h: usize) -> bool {
        let (Some(d), Some(p)) = (self.domain, self.run.index.parent(state_id(h))) else {
            return true;
        };
        let (index, d) = (&self.run.index, state_id(d));
        p == d || index.is_descendant(p, d) || index.is_descendant(d, p)
    }

    /// The states that replace the list `list`, by [`substitute`] over the
    /// records of the run, in document order without repeats: each state
    /// that is not a history state, the states of each record taken, and
    /// those of each default taken. The actions of each default taken are
    /// noted, once per history state for the entry.
    fn substitute(&mut self, list: &[StateId], holder: Holder) -> Result<Vec<usize>, StepError> {
        let run: &'t Run<'r> = self.run;
        let mut out: BTreeSet<usize> = BTreeSet::new();
        let (defaults, substituted) = (&mut self.defaults, &mut self.substituted);
        substitute(
            &run.index,
            &run.history,
            list,
            holder,
            |taken| match taken {
                Taken::State(s) => {
                    out.insert(s);
                }
                Taken::Record(record) => out.extend(record.iter().copied()),
                Taken::Default(h, action_ids) => {
                    if substituted.insert(h) {
                        defaults.extend(action_ids.iter().map(|&id| (h, id)));
                    }
                }
            },
        )?;
        Ok(out.into_iter().collect())
    }

    /// The visits of `addAncestorStatesToEnter` for the state at `i` and
    /// `stop`: its proper ancestors below `stop`, nearest first, or all of
    /// them when `stop` is none of them; in either case only those that are
    /// proper descendants of the domain, so that no walk leaves the subtree
    /// the microstep exits.
    fn walk(&self, i: usize, stop: Option<usize>) -> impl Iterator<Item = Visit> + 't {
        let run: &'t Run<'r> = self.run;
        let domain = self.domain.map(state_id);
        run.index
            .ancestors(state_id(i))
            .take_while(move |&a| {
                Some(a.index()) != stop && domain.is_none_or(|d| run.index.is_descendant(a, d))
            })
            .map(|a| Visit::Ancestor(a.index()))
    }

    /// Put `visits` on the stack so that they are made in their order, each
    /// with the visits it adds made before the next.
    fn schedule(&mut self, visits: Vec<Visit>) {
        self.stack.extend(visits.into_iter().rev());
    }

    /// Make the visits on the stack until none is left.
    fn drain(&mut self) -> Result<(), StepError> {
        while let Some(visit) = self.stack.pop() {
            note_entry_step();
            match visit {
                Visit::Descend(s) => self.descend(s)?,
                Visit::Ancestor(a) => match self.run.at(a)?.kind {
                    StateKind::History(_) => {}
                    StateKind::Parallel => {
                        self.insert(a);
                        self.regions(a);
                    }
                    _ => self.insert(a),
                },
                Visit::Region(r) => {
                    if !self.enter.covered(r) {
                        self.stack.push(Visit::Descend(r));
                    }
                }
            }
        }
        Ok(())
    }

    /// Appendix D's `addDescendantStatesToEnter` of the state at `s`: a
    /// parallel state is entered with its regions, a compound state by
    /// default ([`Self::by_default_entry`]), and an atomic or final state
    /// alone. No history state is met here: each is replaced before the
    /// descent, and a history state an edited IR names where a state is
    /// expected enters nothing.
    fn descend(&mut self, s: usize) -> Result<(), StepError> {
        match self.run.at(s)?.kind {
            StateKind::History(_) => {}
            StateKind::Parallel => {
                self.insert(s);
                self.regions(s);
            }
            _ if self.enter.covered(s) => {}
            StateKind::Compound => self.by_default_entry(s)?,
            StateKind::Atomic | StateKind::Final => self.insert(s),
        }
        Ok(())
    }

    /// Enter the compound state at `s` by default: the state itself, noted
    /// as entered by default, then the states that replace its initial list
    /// as a whole, each descended into, and the states between each and `s`.
    fn by_default_entry(&mut self, s: usize) -> Result<(), StepError> {
        self.insert(s);
        self.by_default.insert(s);
        let initial: Vec<StateId> = initial_of(&self.run.index, s)
            .into_iter()
            .map(state_id)
            .collect();
        let replaced = self.substitute(&initial, Holder::State(s))?;
        let mut visits: Vec<Visit> = replaced.iter().map(|&i| Visit::Descend(i)).collect();
        for &i in &replaced {
            visits.extend(self.walk(i, Some(s)));
        }
        self.schedule(visits);
        Ok(())
    }

    /// Visit each region of the parallel state at `p`, the first time only.
    fn regions(&mut self, p: usize) {
        if self.completed.insert(p) {
            let regions: Vec<Visit> = real_kids(&self.run.index, p).map(Visit::Region).collect();
            self.schedule(regions);
        }
    }

    /// Enter the state at `i`, which covers it and its proper ancestors.
    fn insert(&mut self, i: usize) {
        self.enter.insert(i);
    }

    /// The states entered, in document order, and the actions of the
    /// defaults taken, each with its history state.
    fn finish(self) -> Entered {
        Entered {
            set: self.enter.into_set(),
            defaults: self.defaults,
            by_default: self.by_default,
        }
    }
}

/// Count the visits of a live entry in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_entry_step() {}

#[cfg(test)]
thread_local! {
    /// Visits and ancestor steps of the live entries on this thread.
    static ENTRY_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_entry_step() {
    ENTRY_STEPS.with(|v| v.set(v.get() + 1));
}

/// Count the machines built in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_machine_built() {}

#[cfg(test)]
thread_local! {
    /// Machines built on this thread.
    pub(crate) static MACHINES_BUILT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_machine_built() {
    MACHINES_BUILT.with(|v| v.set(v.get() + 1));
}

/// Count the work of a selection, and of a list of available transitions,
/// in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_select_step() {}

#[cfg(test)]
thread_local! {
    /// Active states visited, rows visited and conflict tests of the
    /// selections on this thread, and the verdicts the lists of available
    /// transitions read and the earlier rows that hold which their shadow
    /// tests read.
    static SELECT_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_select_step() {
    SELECT_STEPS.with(|v| v.set(v.get() + 1));
}

/// Count the configurations a run writes out as ids, for a guard context or
/// for its result, in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_view_built() {}

#[cfg(test)]
thread_local! {
    /// Configurations the runs on this thread wrote out as ids.
    static VIEWS_BUILT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_view_built() {
    VIEWS_BUILT.with(|v| v.set(v.get() + 1));
}

/// Count the ids a run writes into its configuration as ids in unit tests;
/// nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_view_id() {}

#[cfg(test)]
thread_local! {
    /// Ids the runs on this thread wrote into configurations as ids.
    static VIEW_IDS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_view_id() {
    VIEW_IDS.with(|v| v.set(v.get() + 1));
}

/// Count the work of a microstep's exits, of its final-state tests and of
/// the halt tests in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_microstep_step() {}

#[cfg(test)]
thread_local! {
    /// Active states the exit sets and the history records of the
    /// microsteps on this thread visit, the states their final-state tests
    /// visit, and the active states the halt tests read.
    static MICROSTEP_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_microstep_step() {
    MICROSTEP_STEPS.with(|v| v.set(v.get() + 1));
}

/// The most active states a selection reads whole, [`READ_WHOLE`]; a unit
/// test may set it apart, so that every selection of its thread goes through
/// the lookup of the states whose rows take the event, or none does.
#[cfg(not(test))]
#[inline(always)]
fn read_whole() -> usize {
    READ_WHOLE
}

#[cfg(test)]
thread_local! {
    /// The most active states a selection on this thread reads whole.
    static READ_WHOLE_AT: std::cell::Cell<usize> = const { std::cell::Cell::new(READ_WHOLE) };
}

#[cfg(test)]
fn read_whole() -> usize {
    READ_WHOLE_AT.with(std::cell::Cell::get)
}

#[cfg(test)]
mod tests {
    use super::{
        ENTRY_STEPS, MICROSTEP_STEPS, READ_WHOLE, READ_WHOLE_AT, SELECT_STEPS, VIEW_IDS,
        VIEWS_BUILT,
    };
    use crate::interpret::{Env, Event, Limits, Machine, StepError, guards_by_text};
    use crate::model::{Action, HistoryKind, State, Statechart, Transition};
    use crate::resolve::{IrError, IrTable, resolve};

    /// A parallel state of `n` regions of two states each, every region
    /// moving to its second state on `go`.
    fn wide(n: usize) -> crate::resolve::ResolvedChart {
        let regions = (0..n)
            .map(|i| {
                let mut a = State::atomic(format!("r{i}a"));
                a.transitions.push(Transition::new("go", format!("r{i}b")));
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![a, State::atomic(format!("r{i}b"))],
                )
            })
            .collect();
        resolve(&Statechart::new("p", vec![State::parallel("p", regions)])).expect("resolves")
    }

    /// The selection work of one step on `wide(n)`, with the number of
    /// active states and of rows the leaves hold.
    fn work_of_a_wide_step(n: usize) -> (u64, u64) {
        let ir = wide(n);
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let cfg = machine.initial(&env).expect("initial").configuration;
        let size = (cfg.active.len() + n) as u64;
        SELECT_STEPS.with(|v| v.set(0));
        let next = machine.step(&cfg, &Event::new("go"), &env).expect("step");
        assert_eq!(next.configuration.active.len(), 2 * n + 1);
        assert!(next.configuration.is_active(&format!("r{}b", n - 1)));
        (SELECT_STEPS.with(std::cell::Cell::get), size)
    }

    #[test]
    fn selection_skips_an_active_history_state() {
        let mut work = State::compound(
            "work",
            "a",
            vec![
                State::history("h", crate::model::HistoryKind::Shallow),
                State::atomic("a"),
            ],
        );
        work.transitions.push(Transition::new("out", "done"));
        let ir = resolve(&Statechart::new(
            "work",
            vec![work, State::final_state("done")],
        ))
        .expect("resolves");
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let mut run = machine.run(&env);
        for id in ["work", "h"] {
            let at = run.pos_of(id).expect("a state of the chart");
            run.active.insert(at);
        }
        let (selected, blocked, _) = run.select(Some(&Event::new("out"))).expect("select");
        assert!(selected.is_empty(), "{selected:?}");
        assert!(blocked.is_empty());
    }

    #[test]
    fn a_wide_parallel_step_stays_within_its_budget() {
        // The step takes two selections, the event's and one eventless pass,
        // each visiting every active state and every row of the leaves, and
        // the event's adds at most two conflict tests per transition.
        const C: u64 = 4;
        let (small, small_size) = work_of_a_wide_step(1_000);
        let (large, large_size) = work_of_a_wide_step(3_000);
        for (count, size) in [(small, small_size), (large, large_size)] {
            assert!(count >= size, "{count} steps for {size}");
            assert!(count <= C * size, "{count} steps for {size}");
        }
        assert!(
            large < 4 * small,
            "{large} at 3,000 against {small} at 1,000"
        );
    }

    /// A top-level state `s` whose row on `go` enters `c0`, the first of `n`
    /// compound states each nested in the one before, every one entered by
    /// default down to the leaf `leaf`.
    fn nested_by_default(n: usize) -> crate::resolve::ResolvedChart {
        let mut inner = State::atomic("leaf");
        for i in (0..n).rev() {
            let first = inner.id.clone();
            inner = State::compound(format!("c{i}"), first, vec![inner]);
        }
        let mut s = State::atomic("s");
        s.transitions.push(Transition::new("go", "c0"));
        resolve(&Statechart::new("s", vec![s, inner])).expect("resolves")
    }

    #[test]
    fn the_states_a_row_enters_by_default_are_found_once_per_machine() {
        // The compound states a row's entry set enters by default are a
        // function of the row: a second step that takes the row reads the
        // machine's facts, not the entry set again, so it takes at least one
        // step fewer for each state of that set.
        let n = 50;
        let ir = nested_by_default(n);
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let start = machine.initial(&env).expect("initial").configuration;
        let [first, second] = [(); 2].map(|()| {
            ENTRY_STEPS.with(|v| v.set(0));
            let next = machine.step(&start, &Event::new("go"), &env).expect("step");
            assert!(next.configuration.is_active("leaf"));
            assert_eq!(next.configuration.active.len(), n + 1);
            ENTRY_STEPS.with(std::cell::Cell::get)
        });
        eprintln!("{first} entry steps at the first step, {second} at the second");
        assert!(
            second + n as u64 <= first,
            "{second} entry steps at the second step against {first} at the first"
        );
    }

    /// A top-level state `a` whose row on `go` and whose eventless row both
    /// have a guard, beside a top-level `b` they target.
    fn guarded_both_ways() -> crate::resolve::ResolvedChart {
        let mut a = State::atomic("a");
        a.transitions
            .push(Transition::new("go", "b").with_guard("ready"));
        a.transitions
            .push(Transition::eventless("b").with_guard("ready"));
        resolve(&Statechart::new("a", vec![a, State::atomic("b")])).expect("resolves")
    }

    #[test]
    fn a_step_builds_the_configuration_it_shows_its_guards_once() {
        // The event's selection asks the row on `go`, the eventless one after
        // it asks the eventless row, and the result names the configuration:
        // the guards do not read the configuration as ids, so it is written
        // out once, for the result.
        let ir = guarded_both_ways();
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| false, |_| true);
        let env = Env::new(&guards);
        let start = machine.initial(&env).expect("initial").configuration;
        VIEWS_BUILT.with(|v| v.set(0));
        let next = machine.step(&start, &Event::new("go"), &env).expect("step");
        assert!(!next.fired());
        assert_eq!(next.blocked.len(), 1, "{:?}", next.blocked);
        assert_eq!(next.configuration, start);
        assert_eq!(VIEWS_BUILT.with(std::cell::Cell::get), 1);
    }

    /// A parallel state of `n` regions of one state each beside the region
    /// `c`, a chain of `n + 1` states in which `c{k}` goes to `c{k + 1}` on
    /// `e{k}` under the guard `ok` and raises `e{k + 1}`; `c` is the last
    /// region, or the first when `chain_first` holds.
    fn chain_with_idle_regions(n: usize, chain_first: bool) -> crate::resolve::ResolvedChart {
        let mut regions: Vec<State> = (0..n).map(|j| State::atomic(format!("i{j}"))).collect();
        let chain = (0..=n)
            .map(|k| {
                let mut c = State::atomic(format!("c{k}"));
                if k < n {
                    c.transitions.push(
                        Transition::new(format!("e{k}"), format!("c{}", k + 1))
                            .with_guard("ok")
                            .with_action(Action::raise(format!("e{}", k + 1))),
                    );
                }
                c
            })
            .collect();
        let at = if chain_first { 0 } else { regions.len() };
        regions.insert(at, State::compound("c", "c0", chain));
        resolve(&Statechart::new("p", vec![State::parallel("p", regions)])).expect("resolves")
    }

    #[test]
    fn a_step_of_many_guarded_microsteps_writes_each_changed_id_once() {
        // `e0` takes `n` microsteps, each asking one guard that does not read
        // the configuration as ids, so it is written out once, for the
        // result: twice the regions and microsteps write at most twice the
        // ids, and a constant, where a configuration written whole after
        // each microstep is quadratic.
        let [small, large] = [400, 800].map(|n: usize| {
            let ir = chain_with_idle_regions(n, false);
            let machine = Machine::try_new(&ir).expect("admitted");
            let guards = guards_by_text(|_| true, |_| true);
            let env = Env::new(&guards);
            let start = machine.initial(&env).expect("initial").configuration;
            VIEW_IDS.with(|v| v.set(0));
            let next = machine.step(&start, &Event::new("e0"), &env).expect("step");
            assert!(next.configuration.is_active(&format!("c{n}")));
            assert_eq!(next.microsteps.len(), n);
            VIEW_IDS.with(std::cell::Cell::get)
        });
        println!("ids written: {small} at 400 regions, {large} at 800");
        assert!(small >= 400, "{small} ids at 400 regions");
        assert!(large <= 2 * small + 8, "{large} at 800 against {small}");
    }

    #[test]
    fn a_step_of_many_guarded_microsteps_before_idle_regions_is_linear_in_them() {
        // The region that changes is the first, so each id a microstep takes
        // out or puts in stands before the ids of the `n` idle regions. The
        // configuration as ids is written once and no id is moved, so twice
        // the regions and microsteps cost at most twice the ids, and a
        // constant, where a list of ids kept up to date by each microstep
        // moves the idle regions' ids at each, quadratic in all.
        let [small, large] = [400, 800].map(|n: usize| {
            let ir = chain_with_idle_regions(n, true);
            let machine = Machine::try_new(&ir).expect("admitted");
            let guards = guards_by_text(|_| true, |_| true);
            let env = Env::new(&guards);
            let start = machine.initial(&env).expect("initial").configuration;
            VIEW_IDS.with(|v| v.set(0));
            let next = machine.step(&start, &Event::new("e0"), &env).expect("step");
            assert!(next.configuration.is_active(&format!("c{n}")));
            assert_eq!(next.microsteps.len(), n);
            VIEW_IDS.with(std::cell::Cell::get)
        });
        println!("ids written: {small} at 400 regions, {large} at 800");
        assert!(small >= 400, "{small} ids at 400 regions");
        assert!(large <= 2 * small + 8, "{large} at 800 against {small}");
    }

    #[test]
    fn a_guard_that_reads_the_configuration_is_shown_the_one_of_its_microstep() {
        // The guard of the row out of `c{k}` holds when the configuration as
        // ids shows `c{k}` active, and not the `c{k - 1}` the microstep before
        // left. One written before a microstep and read after it shows
        // neither, and the chain stops at `c1`.
        let n = 20;
        let ir = chain_with_idle_regions(n, true);
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = crate::interpret::guard_fn(
            |_, _, ctx| {
                let shown = ctx.configuration();
                let Some(k) = shown
                    .active
                    .iter()
                    .find_map(|id| id.strip_prefix('c').and_then(|k| k.parse::<usize>().ok()))
                else {
                    return Ok(false);
                };
                let left = k.checked_sub(1).map(|j| format!("c{j}"));
                Ok(ctx.is_active(&format!("c{k}"))
                    && left.is_none_or(|left| !shown.is_active(&left)))
            },
            |_, _, _| Ok(true),
        );
        let env = Env::new(&guards);
        let start = machine.initial(&env).expect("initial").configuration;
        VIEWS_BUILT.with(|v| v.set(0));
        let next = machine.step(&start, &Event::new("e0"), &env).expect("step");
        assert!(next.configuration.is_active(&format!("c{n}")), "{next:?}");
        assert_eq!(next.microsteps.len(), n);
        // One configuration for each microstep's guard, and none after the
        // last, whose configuration the result reads.
        assert_eq!(VIEWS_BUILT.with(std::cell::Cell::get), n as u64 + 1);
    }

    /// A top-level compound state `p`, with a deep history child, holding a
    /// compound state `c` of `n` atomic children, the last of them its
    /// initial state; `leave` goes from `p` to a top-level `out`.
    fn one_wide_level(n: usize) -> crate::resolve::ResolvedChart {
        let leaves = (0..n).map(|i| State::atomic(format!("a{i}"))).collect();
        let mut p = State::compound(
            "p",
            "c",
            vec![
                State::history("h", HistoryKind::Deep),
                State::compound("c", format!("a{}", n - 1), leaves),
            ],
        );
        p.transitions.push(Transition::new("leave", "out"));
        resolve(&Statechart::new("p", vec![p, State::atomic("out")])).expect("resolves")
    }

    #[test]
    fn a_deep_record_reads_its_active_states_without_their_children() {
        // The record of `h` keeps the last child of `c`, the one active leaf
        // below `p`: it reads `c` and that child, and tells that `c` is not
        // a leaf from the active state after it, not from the children of
        // `c` before its active one.
        let [small, large] = [1_000, 3_000].map(|n| {
            let (count, exited, _) = microstep_work(&one_wide_level(n), &[], "leave");
            assert_eq!(exited, 3);
            count
        });
        assert!(small <= 16, "{small} steps at 1,000 children");
        assert_eq!(
            small, large,
            "{large} at 3,000 children against {small} at 1,000"
        );
    }

    /// `n` top-level states in a ring, each moving to the next on `go`.
    fn ring(n: usize) -> crate::resolve::ResolvedChart {
        let states = (0..n)
            .map(|i| {
                let mut s = State::atomic(format!("s{i}"));
                s.transitions
                    .push(Transition::new("go", format!("s{}", (i + 1) % n)));
                s
            })
            .collect();
        resolve(&Statechart::new("s0", states)).expect("resolves")
    }

    /// The selection work of one step on `ring(n)`, which takes one row.
    fn work_of_one_row_of_a_ring(n: usize) -> u64 {
        let ir = ring(n);
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let cfg = machine.initial(&env).expect("initial").configuration;
        SELECT_STEPS.with(|v| v.set(0));
        let next = machine.step(&cfg, &Event::new("go"), &env).expect("step");
        assert!(next.configuration.is_active("s1"));
        SELECT_STEPS.with(std::cell::Cell::get)
    }

    #[test]
    fn a_step_that_takes_one_row_of_many_stays_within_its_budget() {
        // The step's selections visit the one active state and its row, and
        // the transition taken is recognised as new in one test, whatever
        // the number of rows the chart holds: no work of the step grows with
        // the chart's transition table.
        const C: u64 = 16;
        let [small, large] = [1_000, 3_000].map(work_of_one_row_of_a_ring);
        assert!(small <= C, "{small} steps on a ring of 1,000");
        assert_eq!(small, large, "{large} on a ring of 3,000 against {small}");
    }

    /// One state of `n` rows, each a transition on an event of its own.
    fn many_rows(n: usize) -> crate::resolve::ResolvedChart {
        let mut s = State::atomic("s");
        for j in 0..n {
            s.transitions.push(Transition::new(format!("e{j}"), "s"));
        }
        resolve(&Statechart::new("s", vec![s])).expect("resolves")
    }

    #[test]
    fn an_available_call_on_a_state_of_many_rows_stays_within_its_budget() {
        // Every row holds and none covers another, so each is asked once and
        // its verdict read once, and its shadow test reads only the earlier
        // rows that hold under a name that takes its event, none here, where
        // a test against every earlier row that holds would be quadratic in
        // the rows of the state.
        let [small, large] = [1_000, 3_000].map(|n: usize| {
            let ir = many_rows(n);
            let machine = Machine::try_new(&ir).expect("admitted");
            let guards = guards_by_text(|_| true, |_| true);
            let env = Env::new(&guards);
            let cfg = machine.initial(&env).expect("initial").configuration;
            SELECT_STEPS.with(|v| v.set(0));
            let rows = machine.available(&cfg, &env).expect("available");
            let count = SELECT_STEPS.with(std::cell::Cell::get);
            assert_eq!(rows.len(), n);
            assert!(
                rows.iter()
                    .all(|row| row.verdict == crate::interpret::Verdict::Holds)
            );
            (count, n as u64)
        });
        assert_linear(small, large);
    }

    #[test]
    fn an_available_call_on_rows_that_share_a_first_name_stays_within_its_budget() {
        // Each row is `a.b x{j}`, whose descriptors in canonical order start
        // with `a.b`: every one holds and is kept under `a.b`, and none
        // covers another, since no earlier row takes `x{j}`. The
        // shadow test reads the rows kept under the names that take the
        // row's rarest descriptor, none here, where a test against every
        // row kept under its first descriptor would be quadratic.
        let [small, large] = [1_000, 3_000].map(|n: usize| {
            let mut s = State::atomic("s");
            for j in 0..n {
                s.transitions
                    .push(Transition::new(format!("a.b x{j}"), "s"));
            }
            let ir = resolve(&Statechart::new("s", vec![s])).expect("resolves");
            let machine = Machine::try_new(&ir).expect("admitted");
            let guards = guards_by_text(|_| true, |_| true);
            let env = Env::new(&guards);
            let cfg = machine.initial(&env).expect("initial").configuration;
            SELECT_STEPS.with(|v| v.set(0));
            let rows = machine.available(&cfg, &env).expect("available");
            let count = SELECT_STEPS.with(std::cell::Cell::get);
            assert_eq!(rows.len(), n);
            assert!(
                rows.iter()
                    .all(|row| row.verdict == crate::interpret::Verdict::Holds)
            );
            (count, n as u64)
        });
        assert_linear(small, large);
    }

    #[test]
    fn the_shadow_test_by_name_agrees_with_a_test_against_every_earlier_row() {
        // One state of three rows, each with an event attribute of `LISTS`,
        // for each ordered choice of three. A row is shadowed exactly when
        // an earlier row that holds and is not shadowed covers it.
        const LISTS: [&str; 9] = ["a", "a.b", "a.b.c", "a.c", "ab", "b", "a b", "a.b c", "*"];
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let mut shadowed = 0;
        for x in LISTS {
            for y in LISTS {
                for z in LISTS {
                    let mut s = State::atomic("s");
                    for event in [x, y, z] {
                        s.transitions.push(Transition::new(event, "s"));
                    }
                    let ir = resolve(&Statechart::new("s", vec![s])).expect("resolves");
                    let machine = Machine::try_new(&ir).expect("admitted");
                    let cfg = machine.initial(&env).expect("initial").configuration;
                    let rows = machine.available(&cfg, &env).expect("available");
                    assert_eq!(rows.len(), 3);
                    let mut holding: Vec<&[super::EventDescriptor]> = Vec::new();
                    for row in &rows {
                        let expected = holding
                            .iter()
                            .any(|earlier| super::covers(earlier, row.descriptors));
                        let verdict = row.verdict == crate::interpret::Verdict::Shadowed;
                        assert_eq!(verdict, expected, "{x} / {y} / {z}");
                        if expected {
                            shadowed += 1;
                        } else {
                            holding.push(row.descriptors);
                        }
                    }
                }
            }
        }
        assert!(shadowed > 0, "no row shadowed");
    }

    /// A parallel state of `n` regions of two states each, beside a
    /// top-level state `out`. On `go` the first state of each region in the
    /// first half moves to its second state, inside its region, and the first
    /// state of each region in the second half moves to `out`, whose domain is
    /// the root.
    fn split(n: usize) -> crate::resolve::ResolvedChart {
        let regions = (0..n)
            .map(|i| {
                let target = if i < n / 2 {
                    format!("r{i}b")
                } else {
                    "out".to_owned()
                };
                let mut a = State::atomic(format!("r{i}a"));
                a.transitions.push(Transition::new("go", target));
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![a, State::atomic(format!("r{i}b"))],
                )
            })
            .collect();
        resolve(&Statechart::new(
            "p",
            vec![State::parallel("p", regions), State::atomic("out")],
        ))
        .expect("resolves")
    }

    /// The selection work of one step on `split(n)`, with the number of
    /// active states and of rows the leaves hold.
    fn work_of_a_split_step(n: usize) -> (u64, u64) {
        let ir = split(n);
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let cfg = machine.initial(&env).expect("initial").configuration;
        let size = (cfg.active.len() + n) as u64;
        SELECT_STEPS.with(|v| v.set(0));
        let next = machine.step(&cfg, &Event::new("go"), &env).expect("step");
        assert_eq!(next.configuration.active.len(), 2 * n + 1);
        assert!(next.configuration.is_active(&format!("r{}b", n / 2 - 1)));
        assert!(next.configuration.is_active(&format!("r{}a", n / 2)));
        assert!(!next.configuration.is_active("out"));
        (SELECT_STEPS.with(std::cell::Cell::get), size)
    }

    /// A holder whose `borrow` returns its first chart until it is switched,
    /// and its second chart after.
    struct Switching {
        first: crate::resolve::ResolvedChart,
        then: crate::resolve::ResolvedChart,
        switched: std::cell::Cell<bool>,
    }

    impl std::borrow::Borrow<crate::resolve::ResolvedChart> for &Switching {
        fn borrow(&self) -> &crate::resolve::ResolvedChart {
            if self.switched.get() {
                &self.then
            } else {
                &self.first
            }
        }
    }

    #[test]
    fn a_position_outside_the_chart_is_refused_by_its_lookup() {
        // The machine holds positions of the chart it checked. A chart of
        // one state put in its place leaves them outside the table, and each
        // lookup of such a position is refused, never indexed.
        let switching = Switching {
            first: wide(2),
            then: resolve(&Statechart::new("x", vec![State::atomic("x")])).expect("resolves"),
            switched: std::cell::Cell::new(false),
        };
        let machine = Machine::try_new(&switching).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let cfg = machine.initial(&env).expect("initial").configuration;
        switching.switched.set(true);
        let answers = [
            machine.step(&cfg, &Event::new("go"), &env).map(|_| ()),
            machine.candidates(&cfg).map(|_| ()),
        ];
        for answer in answers {
            assert!(
                matches!(
                    answer,
                    Err(StepError::Ir(IrError::OutOfRange {
                        table: IrTable::States,
                        ..
                    }))
                ),
                "{answer:?}"
            );
        }
    }

    #[test]
    fn transitions_that_lose_to_many_kept_ones_stay_within_the_budget() {
        // Each transition to `out` conflicts with every transition kept in
        // the first half and loses to the first of them; the step's count
        // stays linear only if each such loser stops at the first kept
        // transition it is tested against.
        const C: u64 = 4;
        let (small, small_size) = work_of_a_split_step(1_000);
        let (large, large_size) = work_of_a_split_step(3_000);
        for (count, size) in [(small, small_size), (large, large_size)] {
            assert!(count >= size, "{count} steps for {size}");
            assert!(count <= C * size, "{count} steps for {size}");
        }
        assert!(
            large < 4 * small,
            "{large} at 3,000 against {small} at 1,000"
        );
    }

    /// The compound state `w`, whose initial names the parallel state `q` of
    /// `n` regions of two states each, every region moving to its second
    /// state on `go`, beside `w`'s deep history child `hw`; `out` leaves `w`
    /// for `x`, whose `back` enters `hw`.
    fn deep_above_wide(n: usize) -> crate::resolve::ResolvedChart {
        let regions = (0..n)
            .map(|i| {
                let mut a = State::atomic(format!("r{i}a"));
                a.transitions.push(Transition::new("go", format!("r{i}b")));
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![a, State::atomic(format!("r{i}b"))],
                )
            })
            .collect();
        let mut w = State::compound(
            "w",
            "q",
            vec![
                State::history("hw", HistoryKind::Deep),
                State::parallel("q", regions),
            ],
        );
        w.transitions.push(Transition::new("out", "x"));
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("back", "hw"));
        resolve(&Statechart::new("w", vec![w, x])).expect("resolves")
    }

    /// The work of the entry that restores the record of `hw` on
    /// `deep_above_wide(n)`, after `go` and `out`, with the number of states
    /// it enters.
    fn work_of_a_wide_restore(n: usize) -> (u64, u64) {
        let ir = deep_above_wide(n);
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let mut cfg = machine.initial(&env).expect("initial").configuration;
        for event in ["go", "out"] {
            cfg = machine
                .step(&cfg, &Event::new(event), &env)
                .expect("step")
                .configuration;
        }
        assert_eq!(cfg.active, ["x"]);
        ENTRY_STEPS.with(|v| v.set(0));
        let back = machine.step(&cfg, &Event::new("back"), &env).expect("step");
        let active = &back.configuration.active;
        assert_eq!(active.len(), 2 * n + 2);
        assert!((0..n).all(|i| back.configuration.is_active(&format!("r{i}b"))));
        (ENTRY_STEPS.with(std::cell::Cell::get), active.len() as u64)
    }

    #[test]
    fn a_wide_restore_visits_each_region_once() {
        // Each of the n recorded leaves walks up through `q` to `w`; the
        // regions of `q` are visited at the first walk only, so the work is
        // linear in the states entered, where a visit at every walk would be
        // quadratic.
        const C: u64 = 8;
        let (small, small_size) = work_of_a_wide_restore(1_000);
        let (large, large_size) = work_of_a_wide_restore(3_000);
        for (count, size) in [(small, small_size), (large, large_size)] {
            assert!(count >= size, "{count} steps for {size}");
            assert!(count <= C * size, "{count} steps for {size}");
        }
        assert!(
            large < 4 * small,
            "{large} at 3,000 against {small} at 1,000"
        );
    }

    /// The microstep work of the step that takes `event` after `before` on
    /// `ir`, with the numbers of states its microsteps exit and enter.
    fn microstep_work(
        ir: &crate::resolve::ResolvedChart,
        before: &[&str],
        event: &str,
    ) -> (u64, u64, u64) {
        let machine = Machine::try_new(ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let mut cfg = machine.initial(&env).expect("initial").configuration;
        for e in before {
            cfg = machine
                .step(&cfg, &Event::new(*e), &env)
                .expect("step")
                .configuration;
        }
        MICROSTEP_STEPS.with(|v| v.set(0));
        let next = machine.step(&cfg, &Event::new(event), &env).expect("step");
        let exited: usize = next.microsteps.iter().map(|m| m.exited.len()).sum();
        let entered: usize = next.microsteps.iter().map(|m| m.entered.len()).sum();
        (
            MICROSTEP_STEPS.with(std::cell::Cell::get),
            exited as u64,
            entered as u64,
        )
    }

    /// Assert that `count` lies in `[size, C x size]` at both sizes, and
    /// that the larger chart, three times the smaller, costs less than four
    /// times as much.
    fn assert_linear(small: (u64, u64), large: (u64, u64)) {
        const C: u64 = 4;
        for (count, size) in [small, large] {
            assert!(count >= size, "{count} steps for {size}");
            assert!(count <= C * size, "{count} steps for {size}");
        }
        assert!(
            large.0 < 4 * small.0,
            "{} at 3,000 against {} at 1,000",
            large.0,
            small.0
        );
    }

    #[test]
    fn the_exit_sets_of_a_wide_step_stay_within_their_budget() {
        // Each region's transition exits one state of its own region; the
        // exit sets visit the active states below each domain only, where a
        // pass over the whole configuration per transition would be
        // quadratic.
        let [small, large] = [1_000, 3_000].map(|n| {
            let (count, exited, _) = microstep_work(&wide(n), &[], "go");
            assert_eq!(exited, n as u64);
            (count, exited)
        });
        assert_linear(small, large);
    }

    /// A parallel state `p` of `n` regions beside a top-level state `out`.
    /// Each region is a compound state with a history child of `kind`, `a`,
    /// `b` and a final state `f`: `go` moves each `a` to `b`, `finish` each
    /// `b` to `f`, `close` the `b` of each region in the second half to `f`,
    /// and `leave` goes from `p` to `out`.
    fn wide_with_histories_and_finals(
        n: usize,
        kind: HistoryKind,
    ) -> crate::resolve::ResolvedChart {
        let regions = (0..n)
            .map(|i| {
                let mut a = State::atomic(format!("r{i}a"));
                a.transitions.push(Transition::new("go", format!("r{i}b")));
                let mut b = State::atomic(format!("r{i}b"));
                b.transitions
                    .push(Transition::new("finish", format!("r{i}f")));
                if 2 * i >= n {
                    b.transitions
                        .push(Transition::new("close", format!("r{i}f")));
                }
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![
                        State::history(format!("r{i}h"), kind),
                        a,
                        b,
                        State::final_state(format!("r{i}f")),
                    ],
                )
            })
            .collect();
        let mut p = State::parallel("p", regions);
        p.transitions.push(Transition::new("leave", "out"));
        resolve(&Statechart::new("p", vec![p, State::atomic("out")])).expect("resolves")
    }

    #[test]
    fn a_wide_exit_through_history_states_stays_within_its_budget() {
        // Leaving `p` exits every region, and each region's history child
        // records the active leaves below its region alone, where a pass
        // over the whole configuration per history child would be
        // quadratic.
        let [small, large] = [1_000, 3_000].map(|n| {
            let ir = wide_with_histories_and_finals(n, HistoryKind::Deep);
            let (count, exited, _) = microstep_work(&ir, &["go", "finish"], "leave");
            assert_eq!(exited, 2 * n as u64 + 1);
            (count, exited)
        });
        assert_linear(small, large);
    }

    #[test]
    fn a_wide_exit_through_shallow_history_states_stays_within_its_budget() {
        // Each region's shallow history child records the active children
        // of its region alone, stepping over the subtree of each, where a
        // pass over the whole configuration per history child would be
        // quadratic.
        let [small, large] = [1_000, 3_000].map(|n| {
            let ir = wide_with_histories_and_finals(n, HistoryKind::Shallow);
            let (count, exited, _) = microstep_work(&ir, &["go", "finish"], "leave");
            assert_eq!(exited, 2 * n as u64 + 1);
            (count, exited)
        });
        assert_linear(small, large);
    }

    #[test]
    fn regions_reaching_final_together_stay_within_their_budget() {
        // Each region reaching its final state asks whether `p` is in a
        // final state. Entry runs in document order, so the regions after
        // the one just entered are not final yet: a test that starts from
        // the last region stops at once, where one that starts from the
        // first walks every region already final, quadratic over the step.
        let [small, large] = [1_000, 3_000].map(|n| {
            let ir = wide_with_histories_and_finals(n, HistoryKind::Deep);
            let (count, exited, entered) = microstep_work(&ir, &["go"], "finish");
            assert_eq!((exited, entered), (n as u64, n as u64));
            (count, exited + entered)
        });
        assert_linear(small, large);
    }

    #[test]
    fn the_done_events_of_regions_reaching_final_select_in_linear_steps() {
        // `finish` brings every region to its final state, which queues the
        // done event of each region and then that of `p`. No row takes a
        // region's done event, and no row is eventless, so those selections
        // read no active state, where a pass over the whole configuration
        // for each event would be quadratic.
        let [small, large] = [1_000, 3_000].map(|n| {
            let ir = wide_with_histories_and_finals(n, HistoryKind::Deep);
            let machine = Machine::try_new(&ir).expect("admitted");
            let guards = guards_by_text(|_| true, |_| true);
            let env = Env::new(&guards);
            let start = machine.initial(&env).expect("initial").configuration;
            let cfg = machine
                .step(&start, &Event::new("go"), &env)
                .expect("go")
                .configuration;
            SELECT_STEPS.with(|v| v.set(0));
            let next = machine
                .step(&cfg, &Event::new("finish"), &env)
                .expect("finish");
            let count = SELECT_STEPS.with(std::cell::Cell::get);
            assert!(next.configuration.is_active(&format!("r{}f", n - 1)));
            (count, n as u64)
        });
        println!(
            "{} selection steps at 1,000 regions, {} at 3,000",
            small.0, large.0
        );
        for (count, n) in [small, large] {
            assert!(count >= n, "{count} steps for {n} regions");
            assert!(count <= 8 * n, "{count} steps for {n} regions");
        }
        assert!(large.0 < 4 * small.0, "{} then {}", small.0, large.0);
    }

    #[test]
    fn regions_reaching_final_after_later_ones_stay_within_their_budget() {
        // The regions of the second half reached their final states in an
        // earlier step, and those of the first half reach theirs now, in
        // document order. Within one microstep the active set only grows, so
        // a region found final stays final: each test resumes at the region
        // where the last one stopped, and the regions already final are read
        // once over the microstep, where reading them again in each test is
        // quadratic.
        let [small, large] = [1_000, 3_000].map(|n| {
            let ir = wide_with_histories_and_finals(n, HistoryKind::Deep);
            let (count, exited, entered) = microstep_work(&ir, &["go", "close"], "finish");
            assert_eq!((exited, entered), (n as u64 / 2, n as u64 / 2));
            (count, n as u64 + exited + entered)
        });
        assert_linear(small, large);
    }

    /// A parallel state `p` of `n` regions, each a compound state whose `a`
    /// moves to a final state `f` on `finish`, and a last region `z` of `n`
    /// atomic states, which `finish` leaves in its first.
    fn wide_beside_a_long_region(n: usize) -> crate::resolve::ResolvedChart {
        let mut regions: Vec<State> = (0..n)
            .map(|i| {
                let mut a = State::atomic(format!("r{i}a"));
                a.transitions
                    .push(Transition::new("finish", format!("r{i}f")));
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![a, State::final_state(format!("r{i}f"))],
                )
            })
            .collect();
        regions.push(State::compound(
            "z",
            "z0",
            (0..n).map(|i| State::atomic(format!("z{i}"))).collect(),
        ));
        resolve(&Statechart::new("p", vec![State::parallel("p", regions)])).expect("resolves")
    }

    #[test]
    fn a_long_region_short_of_its_final_state_is_read_once_per_test() {
        // Each region reaching its final state asks whether `p` is final,
        // and each test stops at `z`, the last region, which is not. Whether
        // `z` is final is read from its active child, not from a pass over
        // its children, so the tests of the microstep stay linear where a
        // pass over the n children of `z` in each would be quadratic.
        let [small, large] = [1_000, 3_000].map(|n| {
            let ir = wide_beside_a_long_region(n);
            let (count, exited, entered) = microstep_work(&ir, &[], "finish");
            assert_eq!((exited, entered), (n as u64, n as u64));
            (count, exited + entered)
        });
        assert_linear(small, large);
    }

    /// Every example of the examples folder, in order of file name, resolved.
    #[cfg(feature = "xml")]
    fn examples() -> Vec<(String, crate::resolve::ResolvedChart)> {
        let dir = format!("{}/examples", env!("CARGO_MANIFEST_DIR"));
        let mut paths: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
            .expect("examples folder readable")
            .map(|entry| entry.expect("examples entry").path())
            .filter(|path| path.extension().is_some_and(|e| e == "scxml"))
            .collect();
        paths.sort();
        paths
            .into_iter()
            .map(|path| {
                let text = std::fs::read_to_string(&path).expect("example readable");
                let chart = crate::parse_xml(&text).expect("example parses");
                let ir = crate::resolve(&chart).expect("example resolves");
                (path.display().to_string(), ir)
            })
            .collect()
    }

    #[cfg(feature = "xml")]
    #[test]
    fn the_borrowed_index_answers_as_the_built_one() {
        use crate::resolve::index::IndexTables;
        use crate::resolve::{IrIndex, StateId};

        for (name, ir) in examples() {
            let tables = IndexTables::new(&ir.states);
            let lent = IrIndex::with_tables(&ir.states, &tables);
            let built = ir.index();
            let n = u32::try_from(ir.states.len()).expect("a position");
            assert_eq!(lent.state_id("no such state"), None, "{name}");
            for s in &ir.states {
                assert_eq!(lent.state_id(&s.id), built.state_id(&s.id), "{name}");
            }
            for a in (0..=n).map(StateId::new) {
                assert_eq!(lent.parent(a), built.parent(a), "{name}");
                assert_eq!(lent.children(a), built.children(a), "{name}");
                assert_eq!(
                    lent.ancestors(a).collect::<Vec<_>>(),
                    built.ancestors(a).collect::<Vec<_>>(),
                    "{name}"
                );
                for d in (0..=n).map(StateId::new) {
                    assert_eq!(
                        lent.is_descendant(d, a),
                        built.is_descendant(d, a),
                        "{name}"
                    );
                }
            }
        }
    }

    /// The descriptors the rows of `takers_chart` draw from; a position past
    /// the last stands for an eventless row.
    const TAKER_DESCRIPTORS: [&str; 10] = [
        "*",
        "a",
        "a.*",
        "a.b",
        "a.b.c",
        "b",
        "a b.*",
        "done",
        "done.state",
        "c",
    ];

    /// The events the runs on `takers_chart` send and its rows raise.
    const TAKER_EVENTS: [&str; 10] = [
        "a",
        "a.b",
        "a.b.c",
        "a.bc",
        "ab",
        "b",
        "b.x",
        "c",
        "d",
        "done.state.r0",
    ];

    /// A row of `takers_chart`: its descriptor's position in
    /// `TAKER_DESCRIPTORS`, its guard (none, one that holds, one that does
    /// not), its target (none, or a region and which of its states; the
    /// position past the last region names `p`) and the event it raises.
    type TakerRow = (usize, u8, Option<(usize, u8)>, Option<usize>);

    /// At most `most` rows of `takers_chart`.
    fn taker_rows(most: usize) -> impl proptest::strategy::Strategy<Value = Vec<TakerRow>> {
        proptest::collection::vec(
            (
                0..=TAKER_DESCRIPTORS.len(),
                0..3_u8,
                proptest::option::of((0..64_usize, 0..4_u8)),
                proptest::option::weighted(0.3, 0..TAKER_EVENTS.len()),
            ),
            0..=most,
        )
    }

    /// The transition `row` gives in a chart of `regions` regions.
    fn taker_row(regions: usize, (descriptor, guard, target, raise): TakerRow) -> Transition {
        let target = target.map(|(r, which)| match r % (regions + 1) {
            r if r == regions => "p".to_string(),
            r => match which {
                0 => format!("r{r}"),
                1 => format!("r{r}a"),
                2 => format!("r{r}b"),
                _ => format!("r{r}f"),
            },
        });
        let to = target.clone().unwrap_or_default();
        let mut row = match TAKER_DESCRIPTORS.get(descriptor) {
            Some(descriptor) => Transition::new(*descriptor, to),
            None => Transition::eventless(to),
        };
        if target.is_none() {
            row.targets.clear();
        }
        row = match guard {
            1 => row.with_guard("yes"),
            2 => row.with_guard("no"),
            _ => row,
        };
        match raise {
            Some(e) => row.with_action(Action::raise(TAKER_EVENTS[e])),
            None => row,
        }
    }

    /// A parallel state `p` with the rows `own`, of a region per entry of
    /// `regions`: a compound state `r<i>` with the entry's third rows, of
    /// the atomic states `r<i>a` and `r<i>b`, with its first and second
    /// rows, and the final state `r<i>f`.
    fn takers_chart(
        regions: &[(Vec<TakerRow>, Vec<TakerRow>, Vec<TakerRow>)],
        own: &[TakerRow],
    ) -> crate::resolve::ResolvedChart {
        let n = regions.len();
        let rows = |rows: &[TakerRow]| rows.iter().map(|&r| taker_row(n, r)).collect::<Vec<_>>();
        let children = regions
            .iter()
            .enumerate()
            .map(|(i, (on_a, on_b, on_region))| {
                let mut a = State::atomic(format!("r{i}a"));
                a.transitions = rows(on_a);
                let mut b = State::atomic(format!("r{i}b"));
                b.transitions = rows(on_b);
                let f = State::final_state(format!("r{i}f"));
                let mut region = State::compound(format!("r{i}"), format!("r{i}a"), vec![a, b, f]);
                region.transitions = rows(on_region);
                region
            })
            .collect();
        let mut p = State::parallel("p", children);
        p.transitions = rows(own);
        resolve(&Statechart::new("p", vec![p])).expect("resolves")
    }

    /// What the initial entry and a step per event in `events` give on
    /// `ir`, each written out, with a configuration of at most `whole`
    /// active states read whole at a selection and a larger one read
    /// through the lookup of the states whose rows take the event.
    fn takers_run(
        ir: &crate::resolve::ResolvedChart,
        events: &[usize],
        whole: usize,
    ) -> Vec<String> {
        READ_WHOLE_AT.with(|v| v.set(whole));
        let guards = guards_by_text(|g| g == "yes", |_| true);
        let env = Env::new(&guards).with_limits(Limits::default().with_max_microsteps(50));
        let machine = Machine::try_new(ir).expect("admitted");
        let mut out = Vec::new();
        let mut at = match machine.initial(&env) {
            Ok(first) => {
                out.push(format!("{first:?}"));
                first.configuration
            }
            Err(e) => {
                out.push(format!("{e:?}"));
                READ_WHOLE_AT.with(|v| v.set(READ_WHOLE));
                return out;
            }
        };
        for &e in events {
            match machine.step(&at, &Event::new(TAKER_EVENTS[e]), &env) {
                Ok(step) => {
                    out.push(format!("{step:?}"));
                    at = step.configuration;
                }
                Err(e) => {
                    out.push(format!("{e:?}"));
                    break;
                }
            }
        }
        READ_WHOLE_AT.with(|v| v.set(READ_WHOLE));
        out
    }

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig {
            cases: 128,
            ..proptest::prelude::ProptestConfig::default()
        })]

        /// A selection that reads only the active states at or below the
        /// state whose own rows take the event, none when no row takes it,
        /// selects what a selection reading every active state selects: for
        /// rows of `*`, of a name and of a name's prefix, of two
        /// descriptors, eventless rows, done events and raised events, with
        /// every selection through the lookup, with the lookup past
        /// `READ_WHOLE` active states, and with none through it.
        #[test]
        fn a_selection_through_the_lookup_of_the_states_taking_the_event_selects_as_a_whole_read(
            regions in proptest::collection::vec(
                (taker_rows(3), taker_rows(3), taker_rows(2)),
                2..=40,
            ),
            own in taker_rows(3),
            events in proptest::collection::vec(0..TAKER_EVENTS.len(), 1..6),
        ) {
            let ir = takers_chart(&regions, &own);
            let whole = takers_run(&ir, &events, usize::MAX);
            proptest::prop_assert_eq!(&takers_run(&ir, &events, 0), &whole);
            proptest::prop_assert_eq!(&takers_run(&ir, &events, READ_WHOLE), &whole);
        }
    }
}
