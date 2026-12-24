//! The check of a configuration against the chart it is used with, and the
//! configuration built from its leaves.

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet};

use compact_str::CompactString;

use super::machine::{Holder, out_of_range};
use super::{Configuration, Machine, StepError};
use crate::model::{HistoryKind, StateKind};
use crate::resolve::{IrIndex, IrTable, ResolvedChart, ResolvedState, StateId};

/// `active` lists no state.
pub(super) const EMPTY: &str = "no state is active";
/// An id the chart does not have.
const UNKNOWN: &str = "a state the chart does not have";
/// A history state is never active.
const HISTORY_ACTIVE: &str = "an active history state";
/// A state whose parent is not in `active`.
pub(super) const ORPHAN: &str = "a state whose parent is not active";
/// A second top-level state, in document order.
pub(super) const SECOND_TOP: &str = "a second active top-level state";
/// A compound state with no active child, or with two.
pub(super) const COMPOUND: &str = "a compound state without exactly one active child";
/// A parallel state with a region that is not active.
pub(super) const PARALLEL: &str = "a parallel state without every region active";
/// A row whose targets, each history state replaced, hold a state and one
/// below it, which section 3.11 allows no state specification.
pub(super) const TARGET_BELOW: &str = "a target with another target below it";
/// A record keyed by a state that is not a history state.
const NOT_HISTORY: &str = "a record of a state that is not a history state";
/// A recorded state a history state of its kind never records.
const OUTSIDE: &str = "a recorded state that its history state does not record";
/// Records no run leaves: history states of one parent recorded from
/// different configurations, or only some of them; a record of no legal
/// configuration; a record below an inactive parent that records nothing,
/// or that records a configuration the inner record does not agree with.
const DISAGREE: &str = "history records that no run leaves";

/// A refusal of the configuration as `reason`, naming `state`.
fn refused(reason: &'static str, state: Option<&str>) -> StepError {
    StepError::Configuration {
        reason,
        state: state.map(CompactString::from),
    }
}

/// The positions of a configuration that passed the check.
pub(super) struct Checked {
    /// The active states.
    pub(super) active: BTreeSet<usize>,
    /// The records, by history state.
    pub(super) history: BTreeMap<usize, BTreeSet<usize>>,
}

/// The state at position `i`, or the refusal of a position outside the
/// table.
pub(super) fn at(ir: &ResolvedChart, i: usize) -> Result<&ResolvedState, StepError> {
    ir.state(StateId::new(u32::try_from(i).unwrap_or(u32::MAX)))
        .ok_or_else(|| out_of_range(IrTable::States, i, Holder::Chart))
}

/// The check of [`Machine::check`], giving the positions it read.
pub(super) fn checked(
    ir: &ResolvedChart,
    index: &IrIndex<'_>,
    cfg: &Configuration,
) -> Result<Checked, StepError> {
    checked_ids(ir, index, &cfg.active, &cfg.history)
}

/// [`checked`] of the active ids `ids` and the records `records`, as a
/// [`Configuration`] or a [`Snapshot`](super::Snapshot) holds them.
pub(super) fn checked_ids(
    ir: &ResolvedChart,
    index: &IrIndex<'_>,
    ids: &[CompactString],
    records: &BTreeMap<CompactString, Vec<CompactString>>,
) -> Result<Checked, StepError> {
    if ids.is_empty() {
        return Err(refused(EMPTY, None));
    }
    let position = |id: &str| -> Result<usize, StepError> {
        note_check_step();
        let s = index
            .state_id(id)
            .ok_or_else(|| refused(UNKNOWN, Some(id)))?;
        at(ir, s.index())?;
        Ok(s.index())
    };
    let active = ids
        .iter()
        .map(|id| position(id))
        .collect::<Result<BTreeSet<_>, _>>()?;
    let mut history = BTreeMap::new();
    for (h, record) in records {
        let recorded = record
            .iter()
            .map(|id| position(id))
            .collect::<Result<BTreeSet<_>, _>>()?;
        history.insert(position(h)?, recorded);
    }

    // Each state is not a history state, and its parent is active; one
    // state is at the top. The active children of each state are counted in
    // one slot per active state, in document order, a parent's slot found by
    // a binary search, so that no table is hashed; a configuration of one
    // state, which has no parent to count, allocates no slot.
    let mut top = false;
    let mut children: Vec<(usize, usize)> = if active.len() > 1 {
        active.iter().map(|&s| (s, 0)).collect()
    } else {
        Vec::new()
    };
    for &s in &active {
        note_check_step();
        let state = at(ir, s)?;
        if matches!(state.kind, StateKind::History(_)) {
            return Err(refused(HISTORY_ACTIVE, Some(&state.id)));
        }
        match state.parent {
            None if top => return Err(refused(SECOND_TOP, Some(&state.id))),
            None => top = true,
            Some(p) => match children.binary_search_by_key(&p.index(), |&(at, _)| at) {
                Ok(slot) => {
                    if let Some((_, count)) = children.get_mut(slot) {
                        *count += 1;
                    }
                }
                Err(_) => return Err(refused(ORPHAN, Some(&state.id))),
            },
        }
    }
    for (slot, &s) in active.iter().enumerate() {
        let state = at(ir, s)?;
        let count = children.get(slot).map_or(0, |&(_, count)| count);
        match state.kind {
            StateKind::Compound if count != 1 => {
                return Err(refused(COMPOUND, Some(&state.id)));
            }
            StateKind::Parallel => {
                for &r in index.children(StateId::new(u32::try_from(s).unwrap_or(u32::MAX))) {
                    note_check_step();
                    let region = at(ir, r.index())?;
                    if !matches!(region.kind, StateKind::History(_)) && !active.contains(&r.index())
                    {
                        return Err(refused(PARALLEL, Some(&state.id)));
                    }
                }
            }
            _ => {}
        }
    }

    // Each record is a history state's, and holds what such a state
    // records: children of its parent for a shallow one, atomic or final
    // descendants of its parent for a deep one.
    for (&h, record) in &history {
        let state = at(ir, h)?;
        let StateKind::History(kind) = state.kind else {
            return Err(refused(NOT_HISTORY, Some(&state.id)));
        };
        for &r in record {
            note_check_step();
            let recorded = at(ir, r)?;
            let inside = state.parent.is_some_and(|p| match kind {
                HistoryKind::Shallow => {
                    recorded.parent == Some(p) && !matches!(recorded.kind, StateKind::History(_))
                }
                HistoryKind::Deep => {
                    matches!(recorded.kind, StateKind::Atomic | StateKind::Final)
                        && index
                            .is_descendant(StateId::new(u32::try_from(r).unwrap_or(u32::MAX)), p)
                }
            });
            if !inside {
                return Err(refused(OUTSIDE, Some(&recorded.id)));
            }
        }
    }
    records_agree(ir, index, &active, &history)?;
    Ok(Checked { active, history })
}

/// What the records of the history children of one parent hold: the
/// configuration below the parent they were taken from, as far as they
/// show it.
struct Taken {
    /// The states of the configuration the records show: for a deep record
    /// its atomic states and their ancestors below the parent; for shallow
    /// records only, the children recorded.
    states: BTreeSet<usize>,
    /// Whether a deep record shows the whole configuration.
    whole: bool,
}

/// Whether the records in `history` are records some run leaves, as each
/// exit writes them: every history child of a parent recorded from one
/// legal configuration of the parent's subtree, or none of them; and, below
/// a parent that is not active, a parent whose history children record
/// nothing when the outer one records nothing, and the part of the outer
/// configuration below it when that configuration holds it. An empty record
/// counts as none. Shallow records show only the children of their parent
/// they name, so below such a parent the configuration is read no further
/// than whether it holds the child toward the inner parent. The refusal
/// names a history state whose record disagrees.
///
/// The work is linear in the records and the states their configurations
/// hold, with one walk up from each recorded parent to the first active
/// state, plus the children of each state the walks pass, read once
/// whatever number of walks pass it.
fn records_agree(
    ir: &ResolvedChart,
    index: &IrIndex<'_>,
    active: &BTreeSet<usize>,
    history: &BTreeMap<usize, BTreeSet<usize>>,
) -> Result<(), StepError> {
    let id = |i: usize| StateId::new(u32::try_from(i).unwrap_or(u32::MAX));
    let name = |i: usize| ir.states.get(i).map(|s| s.id.as_str());
    let mut histories = Histories {
        ir,
        index,
        read: BTreeMap::new(),
    };
    let recorded = |h: usize| history.get(&h).filter(|r| !r.is_empty());
    let mut parents: BTreeMap<usize, Taken> = BTreeMap::new();
    for &h in history.keys() {
        let Some(p) = ir.states.get(h).and_then(|s| s.parent).map(StateId::index) else {
            continue;
        };
        if parents.contains_key(&p) || recorded(h).is_none() {
            continue;
        }
        let taken = taken_by(ir, index, p, histories.of(p), history)
            .map_err(|h| refused(DISAGREE, name(h)))?;
        parents.insert(p, taken);
    }
    for &q in parents.keys() {
        let inner = histories.of(q).first().copied().unwrap_or(q);
        // Up from `q` to the first active state: an inactive parent of
        // history states that records nothing leaves nothing recorded
        // below it; one whose deep record shows its configuration leaves the
        // part of it below `q`, when that holds `q`; one with shallow records
        // only shows the child toward `q`, and the walk goes on above it
        // when that child is recorded.
        let mut child = q;
        for a in index.ancestors(id(q)).map(StateId::index) {
            note_check_step();
            if active.contains(&a) {
                break;
            }
            if histories.of(a).is_empty() {
                child = a;
                continue;
            }
            let Some(taken) = parents.get(&a) else {
                return Err(refused(DISAGREE, name(inner)));
            };
            if taken.whole {
                if taken.states.contains(&q) && !agrees_below(ir, index, q, taken, history) {
                    return Err(refused(DISAGREE, name(inner)));
                }
                break;
            }
            if !taken.states.contains(&child) {
                break;
            }
            child = a;
        }
    }
    for (&a, taken) in &parents {
        if active.contains(&a) || !taken.whole {
            continue;
        }
        for &x in &taken.states {
            if x == a {
                continue;
            }
            if let Some(&first) = histories.of(x).first()
                && recorded(first).is_none()
            {
                return Err(refused(DISAGREE, name(first)));
            }
        }
    }
    Ok(())
}

/// The history children of the states the check of records reads, each
/// state's children read once.
struct Histories<'c, 'i> {
    ir: &'c ResolvedChart,
    index: &'c IrIndex<'i>,
    read: BTreeMap<usize, Vec<usize>>,
}

impl Histories<'_, '_> {
    /// The history children of the state at `p`, in document order.
    fn of(&mut self, p: usize) -> &[usize] {
        let (ir, index) = (self.ir, self.index);
        self.read.entry(p).or_insert_with(|| {
            let at = StateId::new(u32::try_from(p).unwrap_or(u32::MAX));
            index
                .children(at)
                .iter()
                .map(|c| c.index())
                .filter(|&c| {
                    note_check_step();
                    ir.states
                        .get(c)
                        .is_some_and(|s| matches!(s.kind, StateKind::History(_)))
                })
                .collect()
        })
    }
}

/// The configuration below the state at `p` that the records of its
/// history children `children` show, or the first of them whose record
/// disagrees: recorded while another is not, recorded unlike another of its
/// kind, a shallow record that is not one child of a compound parent or
/// every region of a parallel one, a deep record whose states and their
/// ancestors are no legal configuration below `p`, or a shallow record that
/// is not the children of `p` a deep one holds.
fn taken_by(
    ir: &ResolvedChart,
    index: &IrIndex<'_>,
    p: usize,
    children: &[usize],
    history: &BTreeMap<usize, BTreeSet<usize>>,
) -> Result<Taken, usize> {
    let id = |i: usize| StateId::new(u32::try_from(i).unwrap_or(u32::MAX));
    let kind = |i: usize| ir.states.get(i).map(|s| s.kind);
    let mut shallow: Option<(usize, &BTreeSet<usize>)> = None;
    let mut deep: Option<(usize, &BTreeSet<usize>)> = None;
    for &h in children {
        note_check_step();
        let Some(record) = history.get(&h).filter(|r| !r.is_empty()) else {
            return Err(h);
        };
        let slot = match kind(h) {
            Some(StateKind::History(HistoryKind::Deep)) => &mut deep,
            _ => &mut shallow,
        };
        match slot {
            Some((_, seen)) if *seen != record => return Err(h),
            Some(_) => {}
            None => *slot = Some((h, record)),
        }
    }
    let regions = |s: usize| {
        index
            .children(id(s))
            .iter()
            .map(|c| c.index())
            .filter(|&c| kind(c).is_some_and(|k| !matches!(k, StateKind::History(_))))
            .collect::<Vec<usize>>()
    };
    if let Some((h, record)) = shallow {
        let one = match kind(p) {
            Some(StateKind::Parallel) => *record == regions(p).into_iter().collect(),
            _ => record.len() == 1,
        };
        if !one {
            return Err(h);
        }
    }
    let Some((h, record)) = deep else {
        let states = shallow.map(|(_, r)| r.clone()).unwrap_or_default();
        return Ok(Taken {
            states,
            whole: false,
        });
    };
    let mut states: BTreeSet<usize> = BTreeSet::new();
    states.insert(p);
    for &r in record {
        if !states.insert(r) {
            continue;
        }
        for a in index.ancestors(id(r)).map(StateId::index) {
            note_check_step();
            if !states.insert(a) {
                break;
            }
        }
    }
    let mut count: BTreeMap<usize, usize> = BTreeMap::new();
    for &x in &states {
        if x == p {
            continue;
        }
        if let Some(up) = ir.states.get(x).and_then(|s| s.parent) {
            *count.entry(up.index()).or_default() += 1;
        }
    }
    for &x in &states {
        note_check_step();
        let held = count.get(&x).copied().unwrap_or(0);
        let legal = match kind(x) {
            Some(StateKind::Compound) => held == 1,
            Some(StateKind::Parallel) => held == regions(x).len(),
            _ => true,
        };
        if !legal {
            return Err(h);
        }
    }
    if let Some((shallow, record)) = shallow {
        let below: BTreeSet<usize> = states
            .iter()
            .copied()
            .filter(|&x| ir.states.get(x).and_then(|s| s.parent).map(StateId::index) == Some(p))
            .collect();
        if below != *record {
            return Err(shallow);
        }
    }
    Ok(Taken {
        states,
        whole: true,
    })
}

/// Whether the records of the history children of the state at `q`, held
/// in `history`, are the part below `q` of the configuration `taken` shows,
/// which holds `q`: a shallow record its children there, a deep record its
/// atomic states there.
fn agrees_below(
    ir: &ResolvedChart,
    index: &IrIndex<'_>,
    q: usize,
    taken: &Taken,
    history: &BTreeMap<usize, BTreeSet<usize>>,
) -> bool {
    let id = |i: usize| StateId::new(u32::try_from(i).unwrap_or(u32::MAX));
    let end = taken
        .states
        .range(q + 1..)
        .take_while(|&&x| index.is_descendant(id(x), id(q)))
        .copied();
    let below: Vec<usize> = end.collect();
    index.children(id(q)).iter().all(|c| {
        note_check_step();
        let Some(state) = ir.states.get(c.index()) else {
            return true;
        };
        let StateKind::History(kind) = state.kind else {
            return true;
        };
        let expected: BTreeSet<usize> = below
            .iter()
            .copied()
            .filter(|&x| match kind {
                HistoryKind::Shallow => {
                    ir.states.get(x).and_then(|s| s.parent).map(StateId::index) == Some(q)
                }
                HistoryKind::Deep => ir
                    .states
                    .get(x)
                    .is_some_and(|s| matches!(s.kind, StateKind::Atomic | StateKind::Final)),
            })
            .collect();
        history.get(&c.index()) == Some(&expected)
    })
}

impl<C: Borrow<ResolvedChart>> Machine<C> {
    /// Check that `cfg` is a legal configuration of this machine's chart,
    /// refusing it as [`StepError::Configuration`] with the reason and the
    /// state it names.
    ///
    /// Every call that takes a [`Configuration`] or a
    /// [`Snapshot`](super::Snapshot) runs it before it reads the
    /// configuration. A call that takes a
    /// [`HeldConfiguration`](super::HeldConfiguration) reads one this
    /// machine holds: one [`hold`](Self::hold) or
    /// [`hold_snapshot`](Self::hold_snapshot) checked, or one
    /// [`initial_held`](Self::initial_held) or
    /// [`step_held`](Self::step_held) returned on a chart the full tier of
    /// the check admits, and does not run this check again. It refuses:
    ///
    /// * an empty `active` list;
    /// * an id the chart does not have, in `active` or in `history`;
    /// * an active history state;
    /// * a state whose parent is not active;
    /// * a second active top-level state;
    /// * a compound state without exactly one active child;
    /// * a parallel state with a region that is not active;
    /// * a record keyed by a state that is not a history state;
    /// * a recorded state outside what its history state records: a child of
    ///   its parent for a shallow one, an atomic or final descendant of its
    ///   parent for a deep one;
    /// * records no run leaves: history children of one parent recorded
    ///   from different configurations, or some recorded and some not; a
    ///   shallow record that is not one child of a compound parent or every
    ///   region of a parallel one, or a deep record of no legal configuration
    ///   below its parent; and, below a parent that is not active, a parent
    ///   whose history children hold records when the outer one's hold none,
    ///   or hold other than the part below it of the configuration the outer
    ///   deep record holds.
    ///
    /// The ids may come in any order and may repeat. The work is linear in
    /// the active list and the records, and in the regions of each active
    /// parallel state; the records add one walk up from each recorded
    /// parent to the first active state, and the children of each state
    /// those walks pass, read once.
    ///
    /// A step does not run this check. Instead each microstep, the first
    /// entry included, checks the states whose children it changes, and
    /// refuses as [`StepError::IllegalEntry`] an entry that would leave a
    /// compound state or the chart without exactly one active child, a
    /// parallel state missing a region, or an entered state without its
    /// parent, and an entry by targets one of which lies below another once
    /// each history state is replaced. Some history lists `resolve` admits
    /// reach such an entry under some records.
    ///
    /// On a chart the full tier of [`ResolvedChart::check`] admits, every
    /// configuration a call returns passes this check. On a chart only the
    /// structural tier admits, whose derived fields disagree with its
    /// primary ones, a step may return a configuration the next call
    /// refuses.
    pub fn check(&self, cfg: &Configuration) -> Result<(), StepError> {
        checked(self.ir(), &self.index(), cfg).map(|_| ())
    }
}

impl Configuration {
    /// The configuration whose leaves are `leaves`, in any order: each leaf
    /// with all its ancestors, in document order, with `history` as its
    /// records, then checked by [`Machine::check`]. A caller that stores one
    /// leaf per region rebuilds the configuration from them; a set that
    /// leaves a region or a child out is refused.
    pub fn from_leaves<C: Borrow<ResolvedChart>, S: AsRef<str>>(
        machine: &Machine<C>,
        leaves: &[S],
        history: BTreeMap<CompactString, Vec<CompactString>>,
    ) -> Result<Self, StepError> {
        let ir = machine.ir();
        let index = machine.index();
        let mut active = BTreeSet::new();
        for leaf in leaves {
            let leaf = leaf.as_ref();
            let s = index
                .state_id(leaf)
                .ok_or_else(|| refused(UNKNOWN, Some(leaf)))?;
            if active.insert(s.index()) {
                for a in index.ancestors(s) {
                    if !active.insert(a.index()) {
                        break;
                    }
                }
            }
        }
        let cfg = Self {
            active: active
                .into_iter()
                .map(|i| at(ir, i).map(|s| s.id.clone()))
                .collect::<Result<_, _>>()?,
            history,
        };
        machine.check(&cfg)?;
        Ok(cfg)
    }
}

/// Count the visits of the check in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_check_step() {}

#[cfg(test)]
thread_local! {
    /// The ids read and states visited by the checks on this thread.
    static CHECK_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_check_step() {
    CHECK_STEPS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use super::CHECK_STEPS;
    use crate::interpret::{Env, Machine, guards_by_text};
    use crate::model::{State, Statechart, Transition};
    use crate::resolve::resolve;

    /// The visits of the check of the first configuration of a parallel
    /// state of `n` regions of two states each.
    fn visits(n: usize) -> u64 {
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
        let ir =
            resolve(&Statechart::new("p", vec![State::parallel("p", regions)])).expect("resolves");
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let cfg = machine
            .initial(&Env::new(&guards))
            .expect("initial")
            .configuration;
        assert_eq!(cfg.active.len(), 2 * n + 1);
        CHECK_STEPS.with(|v| v.set(0));
        machine.check(&cfg).expect("the first configuration passes");
        CHECK_STEPS.with(std::cell::Cell::get)
    }

    #[test]
    fn a_held_configuration_is_stepped_without_a_check() {
        // The configuration is checked once, when it is held; a step from
        // it reads its positions and reads no id.
        let regions = (0..100)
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
        let ir =
            resolve(&Statechart::new("p", vec![State::parallel("p", regions)])).expect("resolves");
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let cfg = machine.initial(&env).expect("initial").configuration;
        CHECK_STEPS.with(|v| v.set(0));
        let held = machine.hold(&cfg).expect("the first configuration passes");
        assert!(CHECK_STEPS.with(std::cell::Cell::get) >= 201);
        CHECK_STEPS.with(|v| v.set(0));
        let next = machine
            .step_held(held, &crate::interpret::Event::new("go"), &env)
            .expect("step");
        assert!(next.fired());
        assert_eq!(CHECK_STEPS.with(std::cell::Cell::get), 0);
        let written = machine.configuration_of(&next.held).expect("its own");
        assert!(written.is_active("r99b"));
    }

    #[test]
    fn the_check_is_linear_in_the_configuration() {
        let small = visits(1_000);
        let large = visits(2_000);
        eprintln!("{small} visits at 1,000 regions, {large} at 2,000");
        assert!(small >= 3_000, "{small} visits at 1,000 regions");
        assert!(
            large <= 2 * small + 4,
            "{large} visits at 2,000 regions against {small} at 1,000"
        );
    }

    /// The visits of the check of a configuration that holds only `z`,
    /// beside the inactive `a`, which holds no history state and `n`
    /// compound children, each with a shallow history state recording its
    /// first child.
    fn record_visits(n: usize) -> u64 {
        let parents = (0..n)
            .map(|i| {
                State::compound(
                    format!("q{i}"),
                    format!("q{i}a"),
                    vec![
                        State::history(format!("h{i}"), crate::model::HistoryKind::Shallow),
                        State::atomic(format!("q{i}a")),
                        State::atomic(format!("q{i}b")),
                    ],
                )
            })
            .collect();
        let mut z = State::atomic("z");
        z.transitions.push(Transition::new("go", "a"));
        let chart = Statechart::new("z", vec![z, State::compound("a", "q0", parents)]);
        let ir = resolve(&chart).expect("resolves");
        let machine = Machine::try_new(&ir).expect("admitted");
        let cfg = crate::interpret::Configuration {
            active: vec!["z".into()],
            history: (0..n)
                .map(|i| (format!("h{i}").into(), vec![format!("q{i}a").into()]))
                .collect(),
        };
        CHECK_STEPS.with(|v| v.set(0));
        machine.check(&cfg).expect("the records pass");
        CHECK_STEPS.with(std::cell::Cell::get)
    }

    #[test]
    fn the_check_of_records_is_linear_in_the_records() {
        let small = record_visits(500);
        let large = record_visits(1_000);
        eprintln!("{small} visits at 500 records, {large} at 1,000");
        assert!(small >= 1_500, "{small} visits at 500 records");
        assert!(
            large <= 2 * small + 4,
            "{large} visits at 1,000 records against {small} at 500"
        );
    }
}
