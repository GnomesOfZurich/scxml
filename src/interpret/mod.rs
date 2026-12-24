//! A reference interpreter over the resolved IR (feature `interpret`, off by
//! default).
//!
//! [`step`] is a pure function. It takes the IR, a [`Configuration`] and an
//! [`Event`], and returns a [`StepResult`]: the new configuration, the
//! ordered [`ActionRef`]s to run, and what the step did. It changes nothing
//! else. It is the reference semantics for the subset of W3C SCXML this
//! crate supports, an oracle for testing compiled or generated code, and a
//! runtime for configurable workflows. It is not a production hot path.
//!
//! The crate never evaluates anything. Guards go through a [`GuardEvaluator`]
//! the caller implements. Actions come back as references into the IR's
//! action table, for the caller to run. The interpreter itself acts only on
//! a top-level `<raise>` and a top-level `<send>` to `#_internal` whose event
//! is a value: it queues their events, because the macrostep needs them. The
//! rest is the caller's, listed at the end of [Semantics](#semantics).
//!
//! ```rust
//! # #[cfg(feature = "xml")]
//! # {
//! use scxml::interpret::{Env, Event, Machine, guards_by_text, initial, step};
//! use scxml::{parse_xml, resolve};
//!
//! let ir = resolve(&parse_xml(r#"
//!     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
//!         <state id="a"><transition event="go" target="b"/></state>
//!         <final id="b"/>
//!     </scxml>
//! "#).unwrap()).unwrap();
//! let guards = guards_by_text(|_| true, |_| true);
//! let env = Env::new(&guards);
//! let cfg = initial(&ir, &env).unwrap().configuration;
//! assert_eq!(cfg.active, ["a"]);
//! let next = step(&ir, &cfg, &Event::new("go"), &env).unwrap();
//! assert_eq!(next.configuration.active, ["b"]);
//! assert!(next.configuration.is_halted(&Machine::try_new(&ir).unwrap()));
//! # }
//! ```
//!
//! # Semantics
//!
//! One call to [`step`] is one W3C *macrostep* for one external event:
//!
//! 1. Selection. Each active atomic or final state, in document order,
//!    enables the first row of its priority-ordered row list that matches
//!    the event and whose guard holds. No other state selects: an active
//!    history pseudo-state, or a compound state with no active child,
//!    selects nothing. A transition inherited by several active states
//!    counts once. An eventless row with a `delay` is not selected as an
//!    eventless transition; it waits for its timer (see Delays).
//! 2. Conflicts are removed by the W3C rule, stated on [`Machine::step`].
//! 3. The microstep. Every active proper descendant of each transition's
//!    domain exits, in reverse document order, history recorded first. The
//!    transitions' actions run in the document order of the transitions,
//!    the order of their rows, as section 3.13 requires. This differs from
//!    selection order only when a state's transition is taken with one of a
//!    state below it, in another region of a parallel state. Then the
//!    transition written first runs first, where Appendix D's pseudocode
//!    runs the one selected first. The entry sets are entered in document
//!    order, each only below its transition's domain. A transition into a
//!    history state from inside that state's parent takes its domain as
//!    Appendix D's `getTransitionDomain` does, from its effective targets as
//!    they stand before the exits: the states the history state restores,
//!    or the targets of its default.
//!
//!    Every history state of an entry set is replaced before the set is
//!    built (section 3.13's effective targets): by the states it recorded;
//!    else by the targets of its default (its own transition's); else, when
//!    it writes no default, by its parent's default entry; a history state
//!    a default names is replaced in turn. Each state that replaces one
//!    enters with its default descendants, a compound state's initial list
//!    replaced the same way, as a whole. Each parallel state above them, up
//!    to the domain, enters every region that nothing entered covers, and a
//!    parallel state the stored set holds back enters its regions that
//!    nothing covers. No history state is ever active. Appendix D's
//!    pseudocode completes the parent's parallel states after each history
//!    state instead, which can give a region two active children and
//!    depends on the order the list is written in (the crate's
//!    `docs/appendix-d.md`, item 5).
//!
//!    `resolve` admits some lists that a history record can make illegal.
//!    A microstep whose entry would leave a configuration that is not legal,
//!    or that takes a transition with one target below another once each
//!    history state is replaced, is refused as [`StepError::IllegalEntry`]
//!    before it enters anything.
//!
//!    For each state entered, in document order: its `onentry`; then, for a
//!    compound state entered by default, the content of its `<initial>`;
//!    then the actions of each default its history children took, in the
//!    document order of the history states. "Entered by
//!    default" is Appendix D's `statesForDefaultEntry`: a target, a region
//!    completed, or a state an initial list names, never an ancestor of a
//!    target. A default whose history state's parent the microstep does not
//!    enter runs no action. [`Machine::initial`] enters the chart's
//!    [`initial_entry`](ResolvedChart::initial_entry) the same way, with the
//!    chart's `initial` list as its targets.
//!
//!    Entering only below the domain is a reading of the text. Read
//!    literally, the history arm of `addDescendantStatesToEnter` walks the
//!    restored states up to the history state's parent, and `enterStates`
//!    enters every state collected. That would run the `onentry` of a state
//!    between the domain and that parent without its `onexit`, or give a
//!    region a second active child. `computeEntrySet`'s prose says ancestors
//!    outside the domain "will not have been exited"; the interpreter enters
//!    none.
//!
//!    Taking the domain once, before the exits, is a reading too. Appendix
//!    D's `computeEntrySet` calls `getTransitionDomain` again after
//!    `exitStates` has recorded the exited states. For a row from inside the
//!    one region of a parallel state into its deep history state, with
//!    nothing recorded yet, the first domain lies above the parallel state
//!    and the second inside the region, so the parallel state would be
//!    exited and not entered again. The interpreter exits and enters below
//!    the first.
//! 4. Eventless transitions, then internal events (a queued `<raise>` or
//!    send, and `done.state.<id>` when a final state is entered), run until
//!    neither remains. [`Limits::max_microsteps`] bounds this fixpoint. When
//!    the bound is hit, the step refuses with [`StepError::Livelock`], naming
//!    the bound, the configuration and the last transitions taken. Internal
//!    events are consumed inside the call and never appear in the result.
//!
//! ## Halting
//!
//! A microstep that enters a top-level final state halts the machine:
//!
//! - the exit actions of every active state are appended last, innermost
//!   first (in a legal configuration, the final state's own `onexit`);
//! - those states join that microstep's exited list;
//! - the final state stays in the returned configuration, and
//!   [`StepResult::halted`] names it.
//!
//! A halted configuration takes no event. [`Machine::step`] answers it with
//! [`Outcome::Halted`], no actions and the configuration unchanged;
//! [`Machine::diagnose`] finds nothing that fires.
//!
//! ## Configurations and snapshots
//!
//! Every call that reads a configuration first checks it against the chart
//! ([`Machine::check`]). A [`Snapshot`] stores a configuration with the
//! chart's fingerprint. [`Machine::restore`] reads it back into that chart
//! only.
//!
//! ## Guards that read action writes
//!
//! [`Machine::step`] runs the whole macrostep before it hands back the
//! actions. It is exact only when no guard reads what an action of the same
//! macrostep writes. If guards read the caller's own data, run each
//! microstep's actions between [`Machine::begin`] and [`Machine::resume`];
//! the next microstep's guards then see their effect. `step` is that loop
//! with no action run in between and no event raised by the caller.
//!
//! ## Quorum
//!
//! A transition's `gnomes:quorum` asks for approvals the crate never counts.
//! Once the transition's guard holds, the caller's
//! [`GuardEvaluator::quorum_met`] says whether the quorum is met. A false
//! answer blocks the transition like a false guard.
//!
//! ## Audit evidence
//!
//! To keep the guards and quorums a step relied on, record verdicts in the
//! host's [`GuardEvaluator`], which gets the transition in its
//! [`GuardContext`]. Keep the verdicts for the transitions in the result's
//! [`Microstep::transitions`]: each taken transition with a guard or quorum
//! was asked, and its guard held or its quorum was met. Drop the false
//! verdicts. A guard that reads the configuration, as `In()` does, can be
//! false in one microstep and hold in a later one that takes its
//! transition. `examples/audit_evidence.rs` shows this.
//!
//! ## Delays
//!
//! A transition's `delay` counts from entry into the state that defines it.
//! The interpreter never schedules it. [`StepResult::timers`] returns a
//! [`TimerRequest`] carrying the parsed [`IsoDuration`]. The caller turns it
//! into time with either:
//!
//! - [`IsoDuration::fixed`], for weeks and smaller units; it refuses years
//!   and months by name, as [`Unresolvable`];
//! - its own calendar, against the time of entry.
//!
//! An in-process scheduler measures the delay on a monotonic clock; a
//! durable one stores the absolute deadline at entry. When the timer runs
//! out, the caller fires the transition by id through [`Machine::fire`]. An
//! eventless delayed transition is taken no other way; one with an event is
//! also taken by that event.
//!
//! ## What the caller does
//!
//! - the data model, the chart's scripts and its invocations;
//! - every `<send>` except a top-level one to `#_internal` whose event is a
//!   value, with no delay and no type other than the SCXML Event I/O
//!   Processor's; every `<cancel>`;
//! - error events other than a guard's. A guard evaluator's error refuses
//!   the step ([`StepError::Guard`]) by default; under
//!   [`Limits::with_guard_errors_as_false`] the interpreter takes it as
//!   false and queues `error.execution` itself, as the standard does;
//! - the data of an event. An internal event the caller did not report itself,
//!   such as `done.state.<id>` for a final state with a `<donedata>` or a send
//!   to `#_internal` with params, comes back as its name in
//!   [`Microstep::event`]: the caller keeps the data by name, in the order
//!   the events were queued;
//! - `In()` inside executable content. Content runs while states are exited
//!   and entered (section 3.13: a state leaves the configuration after its
//!   `onexit`, and joins it before its `onentry`), and the configuration a
//!   microstep returns is the one after it. The caller takes the states exited
//!   and entered so far from [`Microstep::exited`] and
//!   [`Microstep::entered`];
//! - delay scheduling ([`StepResult::timers`], [`Machine::fire`]);
//! - content below `<if>` and `<foreach>` that raises an event or sends to
//!   `#_internal`. [`Machine::step`], [`Machine::fire`] and
//!   [`Machine::initial`] refuse to return it ([`StepError::NeedsContent`],
//!   [`Machine::needs_content`]). The caller runs it between
//!   [`Machine::begin_initial`] or [`Machine::begin`] and
//!   [`Machine::resume`], and reports what it raised as [`Raised`];
//! - what a failed action ends: the rest of its block is not run (section
//!   4.9), so the caller passes each action it leaves out to [`Micro::skip`],
//!   which drops the event the interpreter queued for it;
//! - errors between two actions, in a data item or in a `<donedata>`: the
//!   caller reports them with [`Micro::raise_before`];
//! - guards that read what the macrostep writes, through `begin` and
//!   `resume` (above);
//! - approvals, answered by [`GuardEvaluator::quorum_met`].
//!
//! [`reachable`] lists the states a run can enter, using the same microstep,
//! and [`configuration_graph`] keeps the configurations and moves of that
//! search as a graph.
//!
//! [`Unresolvable`]: crate::resolve::Unresolvable

mod check;
mod content;
mod domain;
mod machine;
mod reach;
mod snapshot;
mod values;

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fmt;

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

#[cfg(test)]
pub(crate) use machine::MACHINES_BUILT;
pub use machine::{HeldConfiguration, HeldStep, LeanStepResult, Machine};
pub use reach::{
    ConfigurationEdge, ConfigurationGraph, ConfigurationNode, ReachLimits, Reachability,
    configuration_graph, reachable,
};
pub use snapshot::Snapshot;
pub use values::{Blocked, TimerRequest};

use crate::error::{Cause, bounded};
use crate::model::StateKind;
use crate::resolve::{
    ActionId, EventDescriptor, Fingerprint, GuardId, IrError, IrIndex, IsoDuration, ResolvedChart,
    StateId, TransitionId,
};

/// A guard may read data the host holds for one step only, such as the
/// payload of the event: the host builds an evaluator that borrows it, for
/// that step.
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use std::collections::BTreeMap;
///
/// use scxml::interpret::{Env, Event, Machine, guards_by_text};
/// use scxml::{parse_xml, resolve};
///
/// let ir = resolve(&parse_xml(r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="open">
///         <state id="open">
///             <transition event="pay" cond="within_limit" target="paid"/>
///         </state>
///         <final id="paid"/>
///     </scxml>
/// "#).unwrap()).unwrap();
/// let machine = Machine::try_new(&ir).unwrap();
/// let none = guards_by_text(|_| false, |_| true);
/// let open = machine.initial(&Env::new(&none)).unwrap().configuration;
///
/// for (amount, fires) in [(1_500, false), (900, true)] {
///     let payload: BTreeMap<&str, i64> = BTreeMap::from([("amount", amount)]);
///     // This step's evaluator borrows this step's payload.
///     let guards = guards_by_text(
///         |guard| guard == "within_limit" && payload["amount"] <= 1_000,
///         |_| true,
///     );
///     let next = machine.step(&open, &Event::new("pay"), &Env::new(&guards)).unwrap();
///     assert_eq!(next.fired(), fires);
/// }
/// # }
/// ```
mod a_guard_reads_a_value_of_one_step {}

/// An event: a name, matched against transition event descriptors.
///
/// A descriptor matches an event when it equals the name, is a dot-delimited
/// prefix of it (`done` matches `done.state.a`), or is `*`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Event {
    /// The event name.
    pub name: CompactString,
}

impl Event {
    /// An event with the given name.
    pub fn new(name: impl Into<CompactString>) -> Self {
        Self { name: name.into() }
    }
}

/// The interpreter's state: which states are active and what each history state
/// last recorded.
///
/// `active` lists state ids in document order; it holds every active state,
/// compound and parallel ancestors included. `history` maps a history state id
/// to the states it recorded.
///
/// Every call that reads a configuration checks it first
/// ([`Machine::check`]); [`Configuration::from_leaves`] builds one from its
/// leaves. serde reads it with unknown fields refused, in the form
/// `schema/configuration.schema.json` describes; with the `rkyv` feature it
/// archives too. To store one with the chart it belongs to, take a
/// [`Snapshot`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Configuration {
    /// Active state ids in document order.
    pub active: Vec<CompactString>,
    /// Recorded history, keyed by history state id; values in document order.
    pub history: BTreeMap<CompactString, Vec<CompactString>>,
}

impl Configuration {
    /// Whether the state with this id is active, by a comparison with each
    /// active id up to the one equal to it.
    pub fn is_active(&self, id: &str) -> bool {
        self.active.iter().any(|a| {
            note_active_read();
            a == id
        })
    }

    /// The active states that have no active child, in document order, read
    /// through the machine's index of the chart. An id the chart does not
    /// have is not listed.
    ///
    /// A state has an active child exactly when an active state records it
    /// as its parent, since the check every machine runs holds each state's
    /// children to the states whose parent it is. So the answer reads each
    /// listed id twice, once for the sorted parents of the active states and
    /// once to test it against them, and no state's children: the work is
    /// linear in the active list times its logarithm, whatever the number of
    /// children of an active state. The ids may come in any order, repeat or
    /// name a state whose parent is not listed.
    pub fn leaves<'m, C: Borrow<ResolvedChart>>(
        &'m self,
        machine: &'m Machine<C>,
    ) -> impl Iterator<Item = &'m str> + 'm {
        let index = machine.index();
        let mut parents: Vec<StateId> = Vec::with_capacity(self.active.len());
        parents.extend(self.active.iter().filter_map(|id| {
            note_leaf_read();
            index.state_id(id).and_then(|s| index.parent(s))
        }));
        parents.sort_unstable();
        self.active
            .iter()
            .map(CompactString::as_str)
            .filter(move |id| {
                note_leaf_read();
                index
                    .state_id(id)
                    .is_some_and(|s| parents.binary_search(&s).is_err())
            })
    }

    /// Whether a top-level final state is active, which halts the machine,
    /// read through the machine's index of the chart.
    pub fn is_halted<C: Borrow<ResolvedChart>>(&self, machine: &Machine<C>) -> bool {
        let chart = machine.ir();
        let index = machine.index();
        self.active.iter().any(|id| {
            index
                .state_id(id)
                .and_then(|s| chart.state(s))
                .is_some_and(|s| s.parent.is_none() && s.kind == StateKind::Final)
        })
    }
}

/// Where in a step an action runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum Phase {
    /// An `onexit` action of a state that exits.
    Exit,
    /// An action of a transition.
    Transition,
    /// An `onentry` action of a state that is entered.
    Entry,
}

/// An action to run, by reference into the IR.
///
/// The actions of a step are ordered: exit actions (innermost state first),
/// each transition's actions in the document order of the transitions (the
/// order of their rows, section 3.13), then, for each state entered,
/// outermost first, its entry actions, then the content of its `<initial>`
/// when it is a compound state entered by default (owned by the state, in
/// [`Phase::Transition`]), then the actions of each default its history
/// children took, in the document order of the history states (each owned by
/// its history state, in [`Phase::Transition`]), repeated for every microstep
/// of the macrostep.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct ActionRef {
    /// Index into [`ResolvedChart::actions`].
    pub id: ActionId,
    /// Whether this is an exit, transition or entry action.
    pub phase: Phase,
    /// The state that owns it: the exiting or entered state, or the transition's
    /// source.
    pub state: CompactString,
}

impl ActionRef {
    /// A reference to the action `id`, run in `phase` for `state`.
    pub fn new(id: ActionId, phase: Phase, state: impl Into<CompactString>) -> Self {
        Self {
            id,
            phase,
            state: state.into(),
        }
    }
}

/// What the external event did, or what [`Machine::initial`] did.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum Outcome {
    /// The event enabled at least one transition, which the step took; for
    /// `initial`, the chart was entered.
    Taken,
    /// The event enabled no transition. The step may still have taken
    /// eventless transitions of a configuration that was not stable.
    NoTransition,
    /// The configuration was halted: it holds an active top-level final
    /// state, and takes no event.
    Halted,
}

/// One microstep of a step: the event it took, the transitions, and the
/// states it exited and entered.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Microstep {
    /// The event, `None` for eventless transitions and for the chart's first
    /// entry.
    pub event: Option<Event>,
    /// The transitions taken, in selection order; their actions run in
    /// document order (see the module's Semantics). Empty for the chart's
    /// first entry.
    pub transitions: Vec<TransitionId>,
    /// The states exited, in exit order (innermost first, reverse document
    /// order).
    pub exited: Vec<StateId>,
    /// The states entered, in document order.
    pub entered: Vec<StateId>,
}

/// The result of a step: the new configuration, the ordered actions, and
/// what the step did.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct StepResult {
    /// The configuration after the macrostep.
    pub configuration: Configuration,
    /// The actions to run, in order.
    pub actions: Vec<ActionRef>,
    /// What the external event did.
    pub outcome: Outcome,
    /// The active top-level final state, when the configuration is halted.
    pub halted: Option<StateId>,
    /// What blocked the transitions that matched the external event, in the
    /// order they were tried (see [`Diagnosis::blocked`]).
    pub blocked: Vec<Blocked>,
    /// The microsteps, in order. [`Machine::initial`] records the chart's
    /// first entry as the first, with no transition.
    pub microsteps: Vec<Microstep>,
}

impl StepResult {
    /// Whether the external event fired a transition ([`Outcome::Taken`]).
    pub fn fired(&self) -> bool {
        self.outcome == Outcome::Taken
    }

    /// The timers the step starts and cancels, in microstep order, read from
    /// `ir`, the chart the step ran on: for each microstep, a cancel for
    /// every exited state that defines a delayed transition, then a start for
    /// each delayed transition of every entered state. A state entered and
    /// exited within the step gets neither: its pending start is dropped. A
    /// position `ir` does not hold starts and cancels nothing.
    ///
    /// ```rust
    /// # #[cfg(feature = "xml")]
    /// # {
    /// use std::time::Duration;
    ///
    /// use scxml::interpret::{Env, Event, Machine, TimerRequest, guards_by_text};
    /// use scxml::{parse_xml, resolve};
    ///
    /// let ir = resolve(&parse_xml(r#"
    ///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="waiting">
    ///         <state id="waiting">
    ///             <transition event="expire" target="expired" delay="PT30M"/>
    ///             <transition event="answer" target="answered"/>
    ///         </state>
    ///         <final id="expired"/>
    ///         <final id="answered"/>
    ///     </scxml>
    /// "#).unwrap()).unwrap();
    /// let machine = Machine::try_new(&ir).unwrap();
    /// let guards = guards_by_text(|_| true, |_| true);
    /// let env = Env::new(&guards);
    /// let first = machine.initial(&env).unwrap();
    /// let timers = first.timers(&ir);
    /// let [TimerRequest::Start { delay, .. }] = timers.as_slice() else { panic!() };
    /// assert_eq!(delay.fixed(), Ok(Duration::from_secs(1_800)));
    ///
    /// // Leaving the state cancels its timer.
    /// let next = machine.step(&first.configuration, &Event::new("answer"), &env).unwrap();
    /// assert!(matches!(next.timers(&ir).as_slice(), [TimerRequest::Cancel { .. }]));
    /// # }
    /// ```
    pub fn timers(&self, ir: &ResolvedChart) -> Vec<TimerRequest> {
        let delayed = |state: StateId| -> Vec<(TransitionId, IsoDuration)> {
            ir.state(state).map_or_else(Vec::new, |s| {
                s.transitions
                    .iter()
                    .filter_map(|&t| ir.transition(t).and_then(|row| row.delay).map(|d| (t, d)))
                    .collect()
            })
        };
        let mut out: Vec<Option<TimerRequest>> = Vec::new();
        let mut pending: HashMap<StateId, Vec<usize>> = HashMap::new();
        for micro in &self.microsteps {
            for &state in &micro.exited {
                match pending.remove(&state) {
                    Some(starts) => {
                        for at in starts {
                            out[at] = None;
                        }
                    }
                    None => {
                        if !delayed(state).is_empty() {
                            out.push(Some(TimerRequest::Cancel { state }));
                        }
                    }
                }
            }
            for &state in &micro.entered {
                for (transition, delay) in delayed(state) {
                    pending.entry(state).or_default().push(out.len());
                    out.push(Some(TimerRequest::Start {
                        state,
                        transition,
                        delay,
                    }));
                }
            }
        }
        out.into_iter().flatten().collect()
    }
}

/// A step in progress, between two microsteps: what [`Machine::begin`] and
/// [`Machine::resume`] return.
///
/// It holds the configuration after the microstep, that microstep's ordered
/// actions and its record, and, for the next microstep, the internal queue,
/// the count against the bound and the transitions taken so far.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Micro {
    configuration: Configuration,
    microstep: Option<Microstep>,
    actions: Vec<ActionRef>,
    outcome: Outcome,
    blocked: Vec<Blocked>,
    queue: VecDeque<Event>,
    produced: Vec<Produced>,
    count: usize,
    trace: Vec<TransitionId>,
}

impl Micro {
    /// The configuration after the microstep.
    pub fn configuration(&self) -> &Configuration {
        &self.configuration
    }

    /// The microstep's actions, in order, for the caller to run before it
    /// resumes.
    pub fn actions(&self) -> &[ActionRef] {
        &self.actions
    }

    /// What the microstep did; `None` when [`Machine::begin`] took none,
    /// because the configuration was halted or the event enabled nothing.
    pub fn microstep(&self) -> Option<&Microstep> {
        self.microstep.as_ref()
    }

    /// What the external event did: the outcome of [`Machine::begin`],
    /// carried through each [`Machine::resume`] of the step.
    pub fn outcome(&self) -> Outcome {
        self.outcome
    }

    /// What blocked the transitions that matched the external event, in the
    /// order they were tried; empty after a resume.
    pub fn blocked(&self) -> &[Blocked] {
        &self.blocked
    }

    /// Record that the caller did not run the action at `index` of
    /// [`actions`](Self::actions), or that it failed: the event the
    /// interpreter queued for it is not queued when the step resumes. An
    /// action that queues no event, and an index past the list, change
    /// nothing.
    ///
    /// When an element of a block of executable content fails, the standard
    /// has the rest of the block not run (section 4.9). The caller runs the
    /// content, so it alone sees the failure: it skips the actions after the
    /// failing one, up to the end of the block, and reports the error event
    /// as [`Raised`]. A block is the content of one transition, of one
    /// `<initial>` or history default, or of a state's `<onentry>` or
    /// `<onexit>`; several `<onentry>` or `<onexit>` elements of one state
    /// are read into one list, so they are one block here.
    ///
    /// ```rust
    /// # #[cfg(feature = "xml")]
    /// # {
    /// use scxml::interpret::{Env, Event, Machine, Raised, guards_by_text};
    /// use scxml::{parse_xml, resolve};
    ///
    /// let ir = resolve(&parse_xml(r#"
    ///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
    ///         <state id="s">
    ///             <onentry><assign location="total" expr="1 / 0"/><raise event="counted"/></onentry>
    ///             <transition event="error.execution" target="failed"/>
    ///             <transition event="counted" target="counted"/>
    ///         </state>
    ///         <state id="failed"><transition event="counted" target="counted"/></state>
    ///         <state id="counted"/>
    ///     </scxml>
    /// "#).unwrap()).unwrap();
    /// let machine = Machine::try_new(&ir).unwrap();
    /// let guards = guards_by_text(|_| true, |_| true);
    /// let env = Env::new(&guards);
    /// let mut micro = machine.begin_initial(&env).unwrap();
    /// // The assignment, action 0, fails, so the raise after it does not run.
    /// micro.skip(1);
    /// let error = Raised { after: 0, event: Event::new("error.execution") };
    /// let next = machine.resume(micro, &[error], &env).unwrap().unwrap();
    /// assert_eq!(next.configuration().active, ["failed"]);
    /// assert!(machine.resume(next, &[], &env).unwrap().is_none());
    /// # }
    /// ```
    pub fn skip(&mut self, index: usize) {
        self.produced
            .retain(|p| p.by != By::Action || p.after.checked_sub(1) != Some(index));
    }

    /// Report an event no action raised: it is queued before the events of
    /// the action at `index` of [`actions`](Self::actions) and of those after
    /// it, and before a `done.state.<id>` queued at that place. Events
    /// reported at one place keep the order of the calls. An `index` past
    /// the list reports the event after the last action.
    ///
    /// It is for what the caller evaluates between two actions, which
    /// [`Raised`] cannot place: an error in a data item, bound before the
    /// first action, or in the `<donedata>` of a final state, evaluated after
    /// that state's `onentry` and before its `done.state.<id>` is queued
    /// (Appendix D, `enterStates`).
    ///
    /// ```rust
    /// # #[cfg(feature = "xml")]
    /// # {
    /// use scxml::interpret::{Env, Event, Machine, guards_by_text};
    /// use scxml::{parse_xml, resolve};
    ///
    /// let ir = resolve(&parse_xml(r#"
    ///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
    ///         <state id="s" initial="end">
    ///             <final id="end"><donedata><param name="total" expr="1 / 0"/></donedata></final>
    ///             <transition event="error.execution" target="failed"/>
    ///             <transition event="done.state.s" target="done"/>
    ///         </state>
    ///         <state id="failed"/>
    ///         <state id="done"/>
    ///     </scxml>
    /// "#).unwrap()).unwrap();
    /// let machine = Machine::try_new(&ir).unwrap();
    /// let guards = guards_by_text(|_| true, |_| true);
    /// let env = Env::new(&guards);
    /// let mut micro = machine.begin_initial(&env).unwrap();
    /// // The caller evaluates the `<donedata>` of `end`, which fails.
    /// micro.raise_before(0, Event::new("error.execution"));
    /// let next = machine.resume(micro, &[], &env).unwrap().unwrap();
    /// assert_eq!(next.configuration().active, ["failed"]);
    /// # }
    /// ```
    pub fn raise_before(&mut self, index: usize, event: Event) {
        let after = index.min(self.actions.len());
        let at = self
            .produced
            .partition_point(|p| p.after < after || (p.after == after && p.by != By::Engine));
        self.produced.insert(
            at,
            Produced {
                after,
                by: By::Caller,
                event,
            },
        );
    }
}

/// What raised an internal event of a microstep.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum By {
    /// The last action before it, whose event the interpreter queues.
    Action,
    /// The caller, through [`Micro::raise_before`].
    Caller,
    /// The interpreter: `done.state.<id>` and `error.execution`.
    Engine,
}

/// An internal event of a microstep, queued when the step resumes.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Produced {
    /// The number of the microstep's actions before it.
    after: usize,
    /// What raised it.
    by: By,
    /// The event.
    event: Event,
}

/// An event the caller's actions raised while it ran a microstep's actions:
/// `event` was raised by the action at index `after` of
/// [`Micro::actions`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Raised {
    /// The index of the action that raised it.
    pub after: usize,
    /// The event.
    pub event: Event,
}

/// What a guard evaluator is told about the evaluation.
///
/// Two transitions with the same guard text share one [`GuardId`]; the
/// context names the transition, so an evaluator can tell them apart.
/// [`is_active`](Self::is_active) answers whether a state is active as the
/// configuration does, by position when a [`Machine`] built the context.
/// [`configuration`](Self::configuration) shows the configuration as ids:
/// a context a `Machine` built writes it out at its first read, so a step
/// whose guards never read it writes no ids for them.
#[derive(Clone, Copy)]
pub struct GuardContext<'a> {
    /// The event being processed, `None` for an eventless transition.
    pub event: Option<&'a Event>,
    /// The transition whose guard or quorum is asked.
    pub transition: TransitionId,
    /// The state that defines the transition.
    pub source: StateId,
    /// The transition's quorum, if it has one.
    pub quorum: Option<u32>,
    /// The configuration the transition is selected in.
    shown: Shown<'a>,
    /// The positions of the active states of `configuration`, with the
    /// index of the machine that holds them, when a machine built the
    /// context.
    positions: Option<(&'a BTreeSet<usize>, &'a IrIndex<'a>)>,
}

impl fmt::Debug for GuardContext<'_> {
    /// The public fields, as a derive writes them.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GuardContext")
            .field("event", &self.event)
            .field("configuration", self.configuration())
            .field("transition", &self.transition)
            .field("source", &self.source)
            .field("quorum", &self.quorum)
            .finish()
    }
}

impl<'a> GuardContext<'a> {
    /// A context with these fields, for a caller that tests its evaluator.
    pub fn new(
        event: Option<&'a Event>,
        configuration: &'a Configuration,
        transition: TransitionId,
        source: StateId,
        quorum: Option<u32>,
    ) -> Self {
        Self::showing(
            event,
            Shown::Given(configuration),
            transition,
            source,
            quorum,
        )
    }

    /// A context that shows the configuration `shown`.
    pub(super) fn showing(
        event: Option<&'a Event>,
        shown: Shown<'a>,
        transition: TransitionId,
        source: StateId,
        quorum: Option<u32>,
    ) -> Self {
        Self {
            event,
            transition,
            source,
            quorum,
            shown,
            positions: None,
        }
    }

    /// The configuration the transition is selected in, as ids. A context
    /// a [`Machine`] built writes it out at the first read and keeps it for
    /// the later reads of every context of the same configuration, so the
    /// ids are written once per configuration that a guard reads, and not
    /// at all for guards that only ask [`is_active`](Self::is_active). One
    /// built by [`new`](Self::new) returns the configuration it was given.
    pub fn configuration(&self) -> &'a Configuration {
        match self.shown {
            Shown::Given(configuration) => configuration,
            Shown::Written(written) => written.read(),
        }
    }

    /// The context with the positions of the active states of its
    /// configuration, which `index` gives the ids of.
    pub(super) fn with_positions(
        mut self,
        active: &'a BTreeSet<usize>,
        index: &'a IrIndex<'a>,
    ) -> Self {
        self.positions = Some((active, index));
        self
    }

    /// Whether the state with this id is active: the answer of
    /// [`Configuration::is_active`] on [`configuration`](Self::configuration).
    /// A context a [`Machine`] built finds the state's position through the
    /// machine's index of the chart and reads it among the positions of the
    /// active states, one lookup each, where `Configuration::is_active`
    /// compares the id with each active id; one built by
    /// [`new`](Self::new) asks the configuration.
    pub fn is_active(&self, id: &str) -> bool {
        match self.positions {
            Some((active, index)) => {
                note_active_read();
                index
                    .state_id(id)
                    .is_some_and(|s| active.contains(&s.index()))
            }
            None => self.configuration().is_active(id),
        }
    }
}

/// The configuration a [`GuardContext`] shows.
#[derive(Clone, Copy)]
pub(super) enum Shown<'a> {
    /// One the caller gave.
    Given(&'a Configuration),
    /// One a machine's run writes out at its first read.
    Written(&'a Written<'a>),
}

/// The configuration of a machine's run, by position, written out as ids at
/// the first read and kept until the run drops it.
pub(super) struct Written<'a> {
    /// The configuration as ids, once written, or the refusal of a position
    /// outside the chart.
    ids: std::sync::OnceLock<Result<Configuration, StepError>>,
    /// The chart the positions are in.
    ir: &'a ResolvedChart,
    /// The positions of the active states.
    active: &'a BTreeSet<usize>,
    /// The history records, by the position of their history state.
    history: &'a BTreeMap<usize, BTreeSet<usize>>,
}

impl<'a> Written<'a> {
    /// The configuration of `active` and `history` in `ir`, with `kept`, the
    /// same configuration written out before, when there is one.
    pub(super) fn new(
        kept: Option<Configuration>,
        ir: &'a ResolvedChart,
        active: &'a BTreeSet<usize>,
        history: &'a BTreeMap<usize, BTreeSet<usize>>,
    ) -> Self {
        let ids = kept.map_or_else(std::sync::OnceLock::new, |configuration| {
            std::sync::OnceLock::from(Ok(configuration))
        });
        Self {
            ids,
            ir,
            active,
            history,
        }
    }

    /// The configuration as ids, written now when it has not been. A
    /// position outside the chart shows the empty configuration here, and
    /// its refusal is returned by [`into_kept`](Self::into_kept).
    fn read(&self) -> &Configuration {
        static NONE: Configuration = Configuration {
            active: Vec::new(),
            history: BTreeMap::new(),
        };
        match self
            .ids
            .get_or_init(|| machine::write_ids(self.ir, self.active, self.history))
        {
            Ok(configuration) => configuration,
            Err(_) => &NONE,
        }
    }

    /// The configuration as ids if it was written, to keep for the next
    /// read of the same configuration, or the refusal its writing met.
    pub(super) fn into_kept(self) -> Result<Option<Configuration>, StepError> {
        self.ids.into_inner().transpose()
    }
}

/// An error a guard evaluator reports; the interpreter passes it through
/// unchanged inside [`StepError::Guard`].
///
/// It holds a message and, when it was built from another error, that error
/// as its source: [`std::error::Error::source`] returns it, and a caller can
/// downcast it to its type. Its text shows the message escaped and cut at 64
/// characters; [`message`](Self::message) returns it whole.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("{}", bounded(.message))]
pub struct GuardError {
    message: String,
    source: Option<Cause>,
}

impl GuardError {
    /// An error with this message and no source.
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            source: None,
        }
    }

    /// An error that keeps `error` as its source, with `error`'s text as its
    /// message.
    pub fn from_error(error: impl std::error::Error + Send + Sync + 'static) -> Self {
        Self {
            message: error.to_string(),
            source: Some(Cause::new(error)),
        }
    }

    /// What went wrong, in the evaluator's words.
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// Decides guards and quorums. The crate never evaluates a guard itself, and
/// never counts approvals.
///
/// Both methods are required: an evaluator that leaves quorums out does not
/// compile, rather than letting every quorum pass.
///
/// # The contract
///
/// * Answers are a function of the arguments for the duration of a step: the
///   interpreter may ask in any configuration of the step and relies on the
///   same question getting the same answer.
/// * A transition is asked at most once per selection, however many active
///   states inherit it. Two transitions with one guard text share a
///   [`GuardId`] and are each asked, with their own transition in the
///   context.
/// * The order: the active atomic states in document order, and for each its
///   transitions in priority order (its own, then each ancestor's), stopping
///   at the first that holds. No transition after the one that enabled a
///   state is asked for that state.
/// * [`quorum_met`](Self::quorum_met) is asked after the guard holds, or for
///   a transition without a guard.
/// * An error refuses the call with [`StepError::Guard`] by default. Under
///   [`Limits::with_guard_errors_as_false`] it counts as a false answer
///   instead, as the standard takes a condition that cannot be evaluated:
///   the selection queues `error.execution` ahead of every event of the
///   microstep it selects, goes on to the next row, and the chart's own
///   `error.execution` transition takes the event in the same macrostep.
///   Only that setting gives the standard's order. An evaluator that answers
///   false itself, with the caller passing `error.execution` to
///   [`Machine::resume`] as a [`Raised`] event, does not: that event joins
///   the queue after the events the microstep queued itself, it cannot join
///   a macrostep whose last selection failed, since `resume` has answered
///   `None`, and [`Machine::step`], [`Machine::fire`] and
///   [`Machine::initial`] take no event from the caller between microsteps.
pub trait GuardEvaluator {
    /// Whether the guard holds. `guard` indexes [`ResolvedChart::guards`] and
    /// `text` is that guard's string.
    fn holds(
        &self,
        guard: GuardId,
        text: &str,
        ctx: &GuardContext<'_>,
    ) -> std::result::Result<bool, GuardError>;

    /// Whether the quorum `required` of `transition` is met. It is asked for
    /// every transition with a quorum, after its guard holds, and for a
    /// transition without a guard; a false answer blocks the transition.
    ///
    /// An evaluator that answers by the approvals it holds, blocking until
    /// three:
    ///
    /// ```rust
    /// # #[cfg(feature = "xml")]
    /// # {
    /// use std::collections::HashMap;
    ///
    /// use scxml::interpret::{Env, Event, GuardContext, GuardError, GuardEvaluator, Machine};
    /// use scxml::{GuardId, TransitionId, parse_xml, resolve};
    ///
    /// // The approvals the host has collected, per transition.
    /// struct Approvals(HashMap<TransitionId, u32>);
    ///
    /// impl GuardEvaluator for Approvals {
    ///     fn holds(&self, _: GuardId, _: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
    ///         Ok(true)
    ///     }
    ///
    ///     fn quorum_met(
    ///         &self,
    ///         transition: TransitionId,
    ///         required: u32,
    ///         _: &GuardContext<'_>,
    ///     ) -> Result<bool, GuardError> {
    ///         Ok(self.0.get(&transition).copied().unwrap_or(0) >= required)
    ///     }
    /// }
    ///
    /// let ir = resolve(&parse_xml(r#"
    ///     <scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml"
    ///            version="1.0" initial="review">
    ///         <state id="review">
    ///             <transition event="approve" target="done" gnomes:quorum="3"/>
    ///         </state>
    ///         <final id="done"/>
    ///     </scxml>
    /// "#).unwrap()).unwrap();
    /// let machine = Machine::try_new(&ir).unwrap();
    /// let approve = TransitionId::new(0);
    /// let mut approvals = Approvals(HashMap::new());
    /// let start = machine.initial(&Env::new(&approvals)).unwrap().configuration;
    /// for count in 1..=3 {
    ///     approvals.0.insert(approve, count);
    ///     let next = machine.step(&start, &Event::new("approve"), &Env::new(&approvals)).unwrap();
    ///     assert_eq!(next.configuration.active == ["done"], count == 3);
    /// }
    /// # }
    /// ```
    fn quorum_met(
        &self,
        transition: TransitionId,
        required: u32,
        ctx: &GuardContext<'_>,
    ) -> std::result::Result<bool, GuardError>;
}

/// An evaluator must answer quorums as well as guards.
///
/// ```compile_fail
/// use scxml::GuardId;
/// use scxml::interpret::{GuardContext, GuardError, GuardEvaluator};
///
/// struct OnlyGuards;
///
/// impl GuardEvaluator for OnlyGuards {
///     fn holds(&self, _: GuardId, _: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
///         Ok(true)
///     }
/// }
/// ```
mod an_evaluator_without_quorum_met_does_not_compile {}

/// The guard evaluator [`guards_by_text`] builds: one closure answers each
/// guard by its text, the other each quorum by the number it requires.
#[derive(Clone, Copy)]
pub struct ByText<G, Q> {
    guard: G,
    quorum: Q,
}

impl<G, Q> fmt::Debug for ByText<G, Q> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("ByText { .. }")
    }
}

impl<G, Q> GuardEvaluator for ByText<G, Q>
where
    G: Fn(&str) -> bool,
    Q: Fn(u32) -> bool,
{
    fn holds(
        &self,
        _guard: GuardId,
        text: &str,
        _ctx: &GuardContext<'_>,
    ) -> std::result::Result<bool, GuardError> {
        Ok((self.guard)(text))
    }

    fn quorum_met(
        &self,
        _transition: TransitionId,
        required: u32,
        _ctx: &GuardContext<'_>,
    ) -> std::result::Result<bool, GuardError> {
        Ok((self.quorum)(required))
    }
}

/// A guard evaluator from two closures: `guard` answers a guard by its text,
/// and `quorum` answers a quorum by the number of approvals it requires. The
/// quorum answer is an argument of its own, so a caller always states it.
/// The bounds give the closures their parameter types.
pub fn guards_by_text<G, Q>(guard: G, quorum: Q) -> ByText<G, Q>
where
    G: Fn(&str) -> bool,
    Q: Fn(u32) -> bool,
{
    ByText { guard, quorum }
}

/// The guard evaluator [`guard_fn`] builds: one closure per method of
/// [`GuardEvaluator`].
#[derive(Clone, Copy)]
pub struct GuardFns<G, Q> {
    guard: G,
    quorum: Q,
}

impl<G, Q> fmt::Debug for GuardFns<G, Q> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("GuardFns { .. }")
    }
}

impl<G, Q> GuardEvaluator for GuardFns<G, Q>
where
    G: Fn(GuardId, &str, &GuardContext<'_>) -> std::result::Result<bool, GuardError>,
    Q: Fn(TransitionId, u32, &GuardContext<'_>) -> std::result::Result<bool, GuardError>,
{
    fn holds(
        &self,
        guard: GuardId,
        text: &str,
        ctx: &GuardContext<'_>,
    ) -> std::result::Result<bool, GuardError> {
        (self.guard)(guard, text, ctx)
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        required: u32,
        ctx: &GuardContext<'_>,
    ) -> std::result::Result<bool, GuardError> {
        (self.quorum)(transition, required, ctx)
    }
}

/// A guard evaluator from two closures with the arguments of the trait's
/// methods: `guard` answers [`GuardEvaluator::holds`] and `quorum` answers
/// [`GuardEvaluator::quorum_met`]. The bounds give the closures their
/// parameter types, so none needs writing out:
///
/// ```rust
/// use scxml::interpret::guard_fn;
///
/// let guards = guard_fn(|_, text, _| Ok(text == "approved"), |_, required, _| Ok(required <= 2));
/// # let _ = guards;
/// ```
pub fn guard_fn<G, Q>(guard: G, quorum: Q) -> GuardFns<G, Q>
where
    G: Fn(GuardId, &str, &GuardContext<'_>) -> std::result::Result<bool, GuardError>,
    Q: Fn(TransitionId, u32, &GuardContext<'_>) -> std::result::Result<bool, GuardError>,
{
    GuardFns { guard, quorum }
}

/// Bounds on the work of one step, and how a step takes a guard evaluator's
/// error. Build with `Limits::default()` and the setters.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    max_microsteps: usize,
    max_actions: usize,
    max_queued_events: usize,
    guard_errors_as_false: bool,
}

impl Limits {
    /// The most microsteps one call may take: the external event's
    /// microstep plus every eventless and internal-event microstep that
    /// follows (default: [`DEFAULT_MAX_MICROSTEPS`]). The one past it is
    /// refused as [`StepError::Livelock`].
    pub const fn max_microsteps(&self) -> usize {
        self.max_microsteps
    }

    /// The same limits with another [`max_microsteps`](Self::max_microsteps).
    pub const fn with_max_microsteps(mut self, value: usize) -> Self {
        self.max_microsteps = value;
        self
    }

    /// The most action references one call may return (default:
    /// [`DEFAULT_MAX_ACTIONS`]). The one past it is refused as
    /// [`StepError::TooManyActions`].
    pub const fn max_actions(&self) -> usize {
        self.max_actions
    }

    /// The same limits with another [`max_actions`](Self::max_actions).
    pub const fn with_max_actions(mut self, value: usize) -> Self {
        self.max_actions = value;
        self
    }

    /// The most internal events one call may hold queued at once: raised
    /// events and `done.state.<id>` events (default:
    /// [`DEFAULT_MAX_QUEUED_EVENTS`]). The one past it is refused as
    /// [`StepError::TooManyQueuedEvents`].
    pub const fn max_queued_events(&self) -> usize {
        self.max_queued_events
    }

    /// The same limits with another
    /// [`max_queued_events`](Self::max_queued_events).
    pub const fn with_max_queued_events(mut self, value: usize) -> Self {
        self.max_queued_events = value;
        self
    }

    /// Whether an error from [`GuardEvaluator::holds`] or
    /// [`GuardEvaluator::quorum_met`] counts as a false answer, as the
    /// standard takes a condition that cannot be evaluated (default: false,
    /// the error refuses the call as [`StepError::Guard`]).
    ///
    /// When true, a selection that meets an error records the row as
    /// blocked, by its guard ([`Blocked::Guard`]) or by its quorum
    /// ([`Blocked::Quorum`]), queues the internal event `error.execution`
    /// at once, ahead of every event the microstep it selects queues, and
    /// goes on to the next row. The event is taken in the same macrostep,
    /// where the chart's own `error.execution` transition can take it. A
    /// selection of the eventless and internal-event loop that queues an
    /// error and takes no transition counts as one microstep against
    /// [`max_microsteps`](Self::max_microsteps), so a guard that keeps
    /// failing is refused as [`StepError::Livelock`] rather than looping.
    /// [`Machine::available`] and [`Machine::diagnose`] answer the row as
    /// blocked, and [`Machine::fire`] refuses it as [`StepError::Blocked`].
    pub const fn guard_errors_as_false(&self) -> bool {
        self.guard_errors_as_false
    }

    /// The same limits with another
    /// [`guard_errors_as_false`](Self::guard_errors_as_false).
    pub const fn with_guard_errors_as_false(mut self, value: bool) -> Self {
        self.guard_errors_as_false = value;
        self
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_microsteps: DEFAULT_MAX_MICROSTEPS,
            max_actions: DEFAULT_MAX_ACTIONS,
            max_queued_events: DEFAULT_MAX_QUEUED_EVENTS,
            guard_errors_as_false: false,
        }
    }
}

/// The default [`Limits::max_microsteps`].
pub const DEFAULT_MAX_MICROSTEPS: usize = 1000;

/// The default [`Limits::max_actions`]: about 4 MB of action references.
pub const DEFAULT_MAX_ACTIONS: usize = 100_000;

/// The default [`Limits::max_queued_events`].
pub const DEFAULT_MAX_QUEUED_EVENTS: usize = 10_000;

/// What a step needs from its caller.
///
/// The evaluator is `Sync`, so an environment can be shared by threads that
/// step machines at once: `Env` is `Send` and `Sync`.
#[derive(Clone, Copy)]
pub struct Env<'a> {
    /// Decides guards and quorums.
    pub guards: &'a (dyn GuardEvaluator + Sync),
    /// Bounds the work of a step.
    pub limits: Limits,
}

impl<'a> Env<'a> {
    /// An environment with these guards and default limits.
    pub fn new(guards: &'a (dyn GuardEvaluator + Sync)) -> Self {
        Self {
            guards,
            limits: Limits::default(),
        }
    }

    /// The same environment with other limits.
    pub fn with_limits(mut self, limits: Limits) -> Self {
        self.limits = limits;
        self
    }
}

/// The environment holds no clock: the interpreter turns no delay into time.
///
/// ```compile_fail
/// let _ = scxml::interpret::Env::with_clock;
/// ```
mod env_has_no_clock {}

impl fmt::Debug for Env<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Env").field("limits", &self.limits).finish()
    }
}

/// The ids of states, as text separated by spaces, for an error's text.
fn ids(states: &[CompactString]) -> String {
    let parts: Vec<&str> = states.iter().map(CompactString::as_str).collect();
    parts.join(" ")
}

/// Positions of transitions, as numbers separated by spaces, for an error's
/// text.
fn positions(transitions: &[TransitionId]) -> String {
    let parts: Vec<String> = transitions.iter().map(ToString::to_string).collect();
    parts.join(" ")
}

/// What the error text names as the source of a refused entry: the
/// transitions of its microstep, or the chart's first entry when it has none.
fn entering(transitions: &[TransitionId]) -> String {
    if transitions.is_empty() {
        "the first entry enters".to_string()
    } else {
        format!("transitions {} enter", positions(transitions))
    }
}

/// What an illegal entry of this `reason` enters, for its text.
fn entered(reason: &str) -> &'static str {
    if reason == check::TARGET_BELOW {
        "targets that are not legal together"
    } else {
        "a configuration that is not legal"
    }
}

/// Why a step refused.
///
/// Its text shows every id and message of the input escaped and cut at 64
/// characters, and every position as a number.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum StepError {
    /// A guard evaluator failed, asked for a guard or for a quorum; its error
    /// is carried unchanged, as the source of this one. The guard's text is
    /// the chart's ([`ResolvedChart::guard`]). Never returned under
    /// [`Limits::with_guard_errors_as_false`], which takes the error as a
    /// false answer.
    #[error("the guard of transition {transition} failed: {error}")]
    Guard {
        /// The transition whose guard was asked.
        transition: TransitionId,
        /// The guard whose evaluation failed; `None` when the quorum's
        /// answer failed, the guard having held or there being none.
        guard: Option<GuardId>,
        /// The evaluator's error.
        #[source]
        error: GuardError,
    },
    /// The eventless and internal-event fixpoint did not settle within the bound.
    #[error(
        "no fixpoint within {bound} microsteps; configuration '{}'; transitions {}",
        bounded(&ids(.configuration)),
        positions(.transitions)
    )]
    Livelock {
        /// [`Limits::max_microsteps`].
        bound: usize,
        /// The active states when the bound was hit, in document order.
        configuration: Vec<CompactString>,
        /// The last transitions taken, oldest first.
        transitions: Vec<TransitionId>,
    },
    /// The actions of one call reached [`Limits::max_actions`], and one more
    /// was to be appended.
    #[error("the actions of one step passed the bound of {bound}")]
    TooManyActions {
        /// [`Limits::max_actions`].
        bound: usize,
    },
    /// The internal events queued in one call reached
    /// [`Limits::max_queued_events`], and one more was to be queued.
    #[error("the internal events queued in one step passed the bound of {bound}")]
    TooManyQueuedEvents {
        /// [`Limits::max_queued_events`].
        bound: usize,
    },
    /// [`Machine::fire`] was given a transition whose source state is not
    /// active.
    #[error(
        "transition {transition} is not enabled: its state '{}' is not active",
        bounded(.state)
    )]
    NotActive {
        /// The transition.
        transition: TransitionId,
        /// The state that defines it.
        state: CompactString,
    },
    /// [`Machine::fire`] was given a transition whose guard or quorum
    /// answered false.
    #[error("transition {transition} is blocked by its guard or its quorum")]
    Blocked {
        /// The transition.
        transition: TransitionId,
    },
    /// [`Machine::fire`] was given a transition the chart's table does not
    /// hold.
    #[error("transition {transition} is not in the chart")]
    UnknownTransition {
        /// The transition.
        transition: TransitionId,
    },
    /// A plain call ([`Machine::step`], [`Machine::fire`],
    /// [`Machine::initial`]) would return `action`, whose events only the
    /// caller can see: it holds, below an `<if>` or a `<foreach>`, a
    /// `<raise>` or a `<send>` to `#_internal`, or it sends to `#_internal`
    /// an event written as an expression or as content
    /// ([`Machine::needs_content`]). The whole call is refused. The caller
    /// runs it through [`Machine::begin_initial`] or [`Machine::begin`] and
    /// [`Machine::resume`], and reports what the action raised as
    /// [`Raised`].
    #[error(
        "action {action} raises events only the caller sees; run the step through begin and resume"
    )]
    NeedsContent {
        /// The action of the chart's action table.
        action: ActionId,
    },
    /// The configuration is not a legal configuration of the machine's
    /// chart ([`Machine::check`]), or names a state the chart does not
    /// have.
    #[error(
        "unusable configuration: {reason}{}",
        .state.as_ref().map(|s| format!(" '{}'", bounded(s))).unwrap_or_default()
    )]
    Configuration {
        /// What is wrong with it.
        reason: &'static str,
        /// The state it names, when the fault is one state's.
        state: Option<CompactString>,
    },
    /// A microstep would enter a configuration that is not legal, or takes a
    /// transition with a target below another one, because of the records or
    /// defaults that replace the history states of a list. Section 3.11 of
    /// the Recommendation allows neither, and the second is refused also
    /// where the states entered would be a legal configuration. `resolve`
    /// admits such a list when some records make it legal. The microstep
    /// enters nothing.
    #[error(
        "{} {}: {reason}{}",
        entering(.transitions),
        entered(.reason),
        .state.as_ref().map(|s| format!(" '{}'", bounded(s))).unwrap_or_default()
    )]
    IllegalEntry {
        /// The transitions of the microstep; none for the chart's first entry.
        transitions: Vec<TransitionId>,
        /// What is wrong, in the words of [`Machine::check`], or that a
        /// target has another target below it.
        reason: &'static str,
        /// The state at fault, the upper one of two targets; `None` for the
        /// chart's top level.
        state: Option<CompactString>,
    },
    /// [`Machine::restore`] or [`Machine::hold_snapshot`] was given a
    /// snapshot of another chart, or one written under another version of
    /// the fingerprint's procedure than
    /// [`FINGERPRINT_VERSION`](crate::FINGERPRINT_VERSION), whose
    /// fingerprint may be this chart's.
    #[error(
        "the snapshot is of the chart {found} under fingerprint version {version}, not of this machine's chart {expected} under version {}",
        crate::FINGERPRINT_VERSION
    )]
    SnapshotMismatch {
        /// The fingerprint of the machine's chart.
        expected: Fingerprint,
        /// The fingerprint the snapshot holds.
        found: Fingerprint,
        /// The version of the fingerprint's procedure the snapshot holds.
        version: u8,
    },
    /// The resolved chart is refused by the structural tier of its check
    /// ([`Machine::try_new`]), or holds an index outside the table it
    /// indexes.
    #[error("the resolved chart is refused: {0}")]
    Ir(#[from] IrError),
}

/// What [`Machine::available`] found of a row: whether it could fire now.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Verdict {
    /// Its guard holds or it has none, and its quorum is met or it has none.
    Holds,
    /// Its guard answered false, or its quorum was not met.
    Blocked(Blocked),
    /// An earlier row of the same state holds and takes every event this row
    /// takes, so this row is never selected from that state; it was not
    /// asked. An eventless row with a delay, which waits for its timer, is
    /// never shadowed and shadows no row.
    Shadowed,
}

/// A row an active state would try: the transition, the state that tries it,
/// and the state that defines it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Candidate {
    /// The transition.
    pub transition: TransitionId,
    /// The active atomic or final state whose rows list it.
    pub state: StateId,
    /// The state that defines the transition: `state`, or an ancestor of it.
    pub source: StateId,
}

/// A row of [`Machine::available`]: a [`Candidate`] with what the chart
/// says of it and whether it could fire now.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Available<'m> {
    /// The row.
    pub candidate: Candidate,
    /// The events it takes; empty for an eventless transition.
    pub descriptors: &'m [EventDescriptor],
    /// Its targets as the chart writes them; empty for a targetless one.
    pub targets: &'m [StateId],
    /// The states of its entry set that have no child in it, in document
    /// order; a history target is listed as itself.
    pub entry_leaves: Vec<StateId>,
    /// Its guard.
    pub guard: Option<GuardId>,
    /// Its quorum.
    pub quorum: Option<u32>,
    /// Whether it could fire now.
    pub verdict: Verdict,
}

/// Whether an event would fire anything in a configuration, and what stood in
/// the way. Evaluates guards and quorums but changes nothing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Diagnosis {
    /// At least one transition is enabled by the event.
    pub fires: bool,
    /// The transitions matching the event that a false guard or an unmet
    /// quorum blocked, in the order they were tried.
    pub blocked: Vec<Blocked>,
}

impl Diagnosis {
    /// A diagnosis with these fields.
    pub fn new(fires: bool, blocked: Vec<Blocked>) -> Self {
        Self { fires, blocked }
    }
}

/// The configuration after entering the chart's
/// [`initial_entry`](ResolvedChart::initial_entry), with history substituted
/// (see [`Machine::initial`]), and running eventless transitions to a
/// fixpoint.
///
/// Builds a [`Machine`] for the call through [`Machine::try_new`], whose
/// refusal is [`StepError::Ir`]: the structural check of the chart and the
/// index of its hierarchy, then the tables a machine keeps: the marks of a
/// selection, two slots per transition, and, as the call needs them, the
/// states whose rows take each event, one entry per descriptor of a row,
/// the facts of the rows an entry reads, one slot per transition, and the
/// names of the done events, one slot per state. Each is linear in the
/// chart. A kept `Machine` builds each once.
pub fn initial(ir: &ResolvedChart, env: &Env<'_>) -> std::result::Result<StepResult, StepError> {
    Machine::try_new(ir)?.initial(env)
}

/// One macrostep for one external event; see the [module](self) documentation.
///
/// Builds a [`Machine`] for the call through [`Machine::try_new`], whose
/// refusal is [`StepError::Ir`]: the structural check of the chart and the
/// index of its hierarchy, then the tables a machine keeps: the marks of a
/// selection, two slots per transition, and, as the call needs them, the
/// states whose rows take each event, one entry per descriptor of a row,
/// the facts of the rows an entry reads, one slot per transition, and the
/// names of the done events, one slot per state. Each is linear in the
/// chart. A kept `Machine` builds each once.
pub fn step(
    ir: &ResolvedChart,
    configuration: &Configuration,
    event: &Event,
    env: &Env<'_>,
) -> std::result::Result<StepResult, StepError> {
    Machine::try_new(ir)?.step(configuration, event, env)
}

/// Count the ids [`Configuration::leaves`] reads in unit tests; nothing
/// outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_leaf_read() {}

#[cfg(test)]
thread_local! {
    /// Ids the lists of leaves on this thread read.
    static LEAF_READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_leaf_read() {
    LEAF_READS.with(|v| v.set(v.get() + 1));
}

/// Count the ids [`Configuration::is_active`] compares and the lookups
/// [`GuardContext::is_active`] makes in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_active_read() {}

#[cfg(test)]
thread_local! {
    /// Ids compared and positions looked up by the activity tests on this
    /// thread.
    static ACTIVE_READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_active_read() {
    ACTIVE_READS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use super::{
        ACTIVE_READS, Configuration, Env, Event, GuardContext, GuardError, GuardEvaluator,
        LEAF_READS, Machine,
    };
    use crate::model::{State, Statechart};
    use crate::resolve::resolve;
    use crate::resolve::{GuardId, TransitionId};

    /// The configuration of a top-level compound state `p` holding a
    /// compound state `c` of `n` atomic children, of which the last is
    /// active, and the machine of its chart.
    fn one_wide_level(n: usize) -> (Machine<crate::resolve::ResolvedChart>, Configuration) {
        let children = (0..n).map(|i| State::atomic(format!("a{i}"))).collect();
        let last = format!("a{}", n - 1);
        let c = State::compound("c", last.as_str(), children);
        let p = State::compound("p", "c", vec![c]);
        let ir = resolve(&Statechart::new("p", vec![p])).expect("resolves");
        let machine = Machine::try_new(ir).expect("admitted");
        let configuration = Configuration {
            active: vec!["p".into(), "c".into(), last.into()],
            history: std::collections::BTreeMap::new(),
        };
        (machine, configuration)
    }

    #[test]
    fn the_leaves_of_a_configuration_read_its_ids_without_their_children() {
        // `c`'s one active child is its last, so a test that probed the
        // children of `c` in the active set would read every child before
        // it, which the count then shows.
        let [small, large] = [1_000, 3_000].map(|n| {
            let (machine, configuration) = one_wide_level(n);
            LEAF_READS.with(|v| v.set(0));
            let leaves: Vec<&str> = configuration.leaves(&machine).collect();
            assert_eq!(leaves, [format!("a{}", n - 1)]);
            LEAF_READS.with(std::cell::Cell::get)
        });
        assert_eq!(small, 6, "{small} reads at 1,000 children");
        assert_eq!(
            small, large,
            "{large} at 3,000 children against {small} at 1,000"
        );
    }

    /// An evaluator that asks, for each guard, whether the state its text
    /// names is active, through the context and through its configuration,
    /// and keeps the reads of each and whether the answers agreed.
    struct Asking {
        reads: std::sync::Mutex<(u64, u64)>,
        agreed: std::sync::atomic::AtomicBool,
    }

    impl GuardEvaluator for Asking {
        fn holds(
            &self,
            _: GuardId,
            text: &str,
            ctx: &GuardContext<'_>,
        ) -> Result<bool, GuardError> {
            let start = ACTIVE_READS.with(std::cell::Cell::get);
            let positional = ctx.is_active(text);
            let middle = ACTIVE_READS.with(std::cell::Cell::get);
            let by_ids = ctx.configuration().is_active(text);
            let end = ACTIVE_READS.with(std::cell::Cell::get);
            if let Ok(mut reads) = self.reads.lock() {
                reads.0 += middle - start;
                reads.1 += end - middle;
            }
            if positional != by_ids {
                self.agreed
                    .store(false, std::sync::atomic::Ordering::Relaxed);
            }
            Ok(positional)
        }

        fn quorum_met(
            &self,
            _: TransitionId,
            _: u32,
            _: &GuardContext<'_>,
        ) -> Result<bool, GuardError> {
            Ok(true)
        }
    }

    #[test]
    fn a_guard_context_can_be_shared_across_threads() {
        // An evaluator may hand the context to other threads while it
        // decides, so the configuration it writes at its first read is held
        // as threads share it.
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<GuardContext<'static>>();
    }

    #[test]
    fn a_guard_context_a_machine_built_tells_an_active_state_by_its_position() {
        // A parallel state of `n` regions, each `a` to `b` on `go` under the
        // guard that names the last region's `a`, active and the last of the
        // active ids: the context answers each ask by one lookup, where a
        // comparison with each active id reads them all.
        let [small, large] = [1_000, 3_000].map(|n| {
            let last = format!("r{}a", n - 1);
            let regions = (0..n)
                .map(|i| {
                    let mut a = State::atomic(format!("r{i}a"));
                    a.transitions.push(
                        crate::model::Transition::new("go", format!("r{i}b"))
                            .with_guard(last.as_str()),
                    );
                    State::compound(
                        format!("r{i}"),
                        format!("r{i}a"),
                        vec![a, State::atomic(format!("r{i}b"))],
                    )
                })
                .collect();
            let ir = resolve(&Statechart::new("p", vec![State::parallel("p", regions)]))
                .expect("resolves");
            let machine = Machine::try_new(&ir).expect("admitted");
            let asking = Asking {
                reads: std::sync::Mutex::new((0, 0)),
                agreed: std::sync::atomic::AtomicBool::new(true),
            };
            let env = Env::new(&asking);
            let start = machine.initial(&env).expect("initial").configuration;
            *asking.reads.lock().expect("unpoisoned") = (0, 0);
            let next = machine.step(&start, &Event::new("go"), &env).expect("go");
            assert!(next.configuration.is_active(&format!("r{}b", n - 1)));
            assert!(
                asking.agreed.load(std::sync::atomic::Ordering::Relaxed),
                "the two answers differ at {n} regions"
            );
            *asking.reads.lock().expect("unpoisoned")
        });
        println!("positional reads {small:?} at 1,000 regions, {large:?} at 3,000");
        // Each region's row asks its guard once: one lookup each through the
        // context, against every active id before the last region's `a`.
        assert_eq!(small.0, 1_000);
        assert_eq!(large.0, 3_000);
        assert!(small.1 >= 1_000 * 1_000, "{small:?}");
    }

    #[test]
    fn a_guard_context_of_available_tells_an_active_state_by_its_position() {
        // The chart of the test above, listed by `available`: each region's
        // row asks its guard once, whose context answers by one lookup, as
        // a step's does, where a comparison with each active id reads every
        // active id before the last region's `a`.
        let [small, large] = [1_000, 3_000].map(|n| {
            let last = format!("r{}a", n - 1);
            let regions = (0..n)
                .map(|i| {
                    let mut a = State::atomic(format!("r{i}a"));
                    a.transitions.push(
                        crate::model::Transition::new("go", format!("r{i}b"))
                            .with_guard(last.as_str()),
                    );
                    State::compound(
                        format!("r{i}"),
                        format!("r{i}a"),
                        vec![a, State::atomic(format!("r{i}b"))],
                    )
                })
                .collect();
            let ir = resolve(&Statechart::new("p", vec![State::parallel("p", regions)]))
                .expect("resolves");
            let machine = Machine::try_new(&ir).expect("admitted");
            let asking = Asking {
                reads: std::sync::Mutex::new((0, 0)),
                agreed: std::sync::atomic::AtomicBool::new(true),
            };
            let env = Env::new(&asking);
            let start = machine.initial(&env).expect("initial").configuration;
            *asking.reads.lock().expect("unpoisoned") = (0, 0);
            let rows = machine.available(&start, &env).expect("available");
            assert_eq!(rows.len(), n);
            assert!(
                asking.agreed.load(std::sync::atomic::Ordering::Relaxed),
                "the two answers differ at {n} regions"
            );
            *asking.reads.lock().expect("unpoisoned")
        });
        println!("positional reads {small:?} at 1,000 regions, {large:?} at 3,000");
        assert_eq!(small.0, 1_000);
        assert_eq!(large.0, 3_000);
    }

    #[test]
    fn the_leaves_of_any_list_of_ids_are_those_with_no_listed_child() {
        // Every subset of the ids below, an unknown one included, forwards,
        // backwards and with its first id repeated at the end, against a
        // test of each id's children in the list: a state listed with a
        // grandchild but not the child, and ids out of document order, are
        // answered as the children say.
        let c = State::compound(
            "c",
            "a0",
            vec![
                State::atomic("a0"),
                State::atomic("a1"),
                State::atomic("a2"),
            ],
        );
        let p = State::compound("p", "c", vec![c, State::atomic("d")]);
        let ir = resolve(&Statechart::new("p", vec![p, State::atomic("out")])).expect("resolves");
        let machine = Machine::try_new(&ir).expect("admitted");
        let index = machine.index();
        let ids = ["p", "c", "a0", "a1", "a2", "d", "out", "unknown"];
        for mask in 0..(1u32 << ids.len()) {
            let subset: Vec<&str> = (0..ids.len())
                .filter(|i| mask & (1 << i) != 0)
                .map(|i| ids[i])
                .collect();
            let mut repeated = subset.clone();
            repeated.extend(subset.first().copied());
            let backwards: Vec<&str> = subset.iter().rev().copied().collect();
            for list in [subset, backwards, repeated] {
                let configuration = Configuration {
                    active: list.iter().map(|&id| id.into()).collect(),
                    history: std::collections::BTreeMap::new(),
                };
                let scanned: Vec<&str> = list
                    .iter()
                    .copied()
                    .filter(|id| {
                        index.state_id(id).is_some_and(|s| {
                            !index
                                .children(s)
                                .iter()
                                .any(|k| list.contains(&ir.states[k.index()].id.as_str()))
                        })
                    })
                    .collect();
                let leaves: Vec<&str> = configuration.leaves(&machine).collect();
                assert_eq!(leaves, scanned, "{list:?}");
            }
        }
    }
}
