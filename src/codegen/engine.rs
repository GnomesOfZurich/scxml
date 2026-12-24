//! The engine of the generated code: the macrostep over a chart's tables.
//!
//! It is written once, here, as a template (`super::template`) rendered in two modes. In
//! embedded mode, the default, `generate` writes the rendering into every chart module
//! after its tables, and the engine reads the module's own tables by name. In shared mode,
//! `generate_engine` writes it once, as a module of its own, generic over the `Tables`
//! trait that each chart module generated in shared mode implements for its `Chart`, so
//! that the chart modules of one crate share one engine. Both renderings are one
//! procedure: a slot changes how the engine names a chart's table or type, never what a
//! step does.
//!
//! The engine takes the interpreter's steps in the interpreter's order (selection,
//! conflict removal, exit with the history record, the transitions' actions in
//! document order, entry, then the eventless and internal-event microsteps to a
//! fixpoint), written over the generated
//! tables instead of the IR, so that the differential test compares two runs of one
//! procedure. It counts each microstep it takes against `Limits::max_microsteps`, the
//! external event's and the eventless and internal-event ones, as the interpreter counts
//! them, and refuses an action past `Limits::max_actions` and a queued internal event past
//! `Limits::max_queued_events` where the interpreter refuses them; it asks each
//! transition's guard and quorum once per selection, as the interpreter asks them, and
//! exits every active state when a top-level final state halts the machine.
//!
//! A transition into a history state from inside that state's parent takes
//! its domain from the states the history state restores or its default
//! enters, as Appendix D's `getTransitionDomain` takes it from the effective
//! targets: the row's written domain, `upper`, is where the search ends. The
//! domain is taken once, when the row is selected, from the records before
//! the microstep's exits, and the microstep exits and enters only below it.
//! Entering only below the domain is a reading of the text: the history arm
//! of `addDescendantStatesToEnter` walks the restored states up to the
//! history state's parent, and `enterStates` enters every state collected,
//! which would run the `onentry` of a state between the domain and that
//! parent without its `onexit`, or give a region a second active child;
//! `computeEntrySet`'s prose says that ancestors outside the domain "will
//! not have been exited", and the engine enters none of them.
//!
//! Every history state of an entry set is replaced before the set is built,
//! by its record or its default, as section 3.13 replaces the history
//! states of the targets, and the entry set is then built from the states
//! that replaced them: Appendix D's pseudocode completes the parent's
//! parallel states after each history state, which can give a region two
//! active children. The generated `Config::from_ids` refuses records no run
//! leaves (`ConfigError::RecordsDisagree`). A microstep whose entry would
//! leave a configuration that is not legal, or that takes a transition with
//! one target below another, is refused as `StepError::IllegalEntry`, as the
//! interpreter refuses it.

/// The template of the engine, with the marks of `super::template`: in shared mode
/// `Tables` and `DERIVE_SERDE` first, then in both modes `Limits` to `GuardFn` and its
/// `Guards`, and in `ENGINE_REST` the guard of a row to the end of the step; a slot
/// wherever the shared rendering differs from the embedded one, and a section around the
/// variant of `ConfigError` that only `Config::restore` gives and its arm of `Display`,
/// written only with the snapshot form, so that a module or an engine without it holds no
/// variant nothing constructs. Both renderings are output: `generate` writes the embedded
/// one after a chart module's tables and after the action types
/// (`super::actions::TYPES`, a template too), then `GUARD_FN` and `ENGINE_REST`, and
/// `generate_engine` writes the shared one after the action types, then `ENGINE_REST`.
///
/// Every line of either rendering is at most 96 columns wide and laid out as rustfmt lays
/// it out, so that the engine stays rustfmt-clean also four columns in, in a module the
/// generator wraps. Where a slot would change the layout of a line, it covers the whole
/// statement or item in both renderings.
///
/// The embedded rendering uses the names a chart module's tables define: `State`, `Node`,
/// `Guard`, `Transition`, `Event`, `ActionKind`, `ACTIONS`, the default bounds
/// `MAX_MICROSTEPS`, `MAX_ACTIONS` and `MAX_QUEUED_EVENTS`, the private table `ROWS` and
/// the private functions `state_id`, `parent`, `kind_tag`, `kids`, `initial_of`,
/// `on_entry`, `on_exit`, `raised`, `history_default`, `through`, `overlapping`,
/// `internal_row`, `waits`, `timers_of`, `initial_content`, `by_default`, `needs_content`, `rows`, `quorum_of`,
/// `position_of`, `takers_of` and the constants `INITIAL_ENTRY`, `INITIAL_DEFAULTS`, `END`,
/// `ANY_TAKERS`, `EVENTLESS_TAKERS` and `TIMERS`. The
/// shared rendering reads the same through `C: Tables`: the types as its associated
/// types, the tables as its constants and functions, and the methods the embedded engine
/// calls on the chart's types (`State::index`, `State::from_index`, `Node::index`,
/// `Transition::ALL`, `Transition::id`, `Event::name`) as its functions `state_index`,
/// `state_from_index`, `node_index`, `transition_at`, `transition_id` and `event_name`.
/// It adds `Tables`, and `DERIVE_SERDE`, which each chart module of the engine asserts
/// equal to its own snapshot form.
pub(super) const ENGINE: &str = r#"$[$|/// The tables of one chart, which the module generated for the chart in shared mode
/// implements for its `Chart`: the engine reads a chart through them only.
#[allow(dead_code)]
pub trait Tables: Sized + Copy + std::fmt::Debug + PartialEq + Eq + 'static {
    /// The chart's atomic and final states, its `State`.
    type State: Copy + std::fmt::Debug + PartialEq + Eq + 'static;
    /// The states that can be active, its `Node`.
    type Node: Copy + std::fmt::Debug + PartialEq + Eq + 'static;
    /// The guards of its guard table, its `Guard`.
    type Guard: Copy + std::fmt::Debug + PartialEq + Eq + 'static;
    /// The rows of its transition table, its `Transition`.
    type Transition: Copy + std::fmt::Debug + PartialEq + Eq + 'static;
    /// Its events, its `Event`.
    type Event: Copy + std::fmt::Debug + PartialEq + Eq + 'static;
    /// Every row of the transition table, by its position.
    const ROWS: &'static [Row<Self>];
    /// The descriptor of every action of the action table.
    const ACTIONS: &'static [ActionKind<Self>];
    /// Every delayed transition, with its state and delay.
    const TIMERS: &'static [Timer<Self>];
    /// The stored entry set of the chart's initial transition.
    const INITIAL_ENTRY: &'static [usize];
    /// The compound states that set enters by default.
    const INITIAL_DEFAULTS: &'static [usize];
    /// One past the position of the last state of each state's subtree, by position.
    const END: &'static [usize];
    /// The name of the event `done.state.<id>` of each state, by position.
    const DONE: &'static [&'static str];
    /// The states with a row whose descriptor is `*`, in document order.
    const ANY_TAKERS: &'static [usize];
    /// The states with an eventless row that does not wait for its timer, in document order.
    const EVENTLESS_TAKERS: &'static [usize];
    /// The default bound on the microsteps of one call.
    const MAX_MICROSTEPS: usize;
    /// The default bound on the actions of one call.
    const MAX_ACTIONS: usize;
    /// The default bound on the internal events one call holds queued.
    const MAX_QUEUED_EVENTS: usize;
    /// The id of the state at position `i`.
    fn state_id(i: usize) -> &'static str;
    /// The parent of the state at `i`, `None` at the top level.
    fn parent(i: usize) -> Option<usize>;
    /// The kind of the state at `i`, as the engine numbers kinds.
    fn kind_tag(i: usize) -> usize;
    /// The children of the state at `i`, in document order.
    fn kids(i: usize) -> &'static [usize];
    /// The states the state at `i` enters by default.
    fn initial_of(i: usize) -> &'static [usize];
    /// The entry actions of the state at `i`.
    fn on_entry(i: usize) -> &'static [usize];
    /// The exit actions of the state at `i`.
    fn on_exit(i: usize) -> &'static [usize];
    /// The event the engine queues for the action `id`, if any.
    fn raised(id: usize) -> Option<&'static str>;
    /// The targets and actions of the default the history state at `i` writes.
    fn history_default(i: usize) -> Option<(&'static [usize], &'static [usize])>;
    /// The history targets of the row `id` when it enters one from inside its parent.
    fn through(id: usize) -> &'static [usize];
    /// The targets of the row `id` when one may lie below another once its history states are
    /// replaced.
    fn overlapping(id: usize) -> &'static [usize];
    /// Whether the row `id` is an internal transition.
    fn internal_row(id: usize) -> bool;
    /// Whether the row `id` waits for its timer: a delay and no event.
    fn waits(id: usize) -> bool;
    /// The positions in `TIMERS` of the delayed transitions of the state at `i`.
    fn timers_of(i: usize) -> &'static [usize];
    /// The `<initial>` content of the compound state at `i`.
    fn initial_content(i: usize) -> &'static [usize];
    /// The compound states the row `id` enters by default.
    fn by_default(id: usize) -> &'static [usize];
    /// Whether a plain call refuses to return the action `id`.
    fn needs_content(id: usize) -> bool;
    /// The rows `state` tries, in priority order.
    fn rows(state: Self::State) -> &'static [usize];
    /// The quorum `transition` requires, if any.
    fn quorum_of(transition: Self::Transition) -> Option<u32>;
    /// The position of the state with the id `id`.
    fn position_of(id: &str) -> Option<usize>;
    /// The states with a row whose descriptors name `name`, in document order.
    fn takers_of(name: &str) -> &'static [usize];
    /// The position of `state`.
    fn state_index(state: Self::State) -> usize;
    /// The atomic or final state at `i`, if it is one.
    fn state_from_index(i: usize) -> Option<Self::State>;
    /// The position of `node`.
    fn node_index(node: Self::Node) -> usize;
    /// The transition at the row `id`.
    fn transition_at(id: usize) -> Self::Transition;
    /// The row of `transition`.
    fn transition_id(transition: Self::Transition) -> usize;
    /// The name of `event`.
    fn event_name(event: Self::Event) -> &'static str;
}

/// Whether this engine was generated with the snapshot form (`derive_serde`): only then
/// does `ConfigError` hold `SnapshotMismatch`. Each chart module of the engine asserts
/// that it was generated with the same, so that a mismatch names the option.
#[allow(dead_code)]
#[doc(hidden)]
pub const DERIVE_SERDE: bool = $+[true$|false$];

$]/// Bounds on the work of one call, and how a call takes an error of the caller's
/// `Guards`: `Limits::default()` holds `MAX_MICROSTEPS`, `MAX_ACTIONS` and
/// `MAX_QUEUED_EVENTS`, and refuses the call at an error. Set the bounds by their fields
/// and the mode by `with_guard_errors_as_false`.
#[allow(dead_code)]
#[derive($[Debug, $|$]Clone, Copy, PartialEq, Eq)]
pub struct Limits$[$|<C: Tables>$] {
    /// The most microsteps one call may take: the external event's and every
    /// eventless and internal-event microstep that follows. An event that
    /// enables nothing takes none. The one past it is refused as
    /// `StepError::Livelock`.
    pub max_microsteps: usize,
    /// The most actions one call may return; the one past it is refused as
    /// `StepError::TooManyActions`.
    pub max_actions: usize,
    /// The most internal events one call may hold queued at once, raised
    /// events and `done.state.<id>` events; the one past it is refused as
    /// `StepError::TooManyQueuedEvents`.
    pub max_queued_events: usize,
$[$|    /// The chart whose `Tables` give the defaults.
    pub chart: PhantomData<C>,
$]    /// Whether an error of the caller's `Guards` counts as a false answer.
    guard_errors_as_false: bool,
}

#[allow(dead_code)]
impl$[$|<C: Tables>$] Limits$[$|<C>$] {
    /// Whether an error of `Guards::holds` or `Guards::quorum_met` counts as a false
    /// answer, as the standard takes a condition that cannot be evaluated (default: false,
    /// the error refuses the call as `StepError::Guard`).
    ///
    /// When true, a selection that meets an error skips the row as a false answer would,
    /// queues the internal event `error.execution` at once, ahead of every event the
    /// microstep it selects queues, and goes on to the next row. The event is taken in the
    /// same macrostep, where the chart's own `error.execution` transition can take it. A
    /// selection of the eventless and internal-event loop that queues an error and takes
    /// no transition counts as one microstep against `max_microsteps`, so a guard that
    /// keeps failing is refused as `StepError::Livelock` rather than looping.
    /// `Config::fire_with` refuses the row as `StepError::Blocked`.
    pub const fn guard_errors_as_false(&self) -> bool {
        self.guard_errors_as_false
    }

    /// The same limits with another `guard_errors_as_false`.
    pub const fn with_guard_errors_as_false(mut self, value: bool) -> Self {
        self.guard_errors_as_false = value;
        self
    }
}

impl$[$|<C: Tables>$] Default for Limits$[$|<C>$] {
    fn default() -> Self {
        Limits {
            max_microsteps: $[$|C::$]MAX_MICROSTEPS,
            max_actions: $[$|C::$]MAX_ACTIONS,
            max_queued_events: $[$|C::$]MAX_QUEUED_EVENTS,
$[$|            chart: PhantomData,
$]            guard_errors_as_false: false,
        }
    }
}
$[$|
// Printed as the embedded engine's `Limits` is, without the chart.
impl<C: Tables> std::fmt::Debug for Limits<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Limits")
            .field("max_microsteps", &self.max_microsteps)
            .field("max_actions", &self.max_actions)
            .field("max_queued_events", &self.max_queued_events)
            .field("guard_errors_as_false", &self.guard_errors_as_false)
            .finish()
    }
}
$]
/// Why a step refused. The configuration it was asked of is left as it was.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StepError<$[$|C: Tables, $]E> {
    /// The caller's `Guards` failed, asked for the guard of `transition`, or
    /// for its quorum when `guard` is `None`; its error is carried unchanged.
    Guard {
        /// The transition whose guard was asked.
        transition: $[$|C::$]Transition,
        /// Its guard; `None` when the quorum's answer failed.
        guard: Option<$[$|C::$]Guard>,
        /// The caller's error.
        error: E,
    },
    /// The eventless and internal-event microsteps did not settle within the
    /// bound.
    Livelock {
        /// `Limits::max_microsteps`.
        bound: usize,
        /// The ids of the active states when the bound was hit.
        config: Vec<&'static str>,
        /// The last transitions taken, oldest first, eight at most.
        transitions: Vec<$[$|C::$]Transition>,
    },
    /// The actions of one call reached `Limits::max_actions`, and one more
    /// was to be appended.
    TooManyActions {
        /// `Limits::max_actions`.
        bound: usize,
    },
    /// The internal events queued in one call reached
    /// `Limits::max_queued_events`, and one more was to be queued.
    TooManyQueuedEvents {
        /// `Limits::max_queued_events`.
        bound: usize,
    },
    /// `Config::fire` was given a transition whose source state is not
    /// active.
    NotActive {
        /// The transition.
        transition: $[$|C::$]Transition,
        /// The id of the state that defines it.
        state: &'static str,
    },
    /// `Config::fire` was given a transition whose guard or quorum answered
    /// false.
    Blocked {
        /// The transition.
        transition: $[$|C::$]Transition,
    },
    /// A plain call (`Config::step`, `Config::fire`, `Config::initial`) would return
    /// `action`, whose events only the caller can see (`needs_content`). The whole call is
    /// refused. The caller runs it through `Config::begin_initial` or `Config::begin` and
    /// `Config::resume`, and reports what the action raised as `Raised`.
    NeedsContent {
        /// The index of the action in the chart's action table.
        action: usize,
    },
    /// A microstep would enter a configuration that is not legal, or takes a transition with
    /// a target below another one, because of the records or defaults that replace the history
    /// states of a list. The second is refused also where the states entered would be a legal
    /// configuration. `resolve` admits such a list when some records make it legal. The
    /// microstep enters nothing.
    IllegalEntry {
        /// The transitions of the microstep; none for the chart's first entry.
        transitions: Vec<$[$|C::$]Transition>,
        /// What is wrong with the configuration or with the targets.
        error: ConfigError,
    },
}

impl<$[$|C: Tables, $]E: std::fmt::Display> std::fmt::Display for StepError<$[$|C, $]E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            StepError::Guard {
                transition, error, ..
            } => {
                let id = $[transition.id()$|C::transition_id(*transition)$];
                write!(f, "the guard of transition {id} failed: {error}")
            }
            StepError::Livelock {
                bound,
                config,
                transitions,
            } => {
$[                let ids: Vec<String> = transitions.iter().map(|t| t.id().to_string()).collect();
$|                let ids: Vec<String> = transitions
                    .iter()
                    .map(|t| C::transition_id(*t).to_string())
                    .collect();
$]                write!(
                    f,
                    "no fixpoint within {bound} microsteps; configuration '{}'; transitions {}",
                    config.join(" "),
                    ids.join(" ")
                )
            }
            StepError::TooManyActions { bound } => {
                write!(f, "the actions of one step passed the bound of {bound}")
            }
            StepError::TooManyQueuedEvents { bound } => {
                let what = "the internal events queued in one step";
                write!(f, "{what} passed the bound of {bound}")
            }
            StepError::NotActive { transition, state } => {
                let id = $[transition.id()$|C::transition_id(*transition)$];
                let why = format!("its state '{state}' is not active");
                write!(f, "transition {id} is not enabled: {why}")
            }
            StepError::Blocked { transition } => {
                let id = $[transition.id()$|C::transition_id(*transition)$];
                write!(f, "transition {id} is blocked by its guard or its quorum")
            }
            StepError::NeedsContent { action } => {
                let how = "run the step through begin and resume";
                write!(
                    f,
                    "action {action} raises events only the caller sees; {how}"
                )
            }
            StepError::IllegalEntry { transitions, error } => {
$[                let ids: Vec<String> = transitions.iter().map(|t| t.id().to_string()).collect();
$|                let ids: Vec<String> = transitions
                    .iter()
                    .map(|t| C::transition_id(*t).to_string())
                    .collect();
$]                let what = match error {
                    ConfigError::TargetBelow { .. } => "targets that are not legal together",
                    _ => "a configuration that is not legal",
                };
                if ids.is_empty() {
                    write!(f, "the first entry enters {what}: {error}")
                } else {
                    write!(f, "transitions {} enter {what}: {error}", ids.join(" "))
                }
            }
        }
    }
}

impl<$[$|C: Tables, $]E: std::error::Error + 'static> std::error::Error for StepError<$[$|C, $]E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            StepError::Guard { error, .. } => Some(error),
            StepError::IllegalEntry { error, .. } => Some(error),
            _ => None,
        }
    }
}

/// Where in a step an action runs.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    /// An exit action of a state that exits.
    Exit,
    /// An action of a transition.
    Transition,
    /// An entry action of a state that is entered.
    Entry,
}

/// An action to run, by index and by its descriptor; `action_name` names it.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ActionRef$[$|<C: Tables>$] {
    /// Index of the action in the chart's action table.
    pub id: usize,
    /// Whether this is an exit, transition or entry action.
    pub phase: Phase,
    /// The id of the state that owns it.
    pub state: &'static str,
    /// What the action does: `ACTIONS[id]`.
    pub action: &'static ActionKind$[$|<C>$],
}

/// What the external event did, or what `Config::initial` did.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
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
/// states it exited and entered, by id.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Microstep$[$|<C: Tables>$] {
    /// The event, `None` for eventless transitions and for the chart's first
    /// entry.
    pub event: Option<String>,
    /// The transitions taken, in selection order. Their actions run in the order
    /// of their rows, which is document order. Empty for the chart's first entry.
    pub transitions: Vec<$[$|C::$]Transition>,
    /// The states exited, in exit order (innermost first, reverse document
    /// order); when the microstep halts the machine, every state then
    /// active, after those it left.
    pub exited: Vec<&'static str>,
    /// The states entered, in document order.
    pub entered: Vec<&'static str>,
}

/// A row an active state would try: the transition, the active atomic or
/// final state whose rows list it, and the state that defines it, that state
/// or an ancestor of it.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Candidate$[$|<C: Tables>$] {
    /// The transition.
    pub transition: $[$|C::$]Transition,
    /// The active atomic or final state whose rows list it.
    pub state: $[$|C::$]State,
    /// The id of the state that defines the transition.
    pub source: &'static str,
}

/// What kept a transition from being enabled.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Blocked$[$|<C: Tables>$] {
    /// Its guard answered false.
    Guard {
        /// The transition.
        transition: $[$|C::$]Transition,
        /// Its guard.
        guard: $[$|C::$]Guard,
    },
    /// Its guard held, or it has none, and its quorum was not met.
    Quorum {
        /// The transition.
        transition: $[$|C::$]Transition,
        /// The quorum it requires.
        required: u32,
    },
}

/// Whether a row of `Config::available` could fire now.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict$[$|<C: Tables>$] {
    /// Its guard holds or it has none, and its quorum is met or it has none.
    Holds,
    /// Its guard answered false, or its quorum was not met.
    Blocked(Blocked$[$|<C>$]),
    /// An earlier row of the same state holds and takes every event this row
    /// takes, so this row is never selected from that state; it was not
    /// asked.
    Shadowed,
}

/// A row of `Config::available`: a `Candidate` with what the chart says of
/// it and whether it could fire now.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Available$[$|<C: Tables>$] {
    /// The row.
    pub candidate: Candidate$[$|<C>$],
    /// The names among the descriptors of its event attribute.
    pub events: &'static [&'static str],
    /// Whether a descriptor is `*`.
    pub any: bool,
    /// Its guard.
    pub guard: Option<$[$|C::$]Guard>,
    /// Its quorum.
    pub quorum: Option<u32>,
    /// Whether it could fire now.
    pub verdict: Verdict$[$|<C>$],
}

/// A step in progress, between two microsteps: what `Config::begin` and
/// `Config::resume` return. It holds the configuration after the microstep,
/// that microstep's ordered actions and its record, and, for the next
/// microstep, the internal queue, the count against the bound and the
/// transitions taken so far.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Micro$[$|<C: Tables>$] {
    config: Config$[$|<C>$],
    microstep: Option<Microstep$[$|<C>$]>,
    actions: Vec<ActionRef$[$|<C>$]>,
    outcome: Outcome,
    queue: VecDeque<Name>,
    produced: Vec<Produced>,
    count: usize,
    trace: Vec<usize>,
    limits: Limits$[$|<C>$],
}

#[allow(dead_code)]
impl$[$|<C: Tables>$] Micro$[$|<C>$] {
    /// The configuration after the microstep.
    pub fn config(&self) -> &Config$[$|<C>$] {
        &self.config
    }

    /// The microstep's actions, in order, for the caller to run before it
    /// resumes.
    pub fn actions(&self) -> &[ActionRef$[$|<C>$]] {
        &self.actions
    }

    /// What the microstep did; `None` when `Config::begin` took none,
    /// because the configuration was halted or the event enabled nothing.
    pub fn microstep(&self) -> Option<&Microstep$[$|<C>$]> {
        self.microstep.as_ref()
    }

    /// What the external event did: the outcome of `Config::begin`, carried
    /// through each `Config::resume` of the step.
    pub fn outcome(&self) -> Outcome {
        self.outcome
    }

    /// Record that the caller did not run the action at `index` of `actions`,
    /// or that it failed: the event the engine queued for it is not queued
    /// when the step resumes. An action that queues no event, and an index
    /// past the list, change nothing.
    pub fn skip(&mut self, index: usize) {
        self.produced
            .retain(|p| p.by != By::Action || p.after.checked_sub(1) != Some(index));
    }

    /// Report an event no action raised, such as an error in the `<donedata>`
    /// of a final state: it is queued before the events of the action at
    /// `index` of `actions` and of those after it, and before a
    /// `done.state.<id>` queued at that place. Events reported at one place
    /// keep the order of the calls. An `index` past the list reports the event
    /// after the last action.
    pub fn raise_before(&mut self, index: usize, event: &str) {
        let after = index.min(self.actions.len());
        let at = self
            .produced
            .partition_point(|p| p.after < after || (p.after == after && p.by != By::Engine));
        self.produced.insert(
            at,
            Produced {
                after,
                by: By::Caller,
                event: Name::Owned(event.to_string()),
            },
        );
    }
}

/// What raised an internal event of a microstep.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum By {
    /// The last action before it, whose event the engine queues.
    Action,
    /// The caller, through `Micro::raise_before`.
    Caller,
    /// The engine: `done.state.<id>` and `error.execution`.
    Engine,
}

/// An internal event of a microstep, queued when the step resumes.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Produced {
    /// The number of the microstep's actions before it.
    after: usize,
    /// What raised it.
    by: By,
    /// The event's name.
    event: Name,
}

/// An event the caller's actions raised while it ran a microstep's actions:
/// `event` was raised by the action at index `after` of `Micro::actions`.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Raised {
    /// The index of the action that raised it.
    pub after: usize,
    /// The event's name.
    pub event: String,
}

/// What `Config::step_lean` returns: what `StepResult` holds but the microsteps.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanStepResult$[$|<C: Tables>$] {
    /// The configuration after the macrostep.
    pub config: Config$[$|<C>$],
    /// The actions to run, in order, as `StepResult::actions` lists them.
    pub actions: Vec<ActionRef$[$|<C>$]>,
    /// What the external event did.
    pub outcome: Outcome,
    /// The id of the active top-level final state, when the configuration is
    /// halted.
    pub halted: Option<&'static str>,
}

/// The result of a step: the new configuration, the ordered actions, and
/// what the step did.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StepResult$[$|<C: Tables>$] {
    /// The configuration after the macrostep.
    pub config: Config$[$|<C>$],
    /// The actions to run, in order: exit actions (innermost state first),
    /// each transition's actions, then entry actions (outermost state first),
    /// repeated for every microstep; when a microstep halts the machine, the
    /// exit actions of every state then active, innermost first.
    pub actions: Vec<ActionRef$[$|<C>$]>,
    /// What the external event did.
    pub outcome: Outcome,
    /// The id of the active top-level final state, when the configuration is
    /// halted.
    pub halted: Option<&'static str>,
    /// The microsteps, in order; `Config::initial` records the chart's first
    /// entry as the first, with no transition.
    pub microsteps: Vec<Microstep$[$|<C>$]>,
}

#[allow(dead_code)]
impl$[$|<C: Tables>$] StepResult$[$|<C>$] {
    /// The timers the step starts and cancels, in microstep order: for each microstep, a
    /// cancel for every exited state that defines a delayed transition, then a start for
    /// each delayed transition of every entered state, in the order of `TIMERS`. A state
    /// entered and exited within the step gets neither: its pending start is dropped.
    pub fn timers(&self) -> Vec<TimerRequest$[$|<C>$]> {
        let mut out: Vec<Option<TimerRequest$[$|<C>$]>> = Vec::new();
        let mut pending: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for micro in &self.microsteps {
            for &id in &micro.exited {
                let Some(state) = $[$|C::$]position_of(id) else {
                    continue;
                };
                match pending.remove(&state) {
                    Some(starts) => {
                        for at in starts {
                            out[at] = None;
                        }
                    }
                    None => {
                        if !$[$|C::$]timers_of(state).is_empty() {
                            out.push(Some(TimerRequest::Cancel { state: id }));
                        }
                    }
                }
            }
            for &id in &micro.entered {
                let Some(state) = $[$|C::$]position_of(id) else {
                    continue;
                };
                for &t in $[$|C::$]timers_of(state) {
                    let timer = &$[$|C::$]TIMERS[t];
                    pending.entry(state).or_default().push(out.len());
                    out.push(Some(TimerRequest::Start {
                        state: id,
                        transition: timer.transition,
                        delay: &timer.delay,
                    }));
                }
            }
        }
        out.into_iter().flatten().collect()
    }
}

/// The delay of a delayed transition, as the chart writes it: an ISO 8601 duration's
/// components, its text, and its length when the calendar does not decide it.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Delay {
    /// Years (`nY`).
    pub years: u32,
    /// Months (`nM` before the `T`).
    pub months: u32,
    /// Weeks (`nW`).
    pub weeks: u32,
    /// Days (`nD`).
    pub days: u32,
    /// Hours (`nH`).
    pub hours: u32,
    /// Minutes (`nM` after the `T`).
    pub minutes: u32,
    /// Whole seconds (`nS`).
    pub seconds: u32,
    /// The fraction of the seconds, in nanoseconds.
    pub nanos: u32,
    /// The duration as ISO 8601 text, as the crate writes it.
    pub text: &'static str,
    /// The length as a clock interval, a week taken as 7 days and a day as 24 hours;
    /// `None` when the delay holds years or months, whose length depends on the calendar.
    pub fixed: Option<std::time::Duration>,
}

/// A delayed transition of the chart: the state that defines it, the transition and its
/// delay, after the state's entry.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Timer$[$|<C: Tables>$] {
    /// The id of the state that defines the transition.
    pub state: &'static str,
    /// The transition.
    pub transition: $[$|C::$]Transition,
    /// Its delay.
    pub delay: Delay,
}

/// A timer to start or cancel, for the delayed transitions of the states a step entered
/// and exited (`StepResult::timers`). The module turns no delay into time and bounds none:
/// the caller that schedules the timer turns `delay` into time and bounds what it
/// schedules, and when a timer fires, the caller fires its transition with `Config::fire`.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TimerRequest$[$|<C: Tables>$] {
    /// Start a timer for a delayed transition of a state the step entered.
    Start {
        /// The id of the state that defines the transition.
        state: &'static str,
        /// The delayed transition.
        transition: $[$|C::$]Transition,
        /// The delay after the state's entry, as the chart writes it.
        delay: &'static Delay,
    },
    /// Cancel every timer of a state the step exited.
    Cancel {
        /// The id of the state.
        state: &'static str,
    },
}

/// What a guard is told about the evaluation.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy)]
pub struct Context<'a$[$|, C: Tables$]> {
    /// The event being processed, `None` for an eventless transition.
    pub event: Option<&'a str>,
    /// The configuration the transition is selected in.
    pub config: &'a Config$[$|<C>$],
    /// The transition whose guard or quorum is asked. Two transitions with
    /// one guard text share a `Guard`; this tells them apart.
    pub transition: $[$|C::$]Transition,
    /// The id of the state that defines the transition.
    pub source: &'static str,
    /// The transition's quorum, if it has one: `quorum_of(transition)`.
    pub quorum: Option<u32>,
}

/// Decides guards and quorums. The generated code never evaluates a guard
/// itself, and never counts approvals.
///
/// Both methods are required: a caller that never thought about quorums does
/// not compile, rather than letting every quorum pass. A transition is asked
/// at most once per selection, however many active states inherit it, in
/// the order of the active atomic states in document order and of each
/// one's transitions in priority order, its guard first and then, when the
/// guard holds or it has none, its quorum; no transition after the one that
/// enabled a state is asked for that state.
///
/// An error refuses the step with `StepError::Guard`, which carries it, or
/// counts as a false answer and queues `error.execution` under
/// `Limits::with_guard_errors_as_false`. A caller whose answers cannot fail
/// uses `guard_fn`, whose `Error` is `std::convert::Infallible`: its
/// `StepError::Guard` cannot be built, and a `match error {}` closes it.
#[allow(dead_code)]
pub trait Guards$[$|<C: Tables>$] {
    /// What the caller's evaluation of a guard or a quorum may fail with.
    type Error;

    /// Whether the guard holds.
    fn holds(&self, guard: $[$|C::$]Guard, cx: &Context<'_$[$|, C$]>) -> Result<bool, Self::Error>;

    /// Whether the quorum `required` of `transition` is met; a false answer
    /// blocks the transition.
    fn quorum_met(
        &self,
        transition: $[$|C::$]Transition,
        required: u32,
        cx: &Context<'_$[$|, C$]>,
    ) -> Result<bool, Self::Error>;
}

/// The `Guards` that `guard_fn` builds from two closures that cannot fail.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy)]
pub struct GuardFn<F, Q> {
    $[$|pub(crate) $]guard: F,
    $[$|pub(crate) $]quorum: Q,
}

impl<$[$|C: Tables, $]F, Q> Guards$[$|<C>$] for GuardFn<F, Q>
where
    F: Fn($[$|C::$]Guard, &Context<'_$[$|, C$]>) -> bool,
    Q: Fn($[$|C::$]Transition, u32, &Context<'_$[$|, C$]>) -> bool,
{
    type Error = std::convert::Infallible;

    fn holds(&self, guard: $[$|C::$]Guard, cx: &Context<'_$[$|, C$]>) -> Result<bool, Self::Error> {
        Ok((self.guard)(guard, cx))
    }

    fn quorum_met(
        &self,
        transition: $[$|C::$]Transition,
        required: u32,
        cx: &Context<'_$[$|, C$]>,
    ) -> Result<bool, Self::Error> {
        Ok((self.quorum)(transition, required, cx))
    }
}
"#;

/// `guard_fn`, written as it is in both modes: by `generate` after `ENGINE` in an embedded
/// module, and by a chart module generated in shared mode after its `impl Tables`, where
/// `Guard`, `Transition`, `Context` and `GuardFn` name the chart's own or the engine's
/// types for its `Chart`, so that a caller's closures need no parameter types in either
/// mode. The shared engine holds no `guard_fn`: one generic over the chart could not tell
/// its chart from two closures.
pub(super) const GUARD_FN: &str = r#"
/// Guards answered by two closures that cannot fail: `guard` answers a
/// guard, and `quorum` the quorum a transition requires, an argument of its
/// own, so a caller always states it.
#[allow(dead_code)]
pub fn guard_fn<F, Q>(guard: F, quorum: Q) -> GuardFn<F, Q>
where
    F: Fn(Guard, &Context<'_>) -> bool,
    Q: Fn(Transition, u32, &Context<'_>) -> bool,
{
    GuardFn { guard, quorum }
}
"#;

/// The rest of the engine's template, from the guard of a row to the end of the step,
/// written after `GUARD_FN` in an embedded module and after `ENGINE` in the shared engine.
pub(super) const ENGINE_REST: &str = r#"
/// What `ask` answers for a row: `None` when it may fire, else what blocked it, and
/// whether an error of the caller's `Guards` stands behind that.
type Asked$[$|<C>$] = (Option<Blocked$[$|<C>$]>, bool);

/// Ask the guard of the row `id`, then, when it holds or there is none, its
/// quorum, in `config` for `event`. An error refuses the call as
/// `StepError::Guard`, or when `as_false` (`Limits::guard_errors_as_false`)
/// blocks the row as a false answer would.
fn ask<$[$|C: Tables, $]G: Guards$[$|<C>$]>(
    guards: &G,
    id: usize,
    event: Option<&str>,
    config: &Config$[$|<C>$],
    as_false: bool,
) -> Result<Asked$[$|<C>$], StepError<$[$|C, $]G::Error>> {
    let row = &$[$|C::$]ROWS[id];
    let transition = $[Transition::ALL[id]$|C::transition_at(id)$];
    let cx = Context {
        event,
        config,
        transition,
        source: $[$|C::$]state_id(row.source),
        quorum: $[$|C::$]quorum_of(transition),
    };
    if let Some(guard) = row.guard {
        match guards.holds(guard, &cx) {
            Ok(true) => {}
            Ok(false) => return Ok((Some(Blocked::Guard { transition, guard }), false)),
            Err(_) if as_false => {
                return Ok((Some(Blocked::Guard { transition, guard }), true));
            }
            Err(error) => {
                let guard = Some(guard);
                return Err(StepError::Guard {
                    transition,
                    guard,
                    error,
                });
            }
        }
    }
    if let Some(required) = cx.quorum {
        let blocked = Blocked::Quorum {
            transition,
            required,
        };
        match guards.quorum_met(transition, required, &cx) {
            Ok(true) => {}
            Ok(false) => return Ok((Some(blocked), false)),
            Err(_) if as_false => return Ok((Some(blocked), true)),
            Err(error) => {
                let guard = None;
                return Err(StepError::Guard {
                    transition,
                    guard,
                    error,
                });
            }
        }
    }
    Ok((None, false))
}

/// Whether every event the row `b` takes is taken by the row `a`. An
/// eventless row covers an eventless row and nothing else.
fn covers$[$|<C: Tables>$](a: &Row$[$|<C>$], b: &Row$[$|<C>$]) -> bool {
    let (a_none, b_none) = (a.events.is_empty() && !a.any, b.events.is_empty() && !b.any);
    if a_none || b_none {
        return a_none && b_none;
    }
    let takes = |name: &str| a.any || a.events.iter().any(|&c| descriptor_matches(c, name));
    (a.any || !b.any) && b.events.iter().all(|&name| takes(name))
}

/// The descriptors that take the event `name`: the name itself and each part of it that
/// ends before a `.`, as `descriptor_matches` reads them.
fn names_taking(name: &str) -> impl Iterator<Item = &str> {
    name.match_indices('.')
        .filter_map(move |(i, _)| name.get(..i))
        .chain(std::iter::once(name))
}

/// The rows `Config::available` found to hold for the state it lists, kept for its shadow
/// test: whether one is eventless, whether one takes every event, and each other one under
/// each name among its descriptors. A row that covers another takes each of that one's
/// events, so it is kept under a name that takes each of its descriptors: the test reads only
/// the rows kept under the names that take one descriptor, the one with the fewest such rows,
/// not every row that holds.
#[derive(Default)]
struct Holding {
    eventless: bool,
    any: bool,
    by_name: std::collections::HashMap<&'static str, Vec<usize>>,
}

impl Holding {
    /// Keep the row `id`, which holds.
    fn push$[$|<C: Tables>$](&mut self, id: usize) {
        let Some(row) = $[$|C::$]ROWS.get(id) else {
            return;
        };
        if row.any {
            self.any = true;
        } else if row.events.is_empty() {
            self.eventless = true;
        } else {
            for &name in row.events {
                self.by_name.entry(name).or_default().push(id);
            }
        }
    }

    /// Whether a row kept covers `row`, as `covers` reads it. Only the rows kept under the
    /// names that take the descriptor of `row` with the fewest of them are tested, so a row
    /// that shares its first name with many rows kept, and adds a name none of them takes, is
    /// tested against none.
    fn shadows$[$|<C: Tables>$](&self, row: &Row$[$|<C>$]) -> bool {
        if !row.any && row.events.is_empty() {
            return self.eventless;
        }
        if self.any {
            return true;
        }
        // Only a row that takes every event covers one that does.
        if row.any {
            return false;
        }
        let mut fewest: Option<(usize, &str)> = None;
        for &name in row.events {
            let kept: usize = names_taking(name)
                .map(|n| {
                    note_available_step();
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
                    .inspect(|_| note_available_step())
                    .any(|&h| $[$|C::$]ROWS.get(h).is_some_and(|h| covers$[$|::<C>$](h, row)))
            })
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Atomic,
    Compound,
    Parallel,
    Final,
    ShallowHistory,
    DeepHistory,
}

impl Kind {
    /// The kinds in the order of the tags `kind_tag` returns.
    const ALL: [Kind; 6] = [
        Kind::Atomic,
        Kind::Compound,
        Kind::Parallel,
        Kind::Final,
        Kind::ShallowHistory,
        Kind::DeepHistory,
    ];
}

fn kind$[$|<C: Tables>$](i: usize) -> Kind {
    Kind::ALL[$[$|C::$]kind_tag(i)]
}

/// The domain of a transition without a resolvable target.
$[$|#[doc(hidden)]
pub $]const TARGETLESS: usize = usize::MAX;
/// The domain of a transition whose domain is the chart itself.
$[$|#[doc(hidden)]
pub $]const ROOT: usize = usize::MAX - 1;

/// A transition, stored once in `ROWS`; its position there is its id.
$[$|#[doc(hidden)]
pub $]struct Row$[$|<C: Tables>$] {
    /// The names among the descriptors of its event attribute; with `any`
    /// false, none for an eventless transition.
    $[$|pub(crate) $]events: &'static [&'static str],
    /// Whether a descriptor is `*`, which matches every event.
    $[$|pub(crate) $]any: bool,
    $[$|pub(crate) $]guard: Option<$[$|C::$]Guard>,
    $[$|pub(crate) $]source: usize,
    $[$|pub(crate) $]domain: usize,
    $[$|pub(crate) $]actions: &'static [usize],
    $[$|pub(crate) $]entry: &'static [usize],
}

fn is_history$[$|<C: Tables>$](i: usize) -> bool {
    matches!(kind$[$|::<C>$](i), Kind::ShallowHistory | Kind::DeepHistory)
}

fn real_kids$[$|<C: Tables>$](i: usize) -> impl Iterator<Item = usize> {
    $[$|C::$]kids(i).iter().copied().filter(|&k| !is_history$[$|::<C>$](k))
}

/// The states the history state `h` enters by default when it writes no
/// transition: its parent's default entry. That is a compound parent's
/// initial states, or, when they name a history state, its first child that
/// is not a history state; every region of a parallel parent.
fn parents_default$[$|<C: Tables>$](h: usize) -> Vec<usize> {
    let Some(p) = $[$|C::$]parent(h) else {
        return Vec::new();
    };
    match kind$[$|::<C>$](p) {
        Kind::Parallel => real_kids$[$|::<C>$](p).collect(),
        _ => {
            let initial = $[$|C::$]initial_of(p);
            if initial.iter().any(|&i| is_history$[$|::<C>$](i)) {
                real_kids$[$|::<C>$](p).take(1).collect()
            } else {
                initial.to_vec()
            }
        }
    }
}

/// Whether `d` is a proper descendant of `a`, asked by conflict removal.
fn descends$[$|<C: Tables>$](d: usize, a: usize) -> bool {
    note_conflict_test();
    is_proper_descendant$[$|::<C>$](d, a)
}

/// A conflict test of conflict removal: a hook the generated module leaves
/// empty, which a test that counts the work of a step fills in.
fn note_conflict_test() {}

/// A row that selection reads: a hook like `note_conflict_test`.
fn note_row() {}

/// A state visited, or an ancestor stepped over, by `effective_domain`: a hook like
/// `note_conflict_test`.
fn note_domain_step() {}

/// A state an exit set, a history record or a final-state test reads: a hook like
/// `note_conflict_test`.
fn note_exit_step() {}

/// A verdict `Config::available` reads among those it has asked, or an earlier row that
/// holds which its shadow test reads: a hook like `note_conflict_test`.
fn note_available_step() {}

/// An id `Config::is_active` reads to answer whether a state is active: a hook like
/// `note_conflict_test`.
fn note_active_read() {}

/// The records of the history states: each one's position with the positions it recorded.
type History = BTreeMap<usize, BTreeSet<usize>>;

/// The name of an internal event: the chart's own text for a `<raise>` and a
/// `done.state.<id>`, which is not copied, or a name the caller passed.
type Name = std::borrow::Cow<'static, str>;

/// What one selection marked of a row: the number of the selection that asked its guard and
/// quorum, with the answer, and of the one that took it.
#[derive(Debug, Clone, Copy, Default)]
struct Mark {
    asked: u32,
    holds: bool,
    taken: u32,
}

/// The marks of the selections on one thread, one slot per row: a selection is numbered
/// from one, and a slot marked by an earlier selection, or never, reads as unmarked, so
/// nothing is cleared between selections and the table is grown once to the most rows of
/// a chart stepped on the thread. When the numbers wrap, every slot is cleared.
#[derive(Debug, Default)]
struct Marks {
    selection: u32,
    slots: Vec<Mark>,
}

impl Marks {
    /// Begin a selection over a chart of `rows` rows.
    fn begin(&mut self, rows: usize) {
        if self.slots.len() < rows {
            self.slots.resize(rows, Mark::default());
        }
        self.selection = self.selection.wrapping_add(1);
        if self.selection == 0 {
            self.slots.fill(Mark::default());
            self.selection = 1;
        }
    }

    /// The answer this selection was given for the row `id`, if it asked.
    fn asked(&self, id: usize) -> Option<bool> {
        let mark = self.slots.get(id)?;
        (mark.asked == self.selection).then_some(mark.holds)
    }

    /// Keep the answer `holds` for the row `id`.
    fn ask(&mut self, id: usize, holds: bool) {
        if let Some(mark) = self.slots.get_mut(id) {
            mark.asked = self.selection;
            mark.holds = holds;
        }
    }

    /// Mark the row `id` taken; false when this selection took it already.
    fn take(&mut self, id: usize) -> bool {
        match self.slots.get_mut(id) {
            Some(mark) if mark.taken == self.selection => false,
            Some(mark) => {
                mark.taken = self.selection;
                true
            }
            None => true,
        }
    }
}

thread_local! {
    /// The marks of the selections on this thread, which every call on it reuses.
    static MARKS: std::cell::RefCell<Marks> =
        const { std::cell::RefCell::new(Marks { selection: 0, slots: Vec::new() }) };
}

/// A row selected, with the domain its microstep exits from and enters below: `TARGETLESS`
/// when it exits nothing, `ROOT` for the chart, else the position of the domain's state.
#[derive(Debug, Clone, Copy)]
struct Cand {
    row: usize,
    domain: usize,
}

/// What one history state of a list stands for, as `substitute` meets it.
enum Taken<'h> {
    /// A state that is not a history state, which stands for itself.
    State(usize),
    /// The states the record of a history state holds, in document order.
    Record(&'h BTreeSet<usize>),
    /// A history state that holds no record and takes its written default, with the
    /// actions of that default. Its targets are replaced in turn.
    Default(usize, &'static [usize]),
}

/// Section 3.13's replacement of the history states of `list`: each stands for the
/// states its record in `history` holds, or, when it holds none, for its default, the
/// targets it writes or else its parent's default entry, each of those replaced in turn.
/// `take` is told each state, record and default taken, in the order of the list. The
/// entry and the effective domain share it, each with the records it reads: the entry
/// those after the microstep's exits, the domain those before. Each history state is
/// replaced once per call, on an explicit worklist, so a default that names a history
/// state already replaced adds nothing, and a cycle of defaults ends.
fn substitute$[$|<C: Tables>$](history: &History, list: &[usize], take: &mut dyn FnMut(Taken<'_>)) {
    let mut replaced = BTreeSet::new();
    let mut work: Vec<usize> = list.iter().rev().copied().collect();
    while let Some(s) = work.pop() {
        note_domain_step();
        if !is_history$[$|::<C>$](s) {
            take(Taken::State(s));
            continue;
        }
        if !replaced.insert(s) {
            continue;
        }
        if let Some(record) = history.get(&s).filter(|r| !r.is_empty()) {
            take(Taken::Record(record));
            continue;
        }
        match $[$|C::$]history_default(s) {
            Some((targets, actions)) => {
                take(Taken::Default(s, actions));
                work.extend(targets.iter().rev().copied());
            }
            None => work.extend(parents_default$[$|::<C>$](s).into_iter().rev()),
        }
    }
}

/// The first and the last, in document order, of the states that `substitute` gives for
/// `targets`, `None` when it gives none. A record is a set in document order, so it gives
/// its first and its last state in one read each, whatever its size.
fn effective_span$[$|<C: Tables>$](history: &History, targets: &[usize]) -> Option<(usize, usize)> {
    let mut span: Option<(usize, usize)> = None;
    let mut widen = |first: usize, last: usize| {
        span = Some(span.map_or((first, last), |(a, b)| (a.min(first), b.max(last))));
    };
    substitute$[$|::<C>$](history, targets, &mut |taken| match taken {
        Taken::State(s) => widen(s, s),
        Taken::Record(record) => {
            if let (Some(&first), Some(&last)) = (record.first(), record.last()) {
                widen(first, last);
            }
        }
        Taken::Default(..) => {}
    });
    span
}

/// The domain the row `id` exits from and enters below, from the records in `history`
/// as they are before its exits. A row into a history state from inside that state's
/// parent (`through(id)` names its targets) has Appendix D's getTransitionDomain over its
/// effective targets: when it is internal, its source a compound state, and every
/// effective target a proper descendant of the source, the source; else the nearest
/// compound proper ancestor of the source that holds every effective target, the search
/// ending at the row's written domain, `ROWS[id].domain`, which it gives when no state
/// below qualifies, as it does when no effective target remains. Every other row has its
/// written domain.
fn effective_domain$[$|<C: Tables>$](history: &History, id: usize) -> usize {
    let row = &$[$|C::$]ROWS[id];
    let targets = $[$|C::$]through(id);
    if targets.is_empty() {
        return row.domain;
    }
    let Some((first, last)) = effective_span$[$|::<C>$](history, targets) else {
        return row.domain;
    };
    // A subtree is a range of positions, so a state that holds the first and the last
    // effective target holds them all.
$[    let holds_all = |a: usize| is_proper_descendant(first, a) && is_proper_descendant(last, a);
    if internal_row(id) && kind(row.source) == Kind::Compound && holds_all(row.source) {
$|    let holds_all =
        |a: usize| is_proper_descendant::<C>(first, a) && is_proper_descendant::<C>(last, a);
    if C::internal_row(id) && kind::<C>(row.source) == Kind::Compound && holds_all(row.source) {
$]        return row.source;
    }
    let mut cur = $[$|C::$]parent(row.source);
    while let Some(a) = cur {
        note_domain_step();
        if a == row.domain || (kind$[$|::<C>$](a) == Kind::Compound && holds_all(a)) {
            return a;
        }
        cur = $[$|C::$]parent(a);
    }
    ROOT
}

/// The positions of the proper descendants of the state at `s`: those after it and before
/// the end of its subtree, one run, since a chart's states are numbered in document order.
/// Empty for a position out of range.
fn below$[$|<C: Tables>$](s: usize) -> std::ops::Range<usize> {
    let end = $[$|C::$]END.get(s).copied().unwrap_or(0);
    s + 1..end.max(s + 1)
}

/// The positions a selection for `event` (`None` for eventless rows) reads the active states
/// at: none when no state has a row that takes the event, the subtree of the one state that
/// has, or every position. A row that takes the event is read only from its state or an
/// active state below it. The lists are found by a lookup per name that takes the event
/// (`names_taking`), and each is read up to its second state, which differs from its first,
/// so the work is linear in the name, not in the chart.
fn takers$[$|<C: Tables>$](event: Option<&str>) -> std::ops::Range<usize> {
    let mut one: Option<usize> = None;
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
        None => read($[$|C::$]EVENTLESS_TAKERS),
        Some(name) => {
            read($[$|C::$]ANY_TAKERS);
            for taking in names_taking(name) {
                read($[$|C::$]takers_of(taking));
            }
        }
    }
    match (one, many) {
        (_, true) => 0..usize::MAX,
        (Some(s), false) => s..below$[$|::<C>$](s).end,
        (None, false) => 0..0,
    }
}

/// Whether `d` is a proper descendant of `a`: whether it lies after `a` and before the end
/// of `a`'s subtree, one comparison of positions, since a chart's states are numbered in
/// document order. False for a position out of range.
fn is_proper_descendant$[$|<C: Tables>$](d: usize, a: usize) -> bool {
    a < d && $[$|C::$]END.get(a).is_some_and(|&end| d < end)
}

/// Whether the descriptor `prefix` matches the event `name`: itself and
/// every name that continues it after a `.`.
$[$|#[doc(hidden)]
pub $]fn descriptor_matches(prefix: &str, name: &str) -> bool {
    name.strip_prefix(prefix)
        .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// Why a set of state ids is no configuration of the chart.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConfigError {
    /// No state is active.
    Empty,
    /// An id no state of the chart has.
    UnknownState {
        /// The id.
        id: String,
    },
    /// A history state named as active; no history state is ever active.
    HistoryActive {
        /// The history state.
        state: &'static str,
    },
    /// An active state whose parent is not active.
    ParentNotActive {
        /// The state.
        state: &'static str,
        /// Its parent.
        parent: &'static str,
    },
    /// An active compound state, or the chart, `""`, with no active child.
    NoActiveChild {
        /// The compound state.
        state: &'static str,
    },
    /// An active compound state, or the chart, `""`, with two active
    /// children.
    TwoActiveChildren {
        /// The compound state.
        state: &'static str,
        /// The first active child.
        first: &'static str,
        /// The second.
        second: &'static str,
    },
    /// An active parallel state with a region that is not active.
    MissingRegion {
        /// The parallel state.
        state: &'static str,
        /// The region.
        region: &'static str,
    },
    /// A target of a transition with another target below it, each history state replaced by
    /// its record or its default. Only `StepError::IllegalEntry` holds it.
    TargetBelow {
        /// The upper target.
        state: &'static str,
        /// The target below it.
        below: &'static str,
    },
    /// A history record keyed by a state that is no history state.
    NotHistory {
        /// The state.
        state: &'static str,
    },
    /// A recorded state that the history state cannot record: not a child
    /// of its parent (shallow), or not an atomic descendant of it (deep).
    RecordOutside {
        /// The history state.
        history: &'static str,
        /// The recorded state.
        state: &'static str,
    },
    /// Records no run leaves: history states of one parent recorded from
    /// different configurations or only in part, a record of no legal
    /// configuration below its parent, or a record below an inactive parent
    /// that records nothing or a configuration the inner record does not
    /// agree with.
    RecordsDisagree {
        /// The history state whose record disagrees.
        history: &'static str,
        /// The history state it disagrees with: a sibling, the history state
        /// of the parent above, or itself for a record of no configuration.
        other: &'static str,
    },
$+[    /// A snapshot of another chart, or one written under another version of the
    /// fingerprint's procedure than `FINGERPRINT_VERSION`, whose fingerprint may be this
    /// module's, given to `Config::restore`.
    SnapshotMismatch {
        /// The fingerprint of this module's chart, `FINGERPRINT`.
        expected: &'static str,
        /// The fingerprint the snapshot holds.
        found: String,
        /// The version of the fingerprint's procedure the snapshot holds.
        version: u8,
    },
$]}

impl std::fmt::Display for ConfigError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ConfigError::Empty => f.write_str("no state is active"),
            ConfigError::UnknownState { id } => write!(f, "no state has the id {id:?}"),
            ConfigError::HistoryActive { state } => {
                write!(f, "the history state '{state}' is active")
            }
            ConfigError::ParentNotActive { state, parent } => {
                write!(f, "'{state}' is active and its parent '{parent}' is not")
            }
            ConfigError::NoActiveChild { state } => {
                write!(f, "'{state}' is active with no active child")
            }
            ConfigError::TwoActiveChildren {
                state,
                first,
                second,
            } => {
                let both = format!("'{first}' and '{second}'");
                write!(f, "'{state}' has two active children, {both}")
            }
            ConfigError::MissingRegion { state, region } => {
                write!(f, "'{state}' is active and its region '{region}' is not")
            }
            ConfigError::TargetBelow { state, below } => {
                write!(f, "the targets hold '{state}' and '{below}' below it")
            }
            ConfigError::NotHistory { state } => {
                write!(f, "'{state}' holds a record and is no history state")
            }
            ConfigError::RecordOutside { history, state } => {
                write!(f, "'{history}' cannot record '{state}'")
            }
            ConfigError::RecordsDisagree { history, other } => {
                write!(f, "the records of '{history}' and '{other}' are no run's")
            }
$+[            ConfigError::SnapshotMismatch {
                expected,
                found,
                version,
            } => {
                write!(
                    f,
                    "the snapshot is of the chart {found} under fingerprint version"
                )?;
                write!(f, " {version}, not of this module's chart {expected}")
            }
$]        }
    }
}

impl std::error::Error for ConfigError {}

/// The position of the state with the id `id`, or its refusal.
fn position$[$|<C: Tables>$](id: &str) -> Result<usize, ConfigError> {
    $[$|C::$]position_of(id).ok_or_else(|| ConfigError::UnknownState { id: id.to_string() })
}

/// The one active child of the state at `of`, `ROOT` for the chart: a
/// state that is not a history state.
$[fn active_child(active: &BTreeSet<usize>, of: usize) -> Result<usize, ConfigError> {
$|#[doc(hidden)]
pub fn active_child<C>(active: &BTreeSet<usize>, of: usize) -> Result<usize, ConfigError>
where
    C: Tables,
{
$]    let up = if of == ROOT { None } else { Some(of) };
    let name = up.map_or("", $[$|C::$]state_id);
    let mut found = None;
    // A state's children by its table, the chart's by the active states.
    let children: Vec<usize> = match up {
        Some(p) => $[$|C::$]kids(p)
            .iter()
            .copied()
            .filter(|k| active.contains(k))
            .collect(),
        None => active
            .iter()
            .copied()
            .filter(|&i| $[$|C::$]parent(i).is_none())
            .collect(),
    };
    for i in children.into_iter().filter(|&i| !is_history$[$|::<C>$](i)) {
        if let Some(first) = found {
            let (first, second) = ($[$|C::$]state_id(first), $[$|C::$]state_id(i));
            return Err(ConfigError::TwoActiveChildren {
                state: name,
                first,
                second,
            });
        }
        found = Some(i);
    }
    found.ok_or(ConfigError::NoActiveChild { state: name })
}

/// Whether `active` and `history` form a configuration of the chart: some
/// state active, no history state among them, every parent of an active
/// state active, one active child for the chart and for each active
/// compound state, every region of an active parallel state active, and
/// each record kept by a history state of what it can record.
fn check$[$|<C: Tables>$](
    active: &BTreeSet<usize>,
    history: &BTreeMap<usize, BTreeSet<usize>>,
) -> Result<(), ConfigError> {
    if active.is_empty() {
        return Err(ConfigError::Empty);
    }
    active_child$[$|::<C>$](active, ROOT)?;
    for &s in active {
        if is_history$[$|::<C>$](s) {
$[            return Err(ConfigError::HistoryActive { state: state_id(s) });
$|            return Err(ConfigError::HistoryActive {
                state: C::state_id(s),
            });
$]        }
        if let Some(p) = $[$|C::$]parent(s).filter(|p| !active.contains(p)) {
            let (state, parent) = ($[$|C::$]state_id(s), $[$|C::$]state_id(p));
            return Err(ConfigError::ParentNotActive { state, parent });
        }
        match kind$[$|::<C>$](s) {
            Kind::Compound => {
                active_child$[$|::<C>$](active, s)?;
            }
            Kind::Parallel => {
                if let Some(r) = real_kids$[$|::<C>$](s).find(|r| !active.contains(r)) {
                    let (state, region) = ($[$|C::$]state_id(s), $[$|C::$]state_id(r));
                    return Err(ConfigError::MissingRegion { state, region });
                }
            }
            _ => {}
        }
    }
    for (&h, recorded) in history {
        let deep = match kind$[$|::<C>$](h) {
            Kind::DeepHistory => true,
            Kind::ShallowHistory => false,
$[            _ => return Err(ConfigError::NotHistory { state: state_id(h) }),
$|            _ => {
                return Err(ConfigError::NotHistory {
                    state: C::state_id(h),
                });
            }
$]        };
        let Some(p) = $[$|C::$]parent(h) else {
$[            return Err(ConfigError::NotHistory { state: state_id(h) });
$|            return Err(ConfigError::NotHistory {
                state: C::state_id(h),
            });
$]        };
        for &r in recorded {
            let fits = if deep {
$[                is_proper_descendant(r, p) && real_kids(r).next().is_none() && !is_history(r)
$|                is_proper_descendant::<C>(r, p)
                    && real_kids::<C>(r).next().is_none()
                    && !is_history::<C>(r)
$]            } else {
                $[$|C::$]parent(r) == Some(p) && !is_history$[$|::<C>$](r)
            };
            if !fits {
                let (history, state) = ($[$|C::$]state_id(h), $[$|C::$]state_id(r));
                return Err(ConfigError::RecordOutside { history, state });
            }
        }
    }
    records_agree$[$|::<C>$](active, history).map_err(|(h, o)| {
        let (history, other) = ($[$|C::$]state_id(h), $[$|C::$]state_id(o));
        ConfigError::RecordsDisagree { history, other }
    })
}

/// The history children of the state `p`.
fn histories_of$[$|<C: Tables>$](p: usize) -> Vec<usize> {
$[    kids(p).iter().copied().filter(|&k| is_history(k)).collect()
$|    C::kids(p)
        .iter()
        .copied()
        .filter(|&k| is_history::<C>(k))
        .collect()
$]}

/// Whether the records are records some run leaves: every history child of a parent
/// recorded from one legal configuration of the parent's subtree, or none; and below a
/// parent that is not active, a parent whose history children record nothing when the outer
/// one records nothing, and the part of the outer configuration below it when that holds
/// it. An empty record counts as none. Shallow records show only the children they name,
/// so below such a parent the configuration is read no further than whether it holds the
/// child toward the inner parent. Else the history state whose record disagrees and the one
/// it disagrees with.
$[fn records_agree(active: &BTreeSet<usize>, history: &History) -> Result<(), (usize, usize)> {
$|fn records_agree<C: Tables>(
    active: &BTreeSet<usize>,
    history: &History,
) -> Result<(), (usize, usize)> {
$]    let recorded = |h: usize| history.get(&h).is_some_and(|r| !r.is_empty());
    // The first history child of each state the walks pass, each state's
    // children read once whatever number of walks pass it.
    let mut firsts: BTreeMap<usize, Option<usize>> = BTreeMap::new();
    let mut first_history = |p: usize| -> Option<usize> {
        *firsts
            .entry(p)
            .or_insert_with(|| $[kids(p)$|C::kids(p)$].iter().copied().find(|&k| is_history$[$|::<C>$](k)))
    };
    let mut taken: BTreeMap<usize, (BTreeSet<usize>, bool)> = BTreeMap::new();
    for &h in history.keys() {
        let Some(p) = $[$|C::$]parent(h) else {
            continue;
        };
        if !taken.contains_key(&p) && recorded(h) {
            taken.insert(p, taken_by$[$|::<C>$](p, history)?);
        }
    }
    for &q in taken.keys() {
        let inner = first_history(q).unwrap_or(q);
        let (mut child, mut cur) = (q, $[$|C::$]parent(q));
        while let Some(a) = cur {
            if active.contains(&a) {
                break;
            }
            cur = $[$|C::$]parent(a);
            let Some(outer) = first_history(a) else {
                child = a;
                continue;
            };
            match taken.get(&a) {
                None => return Err((inner, outer)),
                Some((states, true)) => {
                    if states.contains(&q) && !agrees_below$[$|::<C>$](q, states, history) {
                        return Err((inner, outer));
                    }
                    break;
                }
                Some((states, false)) if !states.contains(&child) => break,
                Some(_) => child = a,
            }
        }
    }
    for (&a, (states, whole)) in &taken {
        if active.contains(&a) || !*whole {
            continue;
        }
        for &x in states.iter().filter(|&&x| x != a) {
            let first = first_history(x);
            if let Some(h) = first.filter(|&h| !recorded(h)) {
                let outer = first_history(a).unwrap_or(a);
                return Err((h, outer));
            }
        }
    }
    Ok(())
}

/// The configuration below the state `p` that the records of its history children show,
/// with whether a deep record shows all of it; or the first history child whose record
/// disagrees, with the one it disagrees with.
$[fn taken_by(p: usize, history: &History) -> Result<(BTreeSet<usize>, bool), (usize, usize)> {
$|fn taken_by<C: Tables>(
    p: usize,
    history: &History,
) -> Result<(BTreeSet<usize>, bool), (usize, usize)> {
$]    let mut shallow: Option<(usize, &BTreeSet<usize>)> = None;
    let mut deep: Option<(usize, &BTreeSet<usize>)> = None;
    let children = histories_of$[$|::<C>$](p);
    let recorded = |h: &usize| history.get(h).is_some_and(|r| !r.is_empty());
    let other = children.iter().copied().find(recorded).unwrap_or(p);
    for &h in &children {
        let Some(record) = history.get(&h).filter(|r| !r.is_empty()) else {
            return Err((h, other));
        };
        let slot = if kind$[$|::<C>$](h) == Kind::DeepHistory {
            &mut deep
        } else {
            &mut shallow
        };
        match slot {
            Some((other, seen)) if *seen != record => return Err((h, *other)),
            Some(_) => {}
            None => *slot = Some((h, record)),
        }
    }
    if let Some((h, record)) = shallow {
        let one = match kind$[$|::<C>$](p) {
            Kind::Parallel => record.iter().copied().eq(real_kids$[$|::<C>$](p)),
            _ => record.len() == 1,
        };
        if !one {
            return Err((h, h));
        }
    }
    let Some((h, record)) = deep else {
        return Ok((shallow.map(|(_, r)| r.clone()).unwrap_or_default(), false));
    };
    let mut states = BTreeSet::from([p]);
    for &r in record {
        let mut cur = Some(r);
        while let Some(a) = cur {
            if !states.insert(a) {
                break;
            }
            cur = $[$|C::$]parent(a);
        }
    }
    let mut held: BTreeMap<usize, usize> = BTreeMap::new();
    for &x in states.iter().filter(|&&x| x != p) {
        if let Some(up) = $[$|C::$]parent(x) {
            *held.entry(up).or_default() += 1;
        }
    }
    for &x in &states {
        let count = held.get(&x).copied().unwrap_or(0);
        let legal = match kind$[$|::<C>$](x) {
            Kind::Compound => count == 1,
            Kind::Parallel => count == real_kids$[$|::<C>$](x).count(),
            _ => true,
        };
        if !legal {
            return Err((h, h));
        }
    }
    if let Some((shallow, record)) = shallow {
        let children = states.iter().filter(|&&x| $[$|C::$]parent(x) == Some(p));
        if !children.eq(record.iter()) {
            return Err((shallow, h));
        }
    }
    Ok((states, true))
}

/// Whether the records of the history children of the state `q` are the part below `q` of
/// the configuration `states`, which holds `q`: a shallow record its children there, a deep
/// one its atomic states there.
fn agrees_below$[$|<C: Tables>$](q: usize, states: &BTreeSet<usize>, history: &History) -> bool {
    let below: Vec<usize> = states
        .range(q + 1..)
        .take_while(|&&x| is_proper_descendant$[$|::<C>$](x, q))
        .copied()
        .collect();
    histories_of$[$|::<C>$](q).into_iter().all(|h| {
        let deep = kind$[$|::<C>$](h) == Kind::DeepHistory;
        let expected: BTreeSet<usize> = below
            .iter()
            .copied()
            .filter(|&x| {
                if deep {
                    real_kids$[$|::<C>$](x).next().is_none()
                } else {
                    $[$|C::$]parent(x) == Some(q)
                }
            })
            .collect();
        history.get(&h) == Some(&expected)
    })
}

/// The active states and the recorded history of the chart.
#[allow(dead_code)]
#[derive($[Debug, $|$]Clone, PartialEq, Eq)]
pub struct Config$[$|<C: Tables>$] {
    $[$|pub(crate) $]active: BTreeSet<usize>,
    $[$|pub(crate) $]history: BTreeMap<usize, BTreeSet<usize>>,
$[$|    chart: PhantomData<C>,
$]}
$[$|
// Printed as the embedded engine's `Config` is, without the chart.
impl<C: Tables> std::fmt::Debug for Config<C> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Config")
            .field("active", &self.active)
            .field("history", &self.history)
            .finish()
    }
}
$]
#[allow(dead_code)]
impl$[$|<C: Tables>$] Config$[$|<C>$] {
$[$|    /// The configuration of these sets, unchecked.
    pub(crate) fn from_sets(
        active: BTreeSet<usize>,
        history: BTreeMap<usize, BTreeSet<usize>>,
    ) -> Self {
        Config {
            active,
            history,
            chart: PhantomData,
        }
    }

$]    /// The configuration of the active states with the ids `active` and the
    /// records `history_ids`, each a history state's id with the ids it
    /// recorded, or what makes them no configuration of the chart. A
    /// configuration is kept as ids, never as positions, which an edit of
    /// the chart moves.
    pub fn from_ids(
        active: &[&str],
        history_ids: &[(&str, &[&str])],
    ) -> Result<Config$[$|<C>$], ConfigError> {
        let active = active
            .iter()
            .map(|id| position$[$|::<C>$](id))
            .collect::<Result<BTreeSet<usize>, _>>()?;
        let mut history = BTreeMap::new();
        for &(h, recorded) in history_ids {
            let recorded = recorded
                .iter()
                .map(|id| position$[$|::<C>$](id))
                .collect::<Result<BTreeSet<usize>, _>>()?;
            history.insert(position$[$|::<C>$](h)?, recorded);
        }
        check$[$|::<C>$](&active, &history)?;
        Ok(Config$[ { $|::from_sets($]active, history$[ }$|)$])
    }

    /// The configuration whose leaves are `leaves`, their ancestors added,
    /// with nothing recorded, or what makes it no configuration.
    pub fn from_leaves(leaves: &[$[$|C::$]State]) -> Result<Config$[$|<C>$], ConfigError> {
        let mut active = BTreeSet::new();
        for leaf in leaves {
            let mut cur = Some($[leaf.index()$|C::state_index(*leaf)$]);
            while let Some(i) = cur {
                if !active.insert(i) {
                    break;
                }
                cur = $[$|C::$]parent(i);
            }
        }
        let history = BTreeMap::new();
        check$[$|::<C>$](&active, &history)?;
        Ok(Config$[ { $|::from_sets($]active, history$[ }$|)$])
    }

    /// Whether the state `node` is active.
    pub fn contains(&self, node: $[$|C::$]Node) -> bool {
        self.active.contains(&$[node.index()$|C::node_index(node)$])
    }

    /// Ids of the active states in document order, ancestors included.
    pub fn active_ids(&self) -> Vec<&'static str> {
        self.active.iter().map(|&i| $[$|C::$]state_id(i)).collect()
    }

    /// Whether the state with this id is active: the id's position, found in the table of
    /// ids, read among the active positions, so that a guard that asks costs a lookup and a
    /// probe, not a comparison with each active id.
    pub fn is_active(&self, id: &str) -> bool {
        note_active_read();
        $[$|C::$]position_of(id).is_some_and(|i| self.active.contains(&i))
    }

    /// The recorded history: each history state's id with the ids it recorded,
    /// in document order.
    pub fn history_ids(&self) -> Vec<(&'static str, Vec<&'static str>)> {
        self.history
            .iter()
$[            .map(|(&h, rec)| (state_id(h), rec.iter().map(|&i| state_id(i)).collect()))
$|            .map(|(&h, rec)| {
                (
                    C::state_id(h),
                    rec.iter().map(|&i| C::state_id(i)).collect(),
                )
            })
$]            .collect()
    }

    /// The active atomic and final states.
    pub fn leaves(&self) -> Vec<$[$|C::$]State> {
        let mut leaves = Vec::new();
        let mut read = self.active.iter().copied().peekable();
        while let Some(i) = read.next() {
            let end = below$[$|::<C>$](i).end;
            if !matches!(read.peek(), Some(&next) if next < end) {
                leaves.extend($[State::from_index(i)$|C::state_from_index(i)$]);
            }
        }
        leaves
    }

    /// Whether a top-level final state is active, which halts the machine.
    pub fn is_halted(&self) -> bool {
        self.active
            .first()
            .is_some_and(|&i| $[$|C::$]parent(i).is_none() && kind$[$|::<C>$](i) == Kind::Final)
    }

    /// Enter the chart's initial states, a history state among them or
    /// below them replaced by its default, and run eventless transitions to
    /// a fixpoint, within the default `Limits`.
    pub fn initial<G: Guards$[$|<C>$]>(guards: &G) -> Result<StepResult$[$|<C>$], StepError<$[$|C, $]G::Error>> {
        Config::initial_with(guards, &Limits::default())
    }

    /// `initial` within `limits`.
    pub fn initial_with<G: Guards$[$|<C>$]>(
        guards: &G,
$[        limits: &Limits,
    ) -> Result<StepResult, StepError<G::Error>> {
        let empty = Config {
            active: BTreeSet::new(),
            history: BTreeMap::new(),
        };
$|        limits: &Limits<C>,
    ) -> Result<StepResult<C>, StepError<C, G::Error>> {
        let empty = Config::from_sets(BTreeSet::new(), BTreeMap::new());
$]        let mut run = Run::new(guards, &empty, limits);
        run.first_entry()?;
        run.settle()?;
        Ok(run.finish(Outcome::Taken))
    }

    /// The chart's first entry alone, within the default `Limits`: what `initial` takes
    /// first, before the eventless transitions and internal events that follow, which
    /// `resume` takes one at a time. The returned `Micro` holds the first configuration
    /// and the entry's ordered actions, an action `needs_content` marks among them, for
    /// the caller to run before it resumes. It is the one way to start a chart whose first
    /// entry runs content that raises below an `<if>` or a `<foreach>`.
    pub fn begin_initial<G: Guards$[$|<C>$]>(guards: &G) -> Result<Micro$[$|<C>$], StepError<$[$|C, $]G::Error>> {
        Config::begin_initial_with(guards, &Limits::default())
    }

    /// `begin_initial` within `limits`, which the `resume`s keep.
    pub fn begin_initial_with<G: Guards$[$|<C>$]>(
        guards: &G,
$[        limits: &Limits,
    ) -> Result<Micro, StepError<G::Error>> {
        let empty = Config {
            active: BTreeSet::new(),
            history: BTreeMap::new(),
        };
$|        limits: &Limits<C>,
    ) -> Result<Micro<C>, StepError<C, G::Error>> {
        let empty = Config::from_sets(BTreeSet::new(), BTreeMap::new());
$]        let mut run = Run::new(guards, &empty, limits);
        run.hands_content = true;
        run.first_entry()?;
        Ok(run.into_micro(Outcome::Taken))
    }

    /// One macrostep for one event of the chart's vocabulary, within the
    /// default `Limits`.
$[    pub fn step<G>(&self, event: Event, guards: &G) -> Result<StepResult, StepError<G::Error>>
$|    pub fn step<G>(
        &self,
        event: C::Event,
        guards: &G,
    ) -> Result<StepResult<C>, StepError<C, G::Error>>
$]    where
        G: Guards$[$|<C>$],
    {
        self.step_with($[event.name()$|C::event_name(event)$], guards, &Limits::default())
    }

    /// `step` without the record of each microstep: the configuration, the actions, the
    /// outcome and the halted state, each as `step` gives them. A caller that reads no
    /// `Microstep` and asks no `StepResult::timers` takes it, so that no microstep writes
    /// out the ids of the states it exits and enters.
    pub fn step_lean<G>(
        &self,
        event: $[$|C::$]Event,
        guards: &G,
    ) -> Result<LeanStepResult$[$|<C>$], StepError<$[$|C, $]G::Error>>
    where
        G: Guards$[$|<C>$],
    {
        let name = $[event.name()$|C::event_name(event)$];
        let mut run = Run::new(guards, self, &Limits::default());
        run.records = false;
        if run.halted() {
            return Ok(run.finish_lean(Outcome::Halted));
        }
        let (cands, _) = run.select(Some(name))?;
        let outcome = if cands.is_empty() {
            Outcome::NoTransition
        } else {
            run.microstep(&cands, Some(name))?;
            Outcome::Taken
        };
        run.settle()?;
        Ok(run.finish_lean(outcome))
    }

    /// One macrostep for an event given by name, matched against transition
    /// descriptors: equal, a dot-delimited prefix, or `*`; within the default
    /// `Limits`.
    pub fn step_named<G: Guards$[$|<C>$]>(
        &self,
        name: &str,
        guards: &G,
    ) -> Result<StepResult$[$|<C>$], StepError<$[$|C, $]G::Error>> {
        self.step_with(name, guards, &Limits::default())
    }

    /// Every transition of every active atomic and final state, in document
    /// order of the states and, for each, in priority order: its own, then
    /// each ancestor's. A transition inherited by several of those states is
    /// listed once for each. No guard is asked.
    pub fn candidates(&self) -> Vec<Candidate$[$|<C>$]> {
        let mut out = Vec::new();
        for &a in &self.active {
            if $[$|C::$]kids(a).iter().any(|k| self.active.contains(k)) {
                continue;
            }
            let Some(state) = $[State::from_index(a)$|C::state_from_index(a)$] else {
                continue;
            };
            for &id in $[$|C::$]rows(state) {
                out.push(Candidate {
                    transition: $[Transition::ALL[id]$|C::transition_at(id)$],
                    state,
                    source: $[$|C::$]state_id($[$|C::$]ROWS[id].source),
                });
            }
        }
        out
    }

    /// The rows of `candidates`, each with what the chart says of it and its
    /// `Verdict`. The guard and the quorum of each row are asked at most
    /// once, with no event in the context; a row that an earlier row of the
    /// same state shadows is not asked for that state. The verdicts asked are
    /// kept in a table indexed by row, one slot for each row of the chart, so
    /// that the verdict of a row listed again, an ancestor's row inherited by
    /// many states, is found by reading one slot. A row is tested for shadowing
    /// only against the earlier rows that hold and are kept under a name that
    /// takes one of its descriptors, the one with the fewest such rows, so that
    /// a state of many rows on events of their own, or of rows that share a
    /// first name and each add one of their own, is listed in time linear in
    /// its rows. An error of the caller's
    /// `Guards` refuses the call as `StepError::Guard`; `available_with` takes
    /// the mode of `Limits`.
    pub fn available<G>(&self, guards: &G) -> Result<Vec<Available$[$|<C>$]>, StepError<$[$|C, $]G::Error>>
    where
        G: Guards$[$|<C>$],
    {
        self.available_with(guards, &Limits::default())
    }

    /// `available` in the mode of `limits`: under `Limits::guard_errors_as_false` a row
    /// whose guard or quorum answers with an error is listed as blocked by it, as a false
    /// answer is, and nothing is queued. No microstep is taken, so the bounds of `limits`
    /// do not apply.
    pub fn available_with<G>(
        &self,
        guards: &G,
        limits: &Limits$[$|<C>$],
    ) -> Result<Vec<Available$[$|<C>$]>, StepError<$[$|C, $]G::Error>>
    where
        G: Guards$[$|<C>$],
    {
        let as_false = limits.guard_errors_as_false;
        let mut asked: Vec<Option<Verdict$[$|<C>$]>> = Vec::new();
        asked.resize_with($[$|C::$]ROWS.len(), || None);
        let mut holding = Holding::default();
        let mut leaf = None;
        let mut out = Vec::new();
        for candidate in self.candidates() {
            if leaf != Some(candidate.state) {
                leaf = Some(candidate.state);
                holding = Holding::default();
            }
            let id = $[candidate.transition.id()$|C::transition_id(candidate.transition)$];
            let row = &$[$|C::$]ROWS[id];
            // An eventless row with a delay waits for its timer: it shadows no row and no
            // row shadows it.
            let verdict = if !$[$|C::$]waits(id) && holding.shadows$[$|::<C>$](row) {
                Verdict::Shadowed
            } else {
                let read = asked
                    .get(id)
                    .inspect(|_| note_available_step())
                    .copied()
                    .flatten();
                let verdict = match read {
                    Some(verdict) => verdict,
                    None => {
                        let verdict = match ask(guards, id, None, self, as_false)?.0 {
                            None => Verdict::Holds,
                            Some(blocked) => Verdict::Blocked(blocked),
                        };
                        if let Some(slot) = asked.get_mut(id) {
                            *slot = Some(verdict);
                        }
                        verdict
                    }
                };
                if verdict == Verdict::Holds && !$[$|C::$]waits(id) {
                    holding.push$[$|::<C>$](id);
                }
                verdict
            };
            out.push(Available {
                candidate,
                events: row.events,
                any: row.any,
                guard: row.guard,
                quorum: $[$|C::$]quorum_of(candidate.transition),
                verdict,
            });
        }
        Ok(out)
    }

    /// Fire one chosen transition, within the default `Limits`: one
    /// macrostep whose first microstep takes that transition alone, with no
    /// event, then the eventless transitions and internal events that follow.
    /// It is the one call that takes an eventless row with a delay, which no
    /// step selects: the caller fires it when its timer runs out.
    pub fn fire<G: Guards$[$|<C>$]>(
        &self,
        transition: $[$|C::$]Transition,
        guards: &G,
    ) -> Result<StepResult$[$|<C>$], StepError<$[$|C, $]G::Error>> {
        self.fire_with(transition, guards, &Limits::default())
    }

    /// `fire` within `limits`. A halted configuration answers
    /// `Outcome::Halted`; a transition whose source state is not active is
    /// refused as `StepError::NotActive`, and one whose guard or quorum
    /// answers false, asked with no event, as `StepError::Blocked`, as is one
    /// whose answer fails under `Limits::guard_errors_as_false`.
    pub fn fire_with<G: Guards$[$|<C>$]>(
        &self,
        transition: $[$|C::$]Transition,
        guards: &G,
        limits: &Limits$[$|<C>$],
    ) -> Result<StepResult$[$|<C>$], StepError<$[$|C, $]G::Error>> {
        let mut run = Run::new(guards, self, limits);
        if run.halted() {
            return Ok(run.finish(Outcome::Halted));
        }
        let id = $[transition.id()$|C::transition_id(transition)$];
        let source = $[$|C::$]ROWS[id].source;
        if !self.active.contains(&source) {
            let state = $[$|C::$]state_id(source);
            return Err(StepError::NotActive { transition, state });
        }
        let (blocked, _) = ask(guards, id, None, self, limits.guard_errors_as_false)?;
        if blocked.is_some() {
            return Err(StepError::Blocked { transition });
        }
        let domain = effective_domain$[$|::<C>$](&self.history, id);
        run.microstep(&[Cand { row: id, domain }], None)?;
        run.settle()?;
        Ok(run.finish(Outcome::Taken))
    }

    /// The external event's microstep alone, within the default `Limits`:
    /// what `step_named` takes first, before the eventless transitions and
    /// internal events that follow, which `resume` takes one at a time. A
    /// halted configuration, or an event that enables nothing, takes no
    /// microstep; `Micro::outcome` says which.
    pub fn begin<G>(&self, name: &str, guards: &G) -> Result<Micro$[$|<C>$], StepError<$[$|C, $]G::Error>>
    where
        G: Guards$[$|<C>$],
    {
        self.begin_with(name, guards, &Limits::default())
    }

    /// `begin` within `limits`, which the `resume`s of the step keep.
    pub fn begin_with<G: Guards$[$|<C>$]>(
        &self,
        name: &str,
        guards: &G,
        limits: &Limits$[$|<C>$],
    ) -> Result<Micro$[$|<C>$], StepError<$[$|C, $]G::Error>> {
        let mut run = Run::new(guards, self, limits);
        run.hands_content = true;
        if run.halted() {
            return Ok(run.into_micro(Outcome::Halted));
        }
        let (cands, _) = run.select(Some(name))?;
        if cands.is_empty() {
            return Ok(run.into_micro(Outcome::NoTransition));
        }
        run.microstep(&cands, Some(name))?;
        Ok(run.into_micro(Outcome::Taken))
    }

    /// The next eventless or internal-event microstep after `micro`, or
    /// `None` when the configuration of `micro` is halted, or stable with no
    /// internal event left: then it is the configuration the macrostep ends
    /// in, so keep it before the call.
    ///
    /// `raised` names the events the caller's own running of `micro`'s
    /// actions raised, each after the action at the index it gives. They join
    /// the internal queue in the order of those actions, together with the
    /// events the engine queued in that microstep itself (a top-level
    /// `<raise>`, a `done.state.<id>`); at the same place the caller's come
    /// first. The engine queues the events of top-level `<raise>` actions, and
    /// of top-level sends to `#_internal` whose event is a value, itself, so a
    /// caller does not pass them again; the events of an action `needs_content`
    /// marks are the caller's to pass. The event of an action the caller did not
    /// run is left out by `Micro::skip` before the call. Guards and quorums are
    /// asked here, and the microstep counts against the bound, as in a step.
    pub fn resume<G: Guards$[$|<C>$]>(
        micro: Micro$[$|<C>$],
        raised: &[Raised],
        guards: &G,
    ) -> Result<Option<Micro$[$|<C>$]>, StepError<$[$|C, $]G::Error>> {
        let mut run = Run::new(guards, &micro.config, &micro.limits);
        run.hands_content = true;
        run.micro = micro.count;
        run.trace = micro.trace;
        let mut fresh: Vec<(usize, u8, Name)> = raised
            .iter()
            .map(|r| (r.after.saturating_add(1), 0, Name::Owned(r.event.clone())))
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
        Ok(Some(run.into_micro(micro.outcome)))
    }

    /// `step_named` within `limits`. The microsteps it takes are counted
    /// against `Limits::max_microsteps`, the external event's included, as
    /// the interpreter counts them; an event that enables nothing takes none.
    pub fn step_with<G>(
        &self,
        name: &str,
        guards: &G,
        limits: &Limits$[$|<C>$],
    ) -> Result<StepResult$[$|<C>$], StepError<$[$|C, $]G::Error>>
    where
        G: Guards$[$|<C>$],
    {
        let mut run = Run::new(guards, self, limits);
        if run.halted() {
            return Ok(run.finish(Outcome::Halted));
        }
        let (cands, _) = run.select(Some(name))?;
        let outcome = if cands.is_empty() {
            Outcome::NoTransition
        } else {
            run.microstep(&cands, Some(name))?;
            Outcome::Taken
        };
        run.settle()?;
        Ok(run.finish(outcome))
    }
}

/// One visit of an entry, kept on the stack of `Enter` in place of a
/// recursive call: a procedure of the W3C algorithm's Appendix D.
#[derive(Clone, Copy)]
enum Visit {
    /// `addDescendantStatesToEnter` of the state.
    Descend(usize),
    /// One ancestor that `addAncestorStatesToEnter` meets: entered, and when
    /// it is a parallel state each of its regions visited.
    Ancestor(usize),
    /// A region of a parallel state, descended into unless a state of its
    /// subtree is entered already.
    Region(usize),
}

/// The entry of one microstep, or of the first configuration: section 3.13's entry set
/// over the stored entry sets, every history state replaced before the set is built. For
/// each set, `stored` enters its states that are not history states, replaces its history
/// states all at once and descends into the states that replace them, walks their
/// ancestors up to the domain, completing each parallel ancestor, and then completes the
/// states of the set: the regions of a parallel state the set holds back, and the default
/// entry of a compound state of the set with no entered child.
$[#[derive(Default)]
struct Enter {
$|struct Enter<C: Tables> {
    chart: PhantomData<C>,
$]    /// The states entered.
    set: BTreeSet<usize>,
    /// Every proper ancestor of a state in `set`.
    above: BTreeSet<usize>,
    /// The history states whose default the entry took, each noted once.
    substituted: BTreeSet<usize>,
    /// The parallel states whose regions were visited, each once.
    completed: BTreeSet<usize>,
    /// The actions of the defaults taken, each with its history state, in the order the
    /// defaults were taken.
    defaults: Vec<(usize, usize)>,
    /// The compound states entered by default: those Appendix D's
    /// `addDescendantStatesToEnter` adds to `statesForDefaultEntry`, whose initial content
    /// runs after their entry actions.
    by_default: BTreeSet<usize>,
    /// The visits to make, the next one last.
    stack: Vec<Visit>,
    /// The domain of the set being entered, `None` for the chart: every walk up ends
    /// below it.
    domain: Option<usize>,
}

$[$|impl<C: Tables> Default for Enter<C> {
    fn default() -> Self {
        Enter {
            chart: PhantomData,
            set: BTreeSet::new(),
            above: BTreeSet::new(),
            substituted: BTreeSet::new(),
            completed: BTreeSet::new(),
            defaults: Vec::new(),
            by_default: BTreeSet::new(),
            stack: Vec::new(),
            domain: None,
        }
    }
}

$]impl$[$|<C: Tables>$] Enter$[$|<C>$] {
    fn insert(&mut self, i: usize) {
        if !self.set.insert(i) {
            return;
        }
        let mut cur = $[$|C::$]parent(i);
        while let Some(a) = cur {
            if !self.above.insert(a) {
                break;
            }
            cur = $[$|C::$]parent(a);
        }
    }

    fn covered(&self, i: usize) -> bool {
        self.set.contains(&i) || self.above.contains(&i)
    }

    /// Whether a region of the parallel state `p` holds no entered state: the stored set
    /// held `p` back.
    fn left_out(&self, p: usize) -> bool {
        real_kids$[$|::<C>$](p).any(|r| !self.covered(r))
    }

    /// Enter the stored set `entry` below `domain`: its states that are proper descendants of
    /// the domain and not history states; the states that replace its history states whose
    /// parent is the domain, lies inside it or holds it, each descended into; the ancestors
    /// of those below the domain, each parallel one completed; then the states of the set
    /// completed. A state of the set outside the domain was not exited and is not entered
    /// again. `marks` are the compound states of the set it enters by default, which the
    /// generator computed from its targets.
    fn stored(&mut self, history: &History, entry: &[usize], marks: &[usize], domain: usize) {
        self.by_default.extend(marks);
        self.domain = match domain {
            ROOT | TARGETLESS => None,
            d => Some(d),
        };
        let mut found = Vec::new();
        for &s in entry {
            if is_history$[$|::<C>$](s) {
                if self.reaches(s) {
                    found.push(s);
                }
            } else if self.inside(s) {
                self.insert(s);
            }
        }
        let replaced = self.substitute(history, &found);
        let mut visits = descents(&replaced);
        for &s in &replaced {
            visits.extend(self.walk(s, self.domain));
        }
        self.schedule(visits);
        self.drain(history);
        for &s in entry {
            if is_history$[$|::<C>$](s) || !self.inside(s) {
                continue;
            }
            match kind$[$|::<C>$](s) {
                Kind::Parallel if self.left_out(s) => self.regions(s),
                Kind::Compound if !self.above.contains(&s) => self.by_default_entry(history, s),
                _ => {}
            }
            self.drain(history);
        }
    }

    /// Whether `i` is a proper descendant of the domain.
    fn inside(&self, i: usize) -> bool {
        match self.domain {
            None => true,
            Some(d) => is_proper_descendant$[$|::<C>$](i, d),
        }
    }

    /// Whether the history state `h` is substituted under the domain: its parent is the
    /// domain, lies inside it or holds it.
    fn reaches(&self, h: usize) -> bool {
        match (self.domain, $[$|C::$]parent(h)) {
            (Some(d), Some(p)) => {
                p == d || is_proper_descendant$[$|::<C>$](p, d) || is_proper_descendant$[$|::<C>$](d, p)
            }
            _ => true,
        }
    }

    /// The visits of `addAncestorStatesToEnter` for `i`: its proper ancestors below `stop`,
    /// nearest first, or all of them when `stop` is none of them; in either case only those
    /// inside the domain, so that a walk to a history state's parent ends at a domain below
    /// that parent.
    fn walk(&self, i: usize, stop: Option<usize>) -> Vec<Visit> {
        let mut visits = Vec::new();
        let mut cur = $[$|C::$]parent(i);
        while let Some(a) = cur {
            if Some(a) == stop || !self.inside(a) {
                break;
            }
            visits.push(Visit::Ancestor(a));
            cur = $[$|C::$]parent(a);
        }
        visits
    }

    /// The states that replace `list`, by `substitute` over `history`, in document order
    /// without repeats. The actions of each default taken are noted, once per history state
    /// for the entry.
    fn substitute(&mut self, history: &History, list: &[usize]) -> Vec<usize> {
        let mut out = BTreeSet::new();
        let (defaults, substituted) = (&mut self.defaults, &mut self.substituted);
        substitute$[$|::<C>$](history, list, &mut |taken| match taken {
            Taken::State(s) => {
                out.insert(s);
            }
            Taken::Record(record) => out.extend(record.iter().copied()),
            Taken::Default(h, actions) => {
                if substituted.insert(h) {
                    defaults.extend(actions.iter().map(|&a| (h, a)));
                }
            }
        });
        out.into_iter().collect()
    }

    fn schedule(&mut self, visits: Vec<Visit>) {
        self.stack.extend(visits.into_iter().rev());
    }

    fn drain(&mut self, history: &History) {
        while let Some(visit) = self.stack.pop() {
            match visit {
                Visit::Descend(s) => self.descend(history, s),
                Visit::Ancestor(a) => match kind$[$|::<C>$](a) {
                    Kind::ShallowHistory | Kind::DeepHistory => {}
                    Kind::Parallel => {
                        self.insert(a);
                        self.regions(a);
                    }
                    _ => self.insert(a),
                },
                Visit::Region(r) => {
                    if !self.covered(r) {
                        self.stack.push(Visit::Descend(r));
                    }
                }
            }
        }
    }

    /// `addDescendantStatesToEnter` of `s`. No history state is met here: each is replaced
    /// before the descent.
    fn descend(&mut self, history: &History, s: usize) {
        match kind$[$|::<C>$](s) {
            Kind::ShallowHistory | Kind::DeepHistory => {}
            Kind::Parallel => {
                self.insert(s);
                self.regions(s);
            }
            _ if self.covered(s) => {}
            Kind::Compound => self.by_default_entry(history, s),
            Kind::Atomic | Kind::Final => self.insert(s),
        }
    }

    /// Enter the compound state `s` by default: `s`, noted so, then the states that replace
    /// its initial list as a whole, each descended into, and the states between each and `s`.
    fn by_default_entry(&mut self, history: &History, s: usize) {
        self.insert(s);
        self.by_default.insert(s);
        let replaced = self.substitute(history, $[$|C::$]initial_of(s));
        let mut visits = descents(&replaced);
        for &i in &replaced {
            visits.extend(self.walk(i, Some(s)));
        }
        self.schedule(visits);
    }

    /// Visit each region of the parallel state `p`, the first time only.
    fn regions(&mut self, p: usize) {
        if self.completed.insert(p) {
            let regions: Vec<Visit> = real_kids$[$|::<C>$](p).map(Visit::Region).collect();
            self.schedule(regions);
        }
    }
}

/// The visits of `addDescendantStatesToEnter` for each of `states`.
fn descents(states: &[usize]) -> Vec<Visit> {
    states.iter().map(|&s| Visit::Descend(s)).collect()
}

struct Run<'g, $[$|C: Tables, $]G: Guards$[$|<C>$]> {
    guards: &'g G,
    /// Whether the call returns an action `needs_content` marks to the caller (a
    /// microstep call) rather than refusing it (a plain call).
    hands_content: bool,
    limits: Limits$[$|<C>$],
    /// The configuration as the run changes it, which guards are shown
    /// as it stands.
    config: Config$[$|<C>$],
    queue: VecDeque<Name>,
    actions: Vec<ActionRef$[$|<C>$]>,
    micro: usize,
    /// The rows taken, oldest first.
    trace: Vec<usize>,
    /// What each microstep did, in order.
    microsteps: Vec<Microstep$[$|<C>$]>,
    /// Whether a microstep is recorded in `microsteps`: false for a lean step, which
    /// returns none.
    records: bool,
    /// For each internal event the current microstep queued, the number of
    /// its actions before it and what raised it; those events are the last of
    /// `queue`.
    produced_at: Vec<(usize, By)>,
}

impl<'g, $[$|C: Tables, $]G: Guards$[$|<C>$]> Run<'g, $[$|C, $]G> {
    fn new(guards: &'g G, from: &Config$[$|<C>$], limits: &Limits$[$|<C>$]) -> Self {
        Self {
            guards,
            hands_content: false,
            limits: *limits,
            config: from.clone(),
            queue: VecDeque::new(),
            actions: Vec::new(),
            micro: 0,
            trace: Vec::new(),
            microsteps: Vec::new(),
            records: true,
            produced_at: Vec::new(),
        }
    }

    /// The run after one microstep, as the caller holds it between
    /// microsteps.
    fn into_micro(mut self, outcome: Outcome) -> Micro$[$|<C>$] {
        let produced = self.queue.len().saturating_sub(self.produced_at.len());
        let fresh: Vec<Name> = self.queue.drain(produced..).collect();
        Micro {
            config: self.config,
            microstep: self.microsteps.pop(),
            actions: self.actions,
            outcome,
            queue: self.queue,
            produced: self
                .produced_at
                .into_iter()
                .zip(fresh)
                .map(|((after, by), event)| Produced { after, by, event })
                .collect(),
            count: self.micro,
            trace: self.trace,
            limits: self.limits,
        }
    }

    fn finish_lean(self, outcome: Outcome) -> LeanStepResult$[$|<C>$] {
        let halted = self.final_state().map($[$|C::$]state_id);
        LeanStepResult {
            config: self.config,
            actions: self.actions,
            outcome,
            halted,
        }
    }

    fn finish(self, outcome: Outcome) -> StepResult$[$|<C>$] {
        let halted = self.final_state().map($[$|C::$]state_id);
        StepResult {
            config: self.config,
            actions: self.actions,
            outcome,
            halted,
            microsteps: self.microsteps,
        }
    }

    /// Enter the chart's initial entry set, the first microstep, recorded with no
    /// transition.
    fn first_entry(&mut self) -> Result<(), StepError<$[$|C, $]G::Error>> {
        let mut enter = Enter::default();
$[        enter.stored(&self.config.history, INITIAL_ENTRY, INITIAL_DEFAULTS, ROOT);
$|        enter.stored(
            &self.config.history,
            C::INITIAL_ENTRY,
            C::INITIAL_DEFAULTS,
            ROOT,
        );
$]        self.check_entry(&[], true, &enter.set)?;
        self.microsteps.push(Microstep {
            event: None,
            transitions: Vec::new(),
            exited: Vec::new(),
            entered: enter.set.iter().map(|&s| $[$|C::$]state_id(s)).collect(),
        });
        self.enter_states(enter)?;
        self.exit_if_halted()
    }

    /// The active top-level final state. One top-level state is active, and every other
    /// active state lies below it, after it in document order, so the first active position
    /// is the one read.
    fn final_state(&self) -> Option<usize> {
        let first = self.config.active.first().copied()?;
        note_exit_step();
        ($[$|C::$]parent(first).is_none() && kind$[$|::<C>$](first) == Kind::Final).then_some(first)
    }

    fn halted(&self) -> bool {
        self.final_state().is_some()
    }

    /// When a top-level final state is active, run the exit actions of every
    /// active state, innermost first, and record those states as exited by
    /// the last microstep. They stay in the configuration: it is halted.
    fn exit_if_halted(&mut self) -> Result<(), StepError<$[$|C, $]G::Error>> {
        if !self.halted() {
            return Ok(());
        }
        let order: Vec<usize> = self.config.active.iter().rev().copied().collect();
        for &s in &order {
            self.push_actions($[$|C::$]on_exit(s), Phase::Exit, s)?;
        }
        if let Some(last) = self.microsteps.last_mut() {
            last.exited.extend(order.iter().map(|&s| $[$|C::$]state_id(s)));
        }
        Ok(())
    }

    fn is_leaf(&self, i: usize) -> bool {
        !$[$|C::$]kids(i).iter().any(|k| self.config.active.contains(k))
    }

    /// Count one microstep against the bound, refusing the one that would
    /// pass it.
    fn tick(&mut self) -> Result<(), StepError<$[$|C, $]G::Error>> {
        self.micro += 1;
        let bound = self.limits.max_microsteps;
        if self.micro > bound {
            let from = self.trace.len().saturating_sub(8);
            let last = self.trace[from..].iter();
            return Err(StepError::Livelock {
                bound,
                config: self.config.active.iter().map(|&i| $[$|C::$]state_id(i)).collect(),
                transitions: last.map(|&t| $[Transition::ALL[t]$|C::transition_at(t)$]).collect(),
            });
        }
        Ok(())
    }

    /// The enabled, conflict-free transitions for `event` (`None` = eventless), each with
    /// its domain, taken once, from the records before the microstep's exits, and whether
    /// the selection queued `error.execution`: under `Limits::guard_errors_as_false` it
    /// queues one for each row whose answer failed, before any microstep it selects queues
    /// an event.
    ///
    /// Each transition is asked once per selection, however many active states inherit
    /// it: the answers are kept by transition, not by guard, since the context names the
    /// transition. They and the transitions taken are marked in the thread's table of one
    /// slot per row (`Marks`), read in one step and never cleared, so a selection asks the
    /// allocator for no marks. A guard that steps a configuration on the same thread while
    /// the table is in use marks in a table of its own.
    fn select(
        &mut self,
        event_name: Option<&str>,
    ) -> Result<(Vec<Cand>, bool), StepError<$[$|C, $]G::Error>> {
        let marked = MARKS.try_with(|marks| match marks.try_borrow_mut() {
            Ok(mut marks) => self.select_marked(event_name, &mut marks),
            Err(_) => self.select_marked(event_name, &mut Marks::default()),
        });
        let (cands, failed) = match marked {
            Ok(selected) => selected,
            Err(_) => self.select_marked(event_name, &mut Marks::default()),
        }?;
        for _ in 0..failed {
            self.enqueue(Name::Borrowed("error.execution"), By::Engine)?;
        }
        Ok((cands, failed > 0))
    }

    /// The loop of `select` over the active states, with the marks it keeps its answers
    /// and the transitions taken in, and the number of rows whose answer failed under
    /// `Limits::guard_errors_as_false`.
    fn select_marked(
        &self,
        event: Option<&str>,
        marks: &mut Marks,
    ) -> Result<(Vec<Cand>, usize), StepError<$[$|C, $]G::Error>> {
        let config = &self.config;
        marks.begin($[$|C::$]ROWS.len());
        let mut cands: Vec<Cand> = Vec::new();
        let as_false = self.limits.guard_errors_as_false;
        let mut failed = 0;
        // Only the active atomic and final states select, each a leaf, and only those at
        // or below a state with a row that takes the event (`takers`).
        for &a in self.config.active.range(takers$[$|::<C>$](event)) {
            let Some(state) = $[State::from_index(a)$|C::state_from_index(a)$] else {
                continue;
            };
            if !self.is_leaf(a) {
                continue;
            }
            for &id in $[$|C::$]rows(state) {
                note_row();
                let row = &$[$|C::$]ROWS[id];
                let matches = match event {
                    None => row.events.is_empty() && !row.any && !$[$|C::$]waits(id),
                    Some(e) => row.any || row.events.iter().any(|&d| descriptor_matches(d, e)),
                };
                if !matches {
                    continue;
                }
                let free = row.guard.is_none() && $[$|C::$]quorum_of($[Transition::ALL[id]$|C::transition_at(id)$]).is_none();
                let holds = match marks.asked(id) {
                    Some(holds) => holds,
                    None if free => true,
                    None => {
                        let (blocked, error) = ask(self.guards, id, event, config, as_false)?;
                        failed += usize::from(error);
                        let holds = blocked.is_none();
                        marks.ask(id, holds);
                        holds
                    }
                };
                if holds {
                    if marks.take(id) {
                        let domain = effective_domain$[$|::<C>$](&config.history, id);
                        cands.push(Cand { row: id, domain });
                    }
                    break;
                }
            }
        }
        Ok((self.remove_conflicting(cands), failed))
    }

    /// The active proper descendants of the candidate's domain: one range of the active set
    /// (`below`), so that the work is linear in the states returned. They are inserted in
    /// order into the set returned, which asks the allocator for its nodes only.
    fn exit_set(&self, c: &Cand) -> BTreeSet<usize> {
        let active = &self.config.active;
        let read = match c.domain {
            TARGETLESS => return BTreeSet::new(),
            ROOT => active.range(0..),
            d => active.range(below$[$|::<C>$](d)),
        };
        let mut exit = BTreeSet::new();
        for &x in read {
            note_exit_step();
            exit.insert(x);
        }
        exit
    }

    /// The record a history child of the state at `s`, which the microstep exits, keeps: the
    /// active leaves below `s` for a deep history, the active children of `s` for a shallow
    /// one. The active states below `s` are one range of the active set (`below`): a deep
    /// record reads that range, an active state being a leaf when the next one lies outside
    /// its subtree, and a shallow one steps over the subtree of each active state it meets,
    /// so that its work is linear in the states it reads.
    fn record(&self, s: usize, deep: bool) -> BTreeSet<usize> {
        let active = &self.config.active;
        let span = below$[$|::<C>$](s);
        if deep {
            let mut recorded = BTreeSet::new();
            let mut read = active.range(span).copied().peekable();
            while let Some(x) = read.next() {
                note_exit_step();
                let end = below$[$|::<C>$](x).end;
                if !matches!(read.peek(), Some(&next) if next < end) {
                    recorded.insert(x);
                }
            }
            return recorded;
        }
        let mut recorded = BTreeSet::new();
        let mut from = span.start;
        while from < span.end {
            let Some(&x) = active.range(from..span.end).next() else {
                break;
            };
            note_exit_step();
            if $[$|C::$]parent(x) == Some(s) {
                recorded.insert(x);
            }
            from = below$[$|::<C>$](x).end;
        }
        recorded
    }

    /// The W3C conflict rule: a transition is dropped when an earlier kept one
    /// exits a state it would also exit and its source is not a descendant of
    /// that one's source; otherwise a descendant source displaces the earlier
    /// transitions it overlaps.
    ///
    /// Two rows conflict exactly when the domain of one is the domain of the
    /// other or an ancestor of it; the root is an ancestor of every domain,
    /// and a row that exits nothing conflicts with none. In a legal
    /// configuration this is the test that the exit sets intersect. The
    /// domains of the kept rows never nest, so they are kept by position: a
    /// row meets at most one kept domain that holds its own, the nearest
    /// before it, and the run of kept domains inside its own, those after it
    /// while they descend from it, each found by one comparison. The scan
    /// stops at the first kept row that preempts the new one, and the kept
    /// rows a winner meets are removed, each once, so the work is linear in
    /// the rows.
    fn remove_conflicting(&self, cands: Vec<Cand>) -> Vec<Cand> {
        let mut kept: Vec<Option<Cand>> = Vec::with_capacity(cands.len());
        let mut by_domain: BTreeMap<usize, usize> = BTreeMap::new();
        let mut at_root: Option<usize> = None;
        for t1 in cands {
            let source = $[$|C::$]ROWS[t1.row].source;
            let domain = match t1.domain {
                TARGETLESS => {
                    kept.push(Some(t1));
                    continue;
                }
                ROOT => None,
                d => Some(d),
            };
            let preempts = |slot: usize| match kept[slot] {
                Some(t2) => !descends$[$|::<C>$](source, $[$|C::$]ROWS[t2.row].source),
                None => false,
            };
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
                            if preempts(slot) {
                                break 'scan true;
                            }
                            conflicting.push((Some(d), slot));
                        }
                    }
                    Some(d) => {
                        let nearest = by_domain.range(..=d).next_back();
                        let outer = nearest.filter(|&(&o, _)| o == d || descends$[$|::<C>$](d, o));
                        if let Some((&outer, &slot)) = outer {
                            if preempts(slot) {
                                break 'scan true;
                            }
                            conflicting.push((Some(outer), slot));
                        }
                        for (&inner, &slot) in by_domain.range(d + 1..) {
                            if !descends$[$|::<C>$](inner, d) {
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
        kept.into_iter().flatten().collect()
    }

    /// Append the actions `ids` owned by the state at `owner`, refusing the
    /// one past the bound, or one `needs_content` marks in a plain call, and
    /// queue the event of each top-level `<raise>` and of each send the engine
    /// queues.
    fn push_actions(
        &mut self,
        ids: &[usize],
        phase: Phase,
        owner: usize,
    ) -> Result<(), StepError<$[$|C, $]G::Error>> {
        for &id in ids {
            if !self.hands_content && $[$|C::$]needs_content(id) {
                return Err(StepError::NeedsContent { action: id });
            }
            let bound = self.limits.max_actions;
            if self.actions.len() >= bound {
                return Err(StepError::TooManyActions { bound });
            }
            self.actions.push(ActionRef {
                id,
                phase,
                state: $[$|C::$]state_id(owner),
                action: &$[$|C::$]ACTIONS[id],
            });
            if let Some(event) = $[$|C::$]raised(id) {
                self.enqueue(Name::Borrowed(event), By::Action)?;
            }
        }
        Ok(())
    }

    /// Queue an internal event, refusing one past the bound. `by` says what
    /// raised it.
    fn enqueue(&mut self, event: Name, by: By) -> Result<(), StepError<$[$|C, $]G::Error>> {
        let bound = self.limits.max_queued_events;
        if self.queue.len() >= bound {
            return Err(StepError::TooManyQueuedEvents { bound });
        }
        self.produced_at.push((self.actions.len(), by));
        self.queue.push_back(event);
        Ok(())
    }

    /// Take one microstep with the candidates `cands`, selected for the event
    /// `event_name` (`None` for eventless transitions), and record what it
    /// did.
    fn microstep(
        &mut self,
        cands: &[Cand],
        event_name: Option<&str>,
    ) -> Result<(), StepError<$[$|C, $]G::Error>> {
        self.tick()?;
        self.produced_at.clear();
        self.trace.extend(cands.iter().map(|c| c.row));
        // Exit every active proper descendant of each domain in reverse
        // document order; history is recorded before anything leaves.
        let mut exit: BTreeSet<usize> = BTreeSet::new();
        for c in cands {
            exit.extend(self.exit_set(c));
        }
        let order: Vec<usize> = exit.iter().rev().copied().collect();
        for &s in &order {
            for &h in $[$|C::$]kids(s) {
                let deep = match kind$[$|::<C>$](h) {
                    Kind::DeepHistory => true,
                    Kind::ShallowHistory => false,
                    _ => continue,
                };
                let recorded = self.record(s, deep);
                self.config.history.insert(h, recorded);
            }
        }
        for &s in &order {
            self.push_actions($[$|C::$]on_exit(s), Phase::Exit, s)?;
            self.config.active.remove(&s);
        }

        // The transitions' content in their document order (section 3.13), the order of
        // their rows; the other steps keep the selection order. The two differ only when a
        // state's transition is taken with one of a state below it, so only then are the
        // candidates copied.
        let by_row: std::borrow::Cow<'_, [Cand]> = if cands.is_sorted_by_key(|c| c.row) {
            std::borrow::Cow::Borrowed(cands)
        } else {
            let mut copy = cands.to_vec();
            copy.sort_by_key(|c| c.row);
            std::borrow::Cow::Owned(copy)
        };
        for c in by_row.iter() {
            let row = &$[$|C::$]ROWS[c.row];
            self.push_actions(row.actions, Phase::Transition, row.source)?;
        }

        // Enter, with history substituted, below each candidate's domain: the
        // subtree its exits left.
        let mut enter = Enter::default();
        for c in cands {
            let row = $[$|C::$]ROWS[c.row].entry;
            enter.stored(&self.config.history, row, $[$|C::$]by_default(c.row), c.domain);
        }
        self.check_entry(cands, false, &enter.set)?;
        if self.records {
            self.microsteps.push(Microstep {
                event: event_name.map(String::from),
                transitions: cands.iter().map(|c| $[Transition::ALL[c.row]$|C::transition_at(c.row)$]).collect(),
                exited: order.iter().map(|&s| $[$|C::$]state_id(s)).collect(),
                entered: enter.set.iter().map(|&s| $[$|C::$]state_id(s)).collect(),
            });
        }
        self.enter_states(enter)?;
        self.exit_if_halted()
    }

    /// Refuse the microstep of `cands` as `StepError::IllegalEntry` when the states it enters,
    /// `set`, with the active states its exits left, are not a configuration of the chart
    /// (`entry_fault`), or when a target of a candidate lies below another one
    /// (`target_below`), which section 3.11 does not allow even where the states entered are
    /// a configuration. `start` marks the chart's first entry, which has no candidate.
    fn check_entry(
        &self,
        cands: &[Cand],
        start: bool,
        set: &BTreeSet<usize>,
    ) -> Result<(), StepError<$[$|C, $]G::Error>> {
        let refuse = |error: ConfigError| StepError::IllegalEntry {
            transitions: cands.iter().map(|c| $[Transition::ALL[c.row]$|C::transition_at(c.row)$]).collect(),
            error,
        };
        self.entry_fault(cands, start, set)
            .and_then(|()| cands.iter().try_for_each(|c| self.target_below(c.row)))
            .map_err(refuse)
    }

    /// Refuse the row `id` when its targets, each history state replaced by its record after
    /// the exits or by its default, hold a state and one below it. A subtree is one run of
    /// positions, so in document order such a state is followed by one below it.
    fn target_below(&self, id: usize) -> Result<(), ConfigError> {
        let targets = $[$|C::$]overlapping(id);
        if targets.is_empty() {
            return Ok(());
        }
        let mut states = BTreeSet::new();
        substitute$[$|::<C>$](&self.config.history, targets, &mut |taken| match taken {
            Taken::State(s) => {
                states.insert(s);
            }
            Taken::Record(record) => states.extend(record.iter().copied()),
            Taken::Default(..) => {}
        });
        for (&upper, &next) in states.iter().zip(states.iter().skip(1)) {
            if below$[$|::<C>$](upper).contains(&next) {
                let (state, below) = ($[$|C::$]state_id(upper), $[$|C::$]state_id(next));
                return Err(ConfigError::TargetBelow { state, below });
            }
        }
        Ok(())
    }

    /// What `check_entry` refuses. The configuration before the microstep is legal, so only
    /// the states whose children change are read, in this order: the domain of each
    /// candidate, the chart when it is a domain or `start` holds, then each entered state in
    /// document order. The chart and a compound state need one active child, a parallel
    /// state every region, an entered state an active parent. The active states below a
    /// state are one range of each set (`below`), so a compound state costs two lookups,
    /// the work is linear in the states entered and their regions, and nothing is allocated.
    fn entry_fault(
        &self,
        cands: &[Cand],
        start: bool,
        set: &BTreeSet<usize>,
    ) -> Result<(), ConfigError> {
        let active = &self.config.active;
        let holds = |s: usize| active.contains(&s) || set.contains(&s);
        let next_in = |span: std::ops::Range<usize>| {
            let a = active.range(span.clone()).next().copied();
            let b = set.range(span).next().copied();
            a.into_iter().chain(b).min()
        };
        let kids = |s: usize| -> Result<(), ConfigError> {
            match kind$[$|::<C>$](s) {
                Kind::Compound => {
                    let (span, state) = (below$[$|::<C>$](s), $[$|C::$]state_id(s));
                    let Some(c) = next_in(span.clone()) else {
                        return Err(ConfigError::NoActiveChild { state });
                    };
                    if let Some(d) = next_in(below$[$|::<C>$](c).end..span.end) {
                        let (first, second) = ($[$|C::$]state_id(c), $[$|C::$]state_id(d));
                        return Err(ConfigError::TwoActiveChildren {
                            state,
                            first,
                            second,
                        });
                    }
                }
                Kind::Parallel => {
                    if let Some(r) = real_kids$[$|::<C>$](s).find(|&r| !holds(r)) {
                        let (state, region) = ($[$|C::$]state_id(s), $[$|C::$]state_id(r));
                        return Err(ConfigError::MissingRegion { state, region });
                    }
                }
                _ => {}
            }
            Ok(())
        };
        let mut top = start;
        for c in cands {
            if c.domain == ROOT {
                top = true;
            } else if c.domain != TARGETLESS && active.contains(&c.domain) {
                kids(c.domain)?;
            }
        }
        if top {
            let end = $[$|C::$]END.len();
            let Some(s) = next_in(0..end) else {
                return Err(ConfigError::Empty);
            };
            if let Some(t) = next_in(below$[$|::<C>$](s).end..end) {
                let (first, second) = ($[$|C::$]state_id(s), $[$|C::$]state_id(t));
                return Err(ConfigError::TwoActiveChildren {
                    state: "",
                    first,
                    second,
                });
            }
        }
        for &s in set {
            if let Some(p) = $[$|C::$]parent(s).filter(|&p| !holds(p)) {
                let (state, parent) = ($[$|C::$]state_id(s), $[$|C::$]state_id(p));
                return Err(ConfigError::ParentNotActive { state, parent });
            }
            kids(s)?;
        }
        Ok(())
    }

    /// Enter the states of `enter` in document order, as Appendix D's `enterStates` does:
    /// for each state its `onentry`; then, for a compound state entered by default, its
    /// initial content, owned by the state; then the actions of the defaults its history
    /// children took, each owned by its history state, in the document order of the history
    /// states, whatever order the entry took them in. A default whose history state's
    /// parent the microstep does not enter runs no action.
    ///
    /// Entering a final state queues `done.state.<id>` of its parent. Then, walking up from
    /// that parent, each parallel ancestor whose regions are all final queues its own
    /// `done.state.<id>`, innermost first, and the walk stops at the first ancestor that is
    /// not a parallel state or not final, so that a parallel state completes whichever region
    /// finishes last, a region that is itself a parallel state included. Appendix D's
    /// `enterStates` looks at the grandparent only.
    fn enter_states(&mut self, mut enter: Enter$[$|<C>$]) -> Result<(), StepError<$[$|C, $]G::Error>> {
        // A stable sort: the actions of one default keep their order.
        enter.defaults.sort_by_key(|&(h, _)| h);
        let mut by_parent: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new();
        let mut known: BTreeMap<usize, usize> = BTreeMap::new();
        for (h, id) in enter.defaults {
            if let Some(p) = $[$|C::$]parent(h) {
                by_parent.entry(p).or_default().push((h, id));
            }
        }
        for &s in &enter.set {
            self.config.active.insert(s);
            self.push_actions($[$|C::$]on_entry(s), Phase::Entry, s)?;
            if enter.by_default.contains(&s) {
                self.push_actions($[$|C::$]initial_content(s), Phase::Transition, s)?;
            }
            for (h, id) in by_parent.remove(&s).unwrap_or_default() {
                self.push_actions(&[id], Phase::Transition, h)?;
            }
            if kind$[$|::<C>$](s) != Kind::Final {
                continue;
            }
            let Some(p) = $[$|C::$]parent(s) else {
                continue;
            };
            self.enqueue(Name::Borrowed($[$|C::$]DONE[p]), By::Engine)?;
            let mut below = p;
            while let Some(g) = $[$|C::$]parent(below) {
                if kind$[$|::<C>$](g) != Kind::Parallel || !self.in_final(g, &mut known) {
                    break;
                }
                self.enqueue(Name::Borrowed($[$|C::$]DONE[g]), By::Engine)?;
                below = g;
            }
        }
        Ok(())
    }

    /// Appendix D's `isInFinalState`, asked while a microstep enters its states.
    ///
    /// A compound state is final when one of its active children is a final state. Its
    /// active children are read from the active set below it (`below`), stepping over the
    /// subtree of each, so the test reads its active children, not all its children.
    ///
    /// A parallel state is final when each of its regions is. Entry only adds states to the
    /// active set, so a region found final stays final for the rest of the microstep:
    /// `known` keeps, for each parallel state tested, how many of its children from the last
    /// are final or are not regions, when there are any, and a test resumes at the child
    /// before them. The walk
    /// runs from the last region: entered in document order, the regions after the one just
    /// entered are not active yet, so each entry of a final state but the last stops at
    /// once. Over a microstep each region is read as final once, and each test reads at most
    /// one region that is not, at each level of nested parallel states, so the tests take
    /// time linear in the regions and the tests, whichever regions were final before it.
    fn in_final(&self, s: usize, known: &mut BTreeMap<usize, usize>) -> bool {
        note_exit_step();
        match kind$[$|::<C>$](s) {
            Kind::Compound => {
                let span = below$[$|::<C>$](s);
                let mut from = span.start;
                while from < span.end {
                    let Some(&x) = self.config.active.range(from..span.end).next() else {
                        break;
                    };
                    note_exit_step();
                    if $[$|C::$]parent(x) == Some(s) && kind$[$|::<C>$](x) == Kind::Final {
                        return true;
                    }
                    from = below$[$|::<C>$](x).end;
                }
                false
            }
            Kind::Parallel => {
                let kids = $[$|C::$]kids(s);
                let read = known.get(&s).copied().unwrap_or(0);
                let mut left = kids.len().saturating_sub(read);
                let mut all = true;
                while let Some(&k) = left.checked_sub(1).and_then(|i| kids.get(i)) {
                    if !is_history$[$|::<C>$](k) && !self.in_final(k, known) {
                        all = false;
                        break;
                    }
                    left -= 1;
                }
                // A count of none is the count `known` gives a state it does not hold.
                if left < kids.len() {
                    known.insert(s, kids.len() - left);
                }
                all
            }
            _ => false,
        }
    }

    /// Take the next eventless or internal-event microstep: eventless
    /// transitions first, else the internal events in their order, an event
    /// that enables nothing being dropped. False when the configuration is
    /// halted, or stable with an empty queue. A selection that queues
    /// `error.execution` and takes no transition counts as one microstep.
    fn advance(&mut self) -> Result<bool, StepError<$[$|C, $]G::Error>> {
        while !self.halted() {
            let (cands, failed) = self.select(None)?;
            if !cands.is_empty() {
                self.microstep(&cands, None)?;
                return Ok(true);
            }
            if failed {
                self.tick()?;
            }
            let Some(event) = self.queue.pop_front() else {
                break;
            };
            let (cands, failed) = self.select(Some(&event))?;
            if !cands.is_empty() {
                self.microstep(&cands, Some(&event))?;
                return Ok(true);
            }
            if failed {
                self.tick()?;
            }
        }
        Ok(false)
    }

    /// Run eventless transitions and queued internal events until neither
    /// remains, each microstep counted against the bound.
    fn settle(&mut self) -> Result<(), StepError<$[$|C, $]G::Error>> {
        while self.advance()? {}
        Ok(())
    }
}
"#;
