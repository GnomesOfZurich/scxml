//! Rust source generation from the resolved IR (feature `codegen`, off by
//! default).
//!
//! [`generate`] turns a [`ResolvedChart`] into the source of one Rust module:
//! typed vocabularies for states, events and guards, entry and exit action
//! indices as constants, the IR's fingerprint, and a macrostep that follows
//! `interpret::step` (feature `interpret`). It gives the same configurations,
//! ordered actions, outcomes and microsteps, and the same refusals at the same
//! bounds. The crate evaluates nothing: guards and quorums go through a
//! `Guards` trait the caller implements, and actions come back as indices and
//! descriptors for the caller to run.
//!
//! `generate` first checks the chart with [`ResolvedChart::check`] and refuses
//! what the check refuses; a chart that `resolve` built passes.
//! [`generate_with`] checks under the limits a deeper chart was resolved with,
//! as [`ResolvedChart::check_with`] does. Both refuse a chart of more than
//! [`MAX_CHART_SIZE`] states, events or guard texts
//! ([`MAX_CHART_SIZE_WITH_SERDE`] with serde derives) as
//! [`CodegenError::TooLargeToCompile`]; the interpreter runs a larger chart.
//!
//! # What is generated
//!
//! * `State`: one variant per atomic or final state, in document order, with
//!   `State::id` and `State::from_id`. `Node`: one variant per state that can
//!   be active (all but history states), with `Node::id`.
//! * `Event`: one variant per name of the catalogue
//!   ([`ResolvedChart::events`]: the names the transitions' descriptors carry;
//!   a wildcard names none), then one per internal event the catalogue lacks
//!   ([`ResolvedChart::internal_events`]: raised names and the
//!   `done.state.<id>` events of states that can complete). With `Event::name`
//!   and `Event::from_name`.
//! * `Guard`: one variant per entry of the IR's guard table. Its doc comment
//!   gives the guard's text and `GuardId`, and says when only an `<if>` or
//!   `<elseif>` condition names it. `Guard::from_text` finds a variant by text.
//! * `Guards`, the caller's trait, with two required methods:
//!   `holds(&self, Guard, &Context)` and
//!   `quorum_met(&self, Transition, u32, &Context)`, each answering
//!   `Result<bool, Self::Error>`. `guard_fn` builds one from two infallible
//!   closures (`Error` is `std::convert::Infallible`). `Context` names the
//!   event, the configuration, the transition, its source and its quorum. A
//!   transition is asked at most once per selection, guard then quorum, as the
//!   interpreter asks. `quorum_of` gives a transition's quorum.
//! * `Transition`: one variant per row of the transition table, `T0` to `Tn`
//!   by position ([`TransitionId`](crate::TransitionId)). Its doc comment names
//!   its source, events and targets. With `Transition::ALL`, `Transition::id`
//!   and `Transition::source_id`.
//! * `ActionKind`: an action's descriptor, mirroring the crate's
//!   [`ActionKind`](crate::ActionKind) with the chart's texts. `<if>` branches
//!   and `<foreach>` actions are nested descriptors; each condition carries the
//!   `Guard` its text names. `ACTIONS` holds every action's descriptor, and
//!   each `ActionRef` refers to its own. A match such as
//!   `ActionKind::Custom { name: "notify", .. }` still finds its action when
//!   the chart inserts another before it.
//! * `Config`: the active states and the recorded history (see
//!   [Stepping](#stepping) and [Restore](#restore)).
//! * `Typed`, the active state tree as types: an enum per compound state
//!   (`In<State>`, a variant per child, a compound or parallel child carrying
//!   its own part), a struct per parallel state (a field per compound or
//!   parallel region), `TypedState` for the top level, and an optional record
//!   per history state (`TypedHistory`). `From<Typed>` for `Config` and
//!   `TryFrom<&Config>` for `Typed` convert; the latter refuses by name.
//!   `Typed::step` steps through `Config::step`. With one type per composite
//!   state, the view is linear in the chart and within the module's size bound.
//! * `transition_with_actions` and `transition` (see
//!   [Single-leaf functions](#single-leaf-functions)).
//! * `TIMERS` (see [Delays](#delays)).
//! * `ENTRY_<STATE>` and `EXIT_<STATE>` (action indices), `action_name(id)`,
//!   `ACTION_COUNT`, `FOLLOW_UPS`, `FINGERPRINT` and `FINGERPRINT_VERSION`.
//!
//! With `CodegenOptions::with_spans` (feature `xml`), each `State` and
//! `Transition` variant's doc comment cites its line in the XML source.
//!
//! # Stepping
//!
//! * `Config::initial`, `Config::step` and `Config::step_named`;
//!   `Config::initial_with` and `Config::step_with` take `Limits`.
//!   `Config::step_named` takes any event name, catalogued or not, and matches
//!   it against each transition's descriptors.
//! * Each returns `Result<StepResult, StepError<E>>`. `StepResult` holds the
//!   new `Config`, the ordered `ActionRef`s, the external event's `Outcome`
//!   (`Taken`, `NoTransition` or `Halted`), the active top-level final state of
//!   a halted configuration, and each microstep: its event, its transitions,
//!   and the states it exited and entered.
//! * `StepError` names a guard that failed with the caller's error `E`, the
//!   bound a call passed: microsteps (`Livelock`), actions (`TooManyActions`)
//!   or queued internal events (`TooManyQueuedEvents`), or a microstep whose
//!   entry would leave a configuration that is not legal, or whose targets,
//!   each history state replaced, lie one below another (`IllegalEntry`, with
//!   the `ConfigError` that says why).
//! * `Limits::default()` holds `MAX_MICROSTEPS`, `MAX_ACTIONS` and
//!   `MAX_QUEUED_EVENTS`: the interpreter's defaults unless
//!   [`CodegenOptions::with_max_microsteps`],
//!   [`CodegenOptions::with_max_actions`] and
//!   [`CodegenOptions::with_max_queued_events`] write others. A caller sets
//!   the bounds on the public fields of `Limits::default()`. Every microstep
//!   counts one: the external event's and each eventless or internal-event one
//!   after it. An event that enables nothing takes none.
//! * `Limits::with_guard_errors_as_false` makes a guard's or quorum's error a
//!   false answer, as the interpreter's setting of that name does: the
//!   selection queues `error.execution` ahead of the events of the microstep
//!   it selects, and `StepError` names no failed guard. A selection of the
//!   eventless and internal-event loop that takes no transition but queues
//!   `error.execution` counts one microstep, so a guard that keeps failing
//!   ends at the bound as `Livelock`. The setting is a private field, so a
//!   struct literal of `Limits` does not compile outside its module.
//! * A microstep that enters a top-level final state then runs the exit
//!   actions of every active state, innermost first, as the W3C
//!   `exitInterpreter` does. The configuration stays, halted.
//! * `Config::candidates` lists the rows the active states would try, asking
//!   nothing. `Config::available` gives each a `Verdict`: it holds, its guard
//!   or quorum blocks it, or an earlier row of its state shadows it.
//!   `Config::available_with` gives them in the guard error setting of
//!   `Limits`. `Config::fire` takes one chosen transition. It refuses one
//!   whose source is not active (`StepError::NotActive`) or whose guard or
//!   quorum answers false (`StepError::Blocked`).
//! * `Config::begin` takes the external event's microstep alone and
//!   `Config::resume` the next, so the caller runs each microstep's actions
//!   before the next is selected. Events those actions raised join the
//!   internal queue in action order, the caller's before the engine's at the
//!   same place.
//! * `Config::initial` enters the chart's initial entry set as a step enters a
//!   transition's. Every history state of a list, of the set or of an initial
//!   list met in its descent, is replaced by its record or its default before
//!   the states it stands for are entered: no history state is ever active.
//! * A transition into a history state from inside that state's parent takes
//!   its domain from the states the history state restores or its default
//!   enters, once, at selection, as the W3C `getTransitionDomain` takes it from
//!   the effective targets. The microstep exits and enters only below that
//!   domain: a state between the domain and the history state's parent is
//!   neither exited nor entered again.
//! * Each entered state runs its entry actions; then, for a compound state
//!   entered by default, its `<initial>` content; then the content of each
//!   default its history children took, in the document order of the history
//!   states. A default whose history state's parent the microstep does not
//!   enter runs nothing.
//!
//! # Restore
//!
//! * `Config::from_ids` builds a configuration from the ids of its active
//!   states and history records; `Config::from_leaves` from its leaves. Each
//!   refuses by name (`ConfigError`) what is no configuration of the chart:
//!   two active children of one compound state, an inactive region of an
//!   active parallel state, an unknown id, a record kept by a state that is no
//!   history state, a record of a state it cannot record, or records no run
//!   leaves: history states of one parent recorded from different
//!   configurations or only in part, a record of no legal configuration, and
//!   a record below an inactive parent that records nothing or another
//!   configuration.
//! * `Config::contains(Node)` asks whether a state is active.
//! * `Config` has no public `Default`: an empty configuration is none.
//! * `Config::of_leaf` is written only for a chart in which a leaf names a
//!   configuration.
//! * With [`CodegenOptions::with_derive_serde`], `State`, `Event` and `Guard`
//!   derive serde, and `Config::snapshot` and `Config::restore` keep a
//!   configuration as ids (`Snapshot`) with the chart's fingerprint. The form
//!   is the interpreter's snapshot form, field for field: one JSON text
//!   crosses between the engines. `Config::restore` refuses a snapshot of
//!   another chart, or of another version of the fingerprint's procedure, as
//!   `ConfigError::SnapshotMismatch`.
//!
//! # Single-leaf functions
//!
//! `transition_with_actions(State, Event, &impl Guards)` gives the leaf the
//! first microstep enters and that microstep's ordered actions as a
//! `&'static [ActionRef]`. `transition` gives the leaf alone. Both are emitted
//! only when every configuration has one leaf and their value is known without
//! the configuration: no parallel state, no history state (whose restore they
//! cannot see) and no transition entering several leaves. `Config::step` is
//! the engine for every chart.
//!
//! A table keyed by state and event lists the rows to try in priority order.
//! A state's other events, which only a wildcard or prefix row takes, try all
//! its rows, so the output is linear in the leaves' rows. The first row that
//! takes the event and whose guard holds gives its leaf from `ROW_LEAF`.
//!
//! Both give the first microstep only; the follow-ups (eventless transitions,
//! raised events, `done.state.*`) are `Config::step`'s. When `FOLLOW_UPS` is
//! false the chart has none, and `transition` gives the state a step ends in.
//!
//! # Delays
//!
//! * `TIMERS` lists every transition with a `delay`: its state, the
//!   `Transition` and the `Delay`. A `Delay` holds the ISO 8601 duration's
//!   components, its text and, when no year or month decides it, its length
//!   as a `std::time::Duration`.
//! * A delayed row with no event waits for its timer. No step selects it; it
//!   shadows no row in `Config::available` and no row shadows it. The caller
//!   fires it with `Config::fire` when the timer runs out.
//! * A delayed row with an event is also taken by that event.
//! * `StepResult::timers` gives a step's `TimerRequest`s, as the interpreter's
//!   does: a cancel for each exited state that defines a delayed transition,
//!   then a start for each delayed transition of each entered state. A state
//!   entered and left within the step gets neither.
//! * The module turns no delay into time.
//!
//! # Content the caller runs
//!
//! The engine queues as a raise the event of a top-level `<raise>`, and of a
//! top-level `<send>` to `#_internal` whose event is a value, with no delay
//! and no type but the SCXML Event I/O Processor's.
//!
//! An action raises events only the caller sees when it holds a `<raise>` or
//! a send to `#_internal` below an `<if>` or a `<foreach>`, or sends to
//! `#_internal` an event written as an expression or as content.
//! `needs_content` marks such an action, as the interpreter does.
//! `Config::step`, `Config::fire` and `Config::initial` refuse a call that
//! would return one, as `StepError::NeedsContent`. `Config::begin_initial`,
//! `Config::begin` and `Config::resume` return it; the caller runs it and
//! reports what it raised as `Raised`.
//!
//! # Parallel regions
//!
//! Parallel states are not flattened into a product of their regions.
//! `Config` is the set of active states, one active child per region of an
//! active parallel state. `State` stays one variant per atomic state, so the
//! output is linear in the chart. `Config::leaves` lists the active atomic
//! states, one per region.
//!
//! # Identifiers
//!
//! One rule turns a state id, an event name or a guard text into an
//! identifier: its words in `PascalCase`, split at anything that is not an
//! ASCII letter or digit; a word with no lowercase letter lowercased after its
//! first letter (`ORDER_PLACED` gives `OrderPlaced`); `N` before a leading
//! digit. Entry and exit constants are the state's identifier in
//! `SCREAMING_SNAKE_CASE` after `ENTRY_` or `EXIT_`.
//!
//! Nothing is renamed. [`generate`] refuses:
//!
//! * two texts that give one identifier in a namespace
//!   ([`CodegenError::NameCollision`]);
//! * a text that gives none: one with a character beyond ASCII, one with no
//!   ASCII letter or digit, or one that gives `Self` or `ALL`
//!   ([`CodegenError::NoIdentifier`]).
//!
//! An override names the text instead, and keeps a variant on its text when
//! the chart's tables reorder: [`CodegenOptions::with_state_name`],
//! [`CodegenOptions::with_event_name`] and [`CodegenOptions::with_guard_name`].
//!
//! # Determinism
//!
//! The output is a pure function of the IR and the options. States, events
//! and guards follow the IR's canonical order; each transition is written
//! once, in transition-table order; no map is iterated for output. The layout
//! is what the `rustfmt` of this crate's pinned test toolchain gives with
//! default options and style edition 2024: `rustfmt --check` passes on the
//! module as generated. Another `rustfmt` release may lay out a long line
//! differently.
//!
//! # Using the module
//!
//! * Compiles with Rust [`GENERATED_CODE_MIN_RUST`] or later, in editions 2021
//!   and 2024.
//! * Depends on the standard library only; with
//!   [`CodegenOptions::with_derive_serde`], also on serde with its `derive`
//!   feature. The header's `// rust:` line says which.
//! * Compiles under `-D warnings` and passes Clippy's default lints.
//! * Public items, which a caller may leave unused, carry
//!   `#[allow(dead_code)]`. The enums whose variants are named from the
//!   chart, `State`, `Event`, `Guard`, `Transition`, `Node`, `TypedState` and
//!   each `In<State>` of the typed view, also carry
//!   `#[allow(clippy::enum_variant_names)]` and
//!   `#[allow(clippy::upper_case_acronyms)]`, and the typed view's struct of
//!   each parallel state carries `#[allow(clippy::upper_case_acronyms)]`. No
//!   other `allow` appears.
//! * [`CodegenOptions::with_module`] wraps the module in a `pub mod` block of
//!   that name, for a file that holds other items too.
//!
//! # Shared mode
//!
//! By default each module holds its own engine after its tables and stands
//! alone ([`EngineMode::Embedded`]). With [`CodegenOptions::with_engine`] and
//! [`EngineMode::Shared`], the charts of one crate share one engine:
//! [`generate_engine`] writes it once as its own module, and [`generate`]
//! writes each chart module without it, reaching it at the mode's path. The
//! engine's text is the embedded engine's, generic over a `Tables` trait that
//! reads a chart's states, rows, actions, timers and default bounds. A shared
//! chart module steps as the embedded module of the same chart does, action
//! for action and refusal for refusal.
//!
//! A shared chart module holds the vocabularies, tables, typed view and
//! `transition` functions of an embedded one. In place of the engine it holds:
//!
//! * `use <path>;` when the path ends in `engine`, else
//!   `use <path> as engine;`, so the engine is always named `engine`. No
//!   `use` for `self::engine` or `engine`: that engine is the chart module's
//!   own child.
//! * `Chart`, a unit struct for the chart, and `impl engine::Tables for Chart`,
//!   delegating to the module's tables.
//! * An alias for each engine type of the module's surface, at `Chart`
//!   (`pub type Config = engine::Config<Chart>;`, and `Limits`, `StepResult`,
//!   `StepError<E>`, `Micro`, `Context<'a>`, `ActionKind` and the others),
//!   chart-independent types included (`pub type Outcome = engine::Outcome;`),
//!   and `pub use engine::{ConfigError, Guards};`. A caller names each type
//!   through the chart module, as in an embedded one. Aliases stand where a
//!   `pub use` would: a `pub use` of an item a private chart module does not
//!   use is an unused import under `-D warnings`.
//! * `guard_fn`, building the engine's `GuardFn` for `Chart`, word for word
//!   the embedded `guard_fn`: a caller's closures need no parameter types.
//! * A compile-time assertion that the module and its engine agree on
//!   [`CodegenOptions::with_derive_serde`].
//!
//! What a caller writes differently:
//!
//! * `impl Guards<Chart> for MyGuards`, not `impl Guards for MyGuards`.
//! * A `use` of an engine enum's variant names the engine module,
//!   `use engine::Outcome::Taken;`, not `use chart::Outcome::Taken;`: an
//!   alias is no module. `Outcome::Taken` in an expression or a pattern reads
//!   as in an embedded module.
//!
//! `Limits::default()`, the typed view, `Config::of_leaf`, the snapshot form
//! and `transition_with_actions` keep their shape. Each value prints with
//! `{:?}` as in the embedded module (the `chart` field of `Limits` and
//! `Config` is not printed). One function generic over `C: engine::Tables`
//! steps any chart module of the engine through `engine::Config<C>`.
//!
//! Constraints:
//!
//! * The engine and its chart modules live in one crate. Engine items a chart
//!   module reaches and a caller does not (`Row`, `ROOT`, `TARGETLESS`,
//!   `active_child`, `descriptor_matches`, `DERIVE_SERDE`) are
//!   `#[doc(hidden)] pub`; the fields of `Row` and `Config` a chart module
//!   reads are `pub(crate)`.
//! * Every chart module of one engine is generated with the engine's
//!   `derive_serde`; only then does `ConfigError` hold `SnapshotMismatch`. A
//!   chart module generated otherwise fails to compile with a message naming
//!   the option.
//! * The engine module keeps every promise of
//!   [Using the module](#using-the-module): the floor in both editions, the
//!   standard library only (its snapshot form holds no serde type),
//!   `-D warnings`, Clippy's default lints, the three allowed lints and the
//!   `rustfmt` layout, bare and wrapped.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt::{self, Write as _};

use compact_str::CompactString;

use crate::model::StateKind;
use crate::resolve::{IrError, IrIndex, ResolveLimits, ResolvedChart, ResolvedTransition, StateId};

mod actions;
mod content;
mod emit;
mod engine;
mod names;
mod template;

use names::{Namer, ident, screaming};

/// The oldest Rust release that compiles a generated module, in edition 2021
/// and in edition 2024. The header of every module names it.
pub const GENERATED_CODE_MIN_RUST: &str = "1.85.0";

/// The default bound on the size of a generated module, in bytes:
/// [`generate`] refuses a module past it as [`CodegenError::TooLarge`], and
/// [`CodegenOptions::with_max_output_bytes`] sets another.
pub const DEFAULT_MAX_OUTPUT_BYTES: usize = 64 * 1024 * 1024;

/// The most states a chart may have for [`generate`] and [`generate_with`],
/// and the most events and the most guard texts its module names, without
/// [`CodegenOptions::with_derive_serde`]: the size at which a generated
/// module is measured to compile. A larger chart is refused as
/// [`CodegenError::TooLargeToCompile`]; the interpreter runs it, and has no
/// such limit. See [`generate`] for the measurements.
pub const MAX_CHART_SIZE: usize = 18_002;

/// [`MAX_CHART_SIZE`] for a module generated with
/// [`CodegenOptions::with_derive_serde`], whose `State`, `Event` and `Guard`
/// derive serde's traits: the code those derives write grows with the
/// variants, and rustc overflows its stack on it at 18,002 of them.
pub const MAX_CHART_SIZE_WITH_SERDE: usize = 9_002;

/// Options for [`generate`], set through its `with_` methods.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CodegenOptions {
    /// A label for where the chart came from (a file name, say), written into
    /// the header comment of the output.
    source: Option<String>,
    /// The identifier an override gives a chart text, by namespace and text.
    names: BTreeMap<(Namespace, CompactString), CompactString>,
    /// The name of the `pub mod` block that wraps the output, if any.
    module: Option<CompactString>,
    /// The bound on the size of the output, `None` for
    /// [`DEFAULT_MAX_OUTPUT_BYTES`].
    max_output_bytes: Option<usize>,
    /// Where the chart's states and transitions stand in its XML source.
    #[cfg(feature = "xml")]
    spans: Option<crate::parse::xml::SpanTable>,
    /// The default bounds the module writes, `None` for the interpreter's:
    /// microsteps, actions and queued internal events.
    max_microsteps: Option<usize>,
    max_actions: Option<usize>,
    max_queued_events: Option<usize>,
    /// Whether to derive serde on `State`, `Event` and `Guard` and write the
    /// snapshot form of `Config`.
    derive_serde: bool,
    /// Where the module's engine is: written into it, or shared.
    engine: EngineMode,
}

/// Where the engine of a generated module is, set by [`CodegenOptions::with_engine`].
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum EngineMode {
    /// The engine is written into every module, after its tables: each module stands
    /// alone. The default.
    #[default]
    Embedded,
    /// The engine is one module, which [`generate_engine`] writes, shared by the chart
    /// modules of one crate; each chart module reaches it at this Rust path, such as
    /// `super::engine` when the engine module is its sibling, `self::engine` when it is
    /// the chart module's own child, or `crate::charts::engine`.
    /// [`generate`] refuses a path that is not a Rust path as
    /// [`CodegenError::InvalidEnginePath`].
    Shared(CompactString),
}

impl CodegenOptions {
    /// The same options with a source label.
    pub fn with_source(mut self, source: impl Into<String>) -> Self {
        self.source = Some(source.into());
        self
    }

    /// The same options with `bytes` as the bound on the size of the
    /// generated module, in place of [`DEFAULT_MAX_OUTPUT_BYTES`]: a module
    /// past it is refused as [`CodegenError::TooLarge`].
    pub fn with_max_output_bytes(mut self, bytes: usize) -> Self {
        self.max_output_bytes = Some(bytes);
        self
    }

    /// The same options with the spans of the XML source the chart was read
    /// from ([`parse_xml_with`](crate::parse::xml::parse_xml_with)): the doc
    /// comment of each `State` and `Transition` variant then cites the line
    /// it was read from, after the source label of
    /// [`with_source`](Self::with_source).
    #[cfg(feature = "xml")]
    pub fn with_spans(mut self, spans: crate::parse::xml::SpanTable) -> Self {
        self.spans = Some(spans);
        self
    }

    /// The same options with `bound` as the module's `MAX_MICROSTEPS`, the
    /// default `Limits::max_microsteps` of its engine, in place of the
    /// interpreter's default of 1,000.
    pub fn with_max_microsteps(mut self, bound: usize) -> Self {
        self.max_microsteps = Some(bound);
        self
    }

    /// The same options with `bound` as the module's `MAX_ACTIONS`, in place
    /// of the interpreter's default of 100,000.
    pub fn with_max_actions(mut self, bound: usize) -> Self {
        self.max_actions = Some(bound);
        self
    }

    /// The same options with `bound` as the module's `MAX_QUEUED_EVENTS`, in
    /// place of the interpreter's default of 10,000.
    pub fn with_max_queued_events(mut self, bound: usize) -> Self {
        self.max_queued_events = Some(bound);
        self
    }

    /// The same options deriving, when `on`, `serde::Serialize` and
    /// `serde::Deserialize` on `State`, `Event` and `Guard`, and writing the
    /// snapshot form of `Config` (`Snapshot`, `Config::snapshot` and
    /// `Config::restore`); the module then depends on `serde` with its
    /// `derive` feature. Off by default, so that the module depends on the
    /// standard library alone.
    pub fn with_derive_serde(mut self, on: bool) -> Self {
        self.derive_serde = on;
        self
    }

    /// The same options with the engine where `mode` puts it: written into the module,
    /// [`EngineMode::Embedded`], the default; or shared, [`EngineMode::Shared`], in one
    /// module that [`generate_engine`] writes, so that the chart modules of one crate
    /// share one engine and one generic function steps any of them. See
    /// [Shared mode](self#shared-mode).
    pub fn with_engine(mut self, mode: EngineMode) -> Self {
        self.engine = mode;
        self
    }

    /// The default limits the module writes: microsteps, actions and queued
    /// internal events, the interpreter's unless the options set others.
    fn limits(&self) -> [usize; 3] {
        [
            self.max_microsteps.unwrap_or(1_000),
            self.max_actions.unwrap_or(100_000),
            self.max_queued_events.unwrap_or(10_000),
        ]
    }

    /// The bound on the size of the output.
    fn max_output_bytes(&self) -> usize {
        self.max_output_bytes.unwrap_or(DEFAULT_MAX_OUTPUT_BYTES)
    }

    /// The citation of a line of the source: `<source>:<line>`, or
    /// `line <line>` without a source label.
    #[cfg(feature = "xml")]
    fn cite(&self, line: usize) -> String {
        match &self.source {
            Some(source) => format!("{source}:{line}"),
            None => format!("line {line}"),
        }
    }

    /// Where each state and each row of `ir` was read from, when the options
    /// hold the spans of the source.
    #[cfg(feature = "xml")]
    fn cites(&self, ir: &ResolvedChart) -> (Vec<Option<String>>, Vec<Option<String>>) {
        let Some(spans) = &self.spans else {
            return (
                vec![None; ir.states.len()],
                vec![None; ir.transitions.len()],
            );
        };
        let states = (0..ir.states.len())
            .map(|i| spans.state(state_at(i)).map(|s| self.cite(s.line)))
            .collect();
        let rows = (0..ir.transitions.len())
            .map(|id| {
                let id = crate::resolve::TransitionId::new(u32::try_from(id).unwrap_or(u32::MAX));
                spans.transition(id).map(|s| self.cite(s.line))
            })
            .collect();
        (states, rows)
    }

    /// Where each state and each row of `ir` was read from: nowhere, without
    /// the reader of XML.
    #[cfg(not(feature = "xml"))]
    fn cites(&self, ir: &ResolvedChart) -> (Vec<Option<String>>, Vec<Option<String>>) {
        (
            vec![None; ir.states.len()],
            vec![None; ir.transitions.len()],
        )
    }

    /// The same options with the output wrapped in `pub mod <name> { .. }`,
    /// its header comment before the block. `name` is an ASCII lowercase
    /// letter, then ASCII lowercase letters, digits and underscores, and not
    /// a keyword; any other is refused as [`CodegenError::InvalidOverride`]
    /// in [`Namespace::Module`].
    pub fn with_module(mut self, name: impl Into<CompactString>) -> Self {
        self.module = Some(name.into());
        self
    }

    /// The same options with `ident` as the identifier of the state `id`: its
    /// `State` variant, and the base of its `ENTRY_` and `EXIT_` constants.
    /// `ident` is an ASCII capital letter, then ASCII letters and digits, and
    /// neither `Self` nor `ALL`; any other is refused as
    /// [`CodegenError::InvalidOverride`]. An override for an id the chart
    /// does not hold is not used.
    pub fn with_state_name(
        self,
        id: impl Into<CompactString>,
        ident: impl Into<CompactString>,
    ) -> Self {
        self.with_name(Namespace::State, id.into(), ident.into())
    }

    /// The same options with `ident` as the identifier of the event `name`,
    /// its `Event` variant, under the rule of
    /// [`with_state_name`](Self::with_state_name).
    pub fn with_event_name(
        self,
        name: impl Into<CompactString>,
        ident: impl Into<CompactString>,
    ) -> Self {
        self.with_name(Namespace::Event, name.into(), ident.into())
    }

    /// The same options with `ident` as the identifier of the guard `text`,
    /// its `Guard` variant, under the rule of
    /// [`with_state_name`](Self::with_state_name). The text is the guard's
    /// as the IR's guard table holds it, trimmed.
    pub fn with_guard_name(
        self,
        text: impl Into<CompactString>,
        ident: impl Into<CompactString>,
    ) -> Self {
        self.with_name(Namespace::Guard, text.into(), ident.into())
    }

    fn with_name(
        mut self,
        namespace: Namespace,
        text: CompactString,
        ident: CompactString,
    ) -> Self {
        self.names.insert((namespace, text), ident);
        self
    }

    /// The override of `text` in `namespace`, if one is given. The entry
    /// and exit constants take the state's.
    fn name_of(&self, namespace: Namespace, text: &str) -> Option<&str> {
        let namespace = match namespace {
            Namespace::EntryConstant | Namespace::ExitConstant => Namespace::State,
            other => other,
        };
        self.names
            .get(&(namespace, CompactString::from(text)))
            .map(CompactString::as_str)
    }
}

/// A namespace of the generated module: within one, two chart texts never
/// give one identifier.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Namespace {
    /// The `State` enum, named by state id.
    State,
    /// The `Event` enum, named by event name.
    Event,
    /// The `Guard` enum, named by guard text.
    Guard,
    /// The `ENTRY_` constants, named by state id.
    EntryConstant,
    /// The `EXIT_` constants, named by state id.
    ExitConstant,
    /// The module the output is wrapped in.
    Module,
}

impl Namespace {
    /// What an override of this namespace must be.
    fn rule(self) -> &'static str {
        match self {
            Namespace::Module => {
                "an ASCII lowercase letter followed by ASCII lowercase letters, digits and \
                 underscores, other than a keyword"
            }
            _ => {
                "an ASCII capital letter followed by ASCII letters and digits, other than \
                 `Self` and `ALL`"
            }
        }
    }

    /// The items of this namespace, in the plural, as a refusal for their
    /// number names them.
    fn plural(self) -> &'static str {
        match self {
            Namespace::State => "states",
            Namespace::Event => "events",
            Namespace::Guard => "guard texts",
            Namespace::EntryConstant => "entry constants",
            Namespace::ExitConstant => "exit constants",
            Namespace::Module => "modules",
        }
    }

    /// The option of [`CodegenOptions`] that names a text of this namespace.
    fn option(self) -> &'static str {
        match self {
            Namespace::State | Namespace::EntryConstant | Namespace::ExitConstant => {
                "CodegenOptions::with_state_name"
            }
            Namespace::Event => "CodegenOptions::with_event_name",
            Namespace::Guard => "CodegenOptions::with_guard_name",
            Namespace::Module => "CodegenOptions::with_module",
        }
    }
}

impl fmt::Display for Namespace {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Namespace::State => "state",
            Namespace::Event => "event",
            Namespace::Guard => "guard",
            Namespace::EntryConstant => "entry constant",
            Namespace::ExitConstant => "exit constant",
            Namespace::Module => "module",
        })
    }
}

/// Why a chart cannot be generated.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CodegenError {
    /// The resolved chart breaks a rule of [`ResolvedChart::check`], which
    /// [`generate`] applies before anything else; the refusal says which.
    #[error("invalid resolved chart: {0}")]
    Ir(#[from] IrError),
    /// Two chart texts give one identifier in a namespace; an override for
    /// either names it apart.
    #[error(
        "the {namespace} texts {first:?} and {second:?} both give the identifier `{ident}`; \
         name one of them with {}",
        .namespace.option()
    )]
    NameCollision {
        /// The namespace both identifiers would live in.
        namespace: Namespace,
        /// The identifier both texts give.
        ident: CompactString,
        /// The text that was named first, in the order of the IR's tables.
        first: CompactString,
        /// The text refused.
        second: CompactString,
    },
    /// A chart text gives no identifier: it holds a character beyond ASCII,
    /// no ASCII letter or digit, or it gives `Self` or `ALL`; an override
    /// names it.
    #[error(
        "the {namespace} text {text:?} gives no Rust identifier; name it with {}",
        .namespace.option()
    )]
    NoIdentifier {
        /// The namespace the identifier would live in.
        namespace: Namespace,
        /// The text.
        text: CompactString,
    },
    /// An override is not an identifier the generated module can use: an
    /// ASCII capital letter, then ASCII letters and digits, neither `Self`
    /// nor `ALL`; for [`Namespace::Module`], an ASCII lowercase letter, then
    /// ASCII lowercase letters, digits and underscores, not a keyword.
    #[error(
        "the override `{ident}` for a {namespace} is not {}",
        .namespace.rule()
    )]
    InvalidOverride {
        /// The namespace of the override.
        namespace: Namespace,
        /// The override.
        ident: CompactString,
    },
    /// The path of [`EngineMode::Shared`] is not a Rust path a chart module can reach
    /// its engine at and name it by: segments joined by `::`, the first `crate`, `self`,
    /// `super` or an identifier, a `super` after `self` or `super`, every other one an
    /// identifier that is not a keyword, the last one an identifier, or the path `crate`
    /// alone.
    #[error(
        "the engine path {path:?} is not a Rust path such as `super::engine`; give \
         EngineMode::Shared the path at which the chart module reaches its engine"
    )]
    InvalidEnginePath {
        /// The path.
        path: CompactString,
    },
    /// The chart has more states, events or guard texts than
    /// [`MAX_CHART_SIZE`], or [`MAX_CHART_SIZE_WITH_SERDE`] with
    /// [`CodegenOptions::with_derive_serde`], the size at which a generated
    /// module is measured to compile; the interpreter runs such a chart.
    #[error(
        "the chart has {count} {}, past the {limit} at which a generated module is measured \
         to compile; run a larger chart in the interpreter",
        .namespace.plural()
    )]
    TooLargeToCompile {
        /// What the chart has too many of: [`Namespace::State`] for its
        /// states, [`Namespace::Event`] for the events its module names,
        /// [`Namespace::Guard`] for its guard texts.
        namespace: Namespace,
        /// How many the chart has.
        count: usize,
        /// The limit, [`MAX_CHART_SIZE`] or [`MAX_CHART_SIZE_WITH_SERDE`].
        limit: usize,
    },
    /// The generated module is past the bound on its size;
    /// [`CodegenOptions::with_max_output_bytes`] raises it.
    #[error(
        "the generated module is {bytes} bytes, past the bound of {limit}; raise it with \
         CodegenOptions::with_max_output_bytes"
    )]
    TooLarge {
        /// The size of the module, in bytes.
        bytes: usize,
        /// The bound it passed.
        limit: usize,
    },
}

/// Generate the source of a Rust module from `ir`.
///
/// It checks `ir` first with [`ResolvedChart::check`] and returns the first
/// refusal as [`CodegenError::Ir`]; a chart that [`resolve`](crate::resolve())
/// built always passes the check. The check applies the default depth limit,
/// [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH): a chart that
/// [`resolve_with`](crate::resolve_with) built deeper goes through
/// [`generate_with`] under the same limits. It then names every state, event and guard
/// by the rule of [Identifiers](self#identifiers) and refuses a text that
/// gives no identifier or one another text gives.
///
/// See the [module documentation](self) for what the module holds. The result
/// is deterministic: the same IR and options give the same bytes. A module
/// past the bound on its size, [`DEFAULT_MAX_OUTPUT_BYTES`] unless
/// [`CodegenOptions::with_max_output_bytes`] sets another, is refused as
/// [`CodegenError::TooLarge`].
///
/// The module's tables are constants read by functions of a fixed size, so
/// no table of the module is a `match` that grows with the chart. Its typed
/// view holds a type per composite state, with a variant per child of a
/// compound state and a field per region of a parallel state and per history
/// state, and the functions of those types grow with the children, regions
/// and history states they hold; with
/// [`CodegenOptions::with_derive_serde`], so do the derives of `State`,
/// `Event` and `Guard`. So a chart of more than [`MAX_CHART_SIZE`] states,
/// events or guard texts, or more than [`MAX_CHART_SIZE_WITH_SERDE`] with
/// serde, is refused as [`CodegenError::TooLargeToCompile`]; the interpreter
/// runs it, and has no such limit. Each limit is the size measured to
/// compile in the shapes that put the most of a chart into one type, every
/// state with a row of an event and a guard of its own: a compound state of
/// atomic children, a parallel state of atomic regions, and a compound state
/// of one atomic child and history states. Measured with rustc 1.100 on its
/// default stack, without optimisation, as a library, in wall time on one
/// machine while other builds ran beside it: at 18,002 states without serde,
/// each compiled in 132 to 160 seconds with at most 10.3 GB of memory; at
/// 9,002 states with serde, each in 65 to 70 seconds with at most 5.1 GB; at
/// 18,002 states with serde, rustc overflowed its stack on each.
///
/// A chart built in code, with a state that names its own identifier:
///
/// ```rust
/// use scxml::codegen::{CodegenOptions, generate};
/// use scxml::{State, Statechart, Transition, resolve};
///
/// let mut idle = State::atomic("idle");
/// idle.transitions.push(Transition::new("start", "running"));
/// let chart = Statechart::new("idle", vec![idle, State::atomic("running")]);
/// let ir = resolve(&chart).unwrap();
/// let opts = CodegenOptions::default().with_state_name("running", "Busy");
/// let source = generate(&ir, &opts).unwrap();
/// assert!(source.contains("pub enum State {"));
/// assert!(source.contains("    Idle,"));
/// assert!(source.contains("    Busy,"));
/// assert!(source.contains(r#"const NAME_OF: &[&str] = &["start"];"#));
/// ```
pub fn generate(ir: &ResolvedChart, opts: &CodegenOptions) -> Result<String, CodegenError> {
    generate_with(ir, opts, &ResolveLimits::default())
}

/// [`generate`] under `limits`: the check of `ir`,
/// [`ResolvedChart::check_with`], applies their depth limit, so that a chart
/// that [`resolve_with`](crate::resolve_with) built deeper than the default
/// can be generated. The limits give the check its depth and nothing else, as
/// they do for [`check_with`](ResolvedChart::check_with); the module is the
/// one [`generate`] writes for a chart within the default depth, and its
/// engine walks the states of every depth with no recursion.
///
/// ```rust
/// use scxml::codegen::{CodegenOptions, CodegenError, generate, generate_with};
/// use scxml::{Depth, ResolveLimits, State, Statechart, resolve_with};
///
/// // A chain of 101 states, each the only child of the one before: the
/// // deepest stands at depth 100.
/// let mut state = State::atomic("s100");
/// for i in (0..100).rev() {
///     state = State::compound(format!("s{i}"), format!("s{}", i + 1), vec![state]);
/// }
/// let chart = Statechart::new("s0", vec![state]);
/// let limits = ResolveLimits::default().with_max_depth(Depth::new(100).unwrap());
/// let ir = resolve_with(&chart, &limits).unwrap();
/// let opts = CodegenOptions::default();
/// assert!(matches!(generate(&ir, &opts), Err(CodegenError::Ir(_))));
/// let source = generate_with(&ir, &opts, &limits).unwrap();
/// assert!(source.contains("    S100,"));
/// ```
pub fn generate_with(
    ir: &ResolvedChart,
    opts: &CodegenOptions,
    limits: &ResolveLimits,
) -> Result<String, CodegenError> {
    ir.check_with(limits)?;
    within_size(ir, opts)?;
    let chart = Chart::new(ir, opts)?;
    let mut out = String::new();
    chart.header(&mut out, opts);
    out.push('\n');
    let mut body = String::new();
    chart.prelude(&mut body);
    chart.vocabularies(&mut body);
    chart.actions(&mut body);
    chart.descriptors(&mut body);
    chart.tables(&mut body);
    chart.rows(&mut body);
    chart.transition(&mut body);
    match chart.engine {
        None => {
            let how = chart.render();
            body.push_str(&template::render(actions::TYPES, how));
            body.push_str(&template::render(engine::ENGINE, how));
            body.push_str(&template::render(engine::GUARD_FN, how));
            body.push_str(&template::render(engine::ENGINE_REST, how));
        }
        Some(_) => chart.shared_tail(&mut body),
    }
    finish(out, &body, chart.module.as_deref(), opts.max_output_bytes())
}

/// Refuse a chart with more states, events or guard texts than
/// [`MAX_CHART_SIZE`], or [`MAX_CHART_SIZE_WITH_SERDE`] when `opts` derive
/// serde. The events are those the module names: the catalogue, and each
/// event the chart raises for itself that the catalogue lacks.
fn within_size(ir: &ResolvedChart, opts: &CodegenOptions) -> Result<(), CodegenError> {
    let limit = if opts.derive_serde {
        MAX_CHART_SIZE_WITH_SERDE
    } else {
        MAX_CHART_SIZE
    };
    let catalogued: BTreeSet<&str> = ir.events.iter().map(CompactString::as_str).collect();
    let raised = ir
        .internal_events
        .iter()
        .filter(|e| !catalogued.contains(e.as_str()))
        .count();
    for (namespace, count) in [
        (Namespace::State, ir.states.len()),
        (Namespace::Event, catalogued.len() + raised),
        (Namespace::Guard, ir.guards.len()),
    ] {
        if count > limit {
            return Err(CodegenError::TooLargeToCompile {
                namespace,
                count,
                limit,
            });
        }
    }
    Ok(())
}

/// Generate the engine module that the chart modules generated with
/// [`EngineMode::Shared`] share: the engine of [`generate`]'s modules, generic over a
/// `Tables` trait that each such chart module implements for its `Chart`, with the
/// action descriptors and every engine type of a chart module's surface.
///
/// It reads [`CodegenOptions::with_derive_serde`], which must be the option every chart
/// module of the engine was generated with (a chart module that differs fails to compile,
/// naming the option), [`CodegenOptions::with_module`] and
/// [`CodegenOptions::with_max_output_bytes`], and nothing of a chart. Its header names the
/// floor and what it depends on, the standard library only, as a chart module's does. See
/// [Shared mode](self#shared-mode).
///
/// ```rust
/// use scxml::codegen::{CodegenOptions, EngineMode, generate, generate_engine};
/// use scxml::{State, Statechart, Transition, resolve};
///
/// let mut idle = State::atomic("idle");
/// idle.transitions.push(Transition::new("start", "running"));
/// let chart = Statechart::new("idle", vec![idle, State::atomic("running")]);
/// let ir = resolve(&chart).unwrap();
/// let opts = CodegenOptions::default().with_engine(EngineMode::Shared("super::engine".into()));
/// let engine = generate_engine(&opts).unwrap();
/// let module = generate(&ir, &opts).unwrap();
/// assert!(engine.contains("pub trait Tables"));
/// assert!(module.contains("impl engine::Tables for Chart {"));
/// ```
pub fn generate_engine(opts: &CodegenOptions) -> Result<String, CodegenError> {
    let module = module_name(opts)?;
    let mut out = String::new();
    out.push_str("// @generated by the scxml crate's code generator; do not edit.\n//\n");
    out.push_str(
        "// engine:      shared by the chart modules of one crate, generated in shared mode\n",
    );
    let form = if opts.derive_serde {
        "with the snapshot form; every chart module derives serde"
    } else {
        "without the snapshot form; no chart module derives serde"
    };
    let _ = writeln!(out, "// snapshot:    {form}");
    let _ = writeln!(out, "{}", emit::floor_line(false));
    out.push('\n');
    let mut body = String::new();
    body.push_str("use std::collections::{BTreeMap, BTreeSet, VecDeque};\n");
    body.push_str("use std::marker::PhantomData;\n\n");
    let how = template::Render {
        mode: template::Mode::Shared,
        serde: opts.derive_serde,
    };
    body.push_str(&template::render(actions::TYPES, how));
    body.push_str(&template::render(engine::ENGINE, how));
    body.push_str(&template::render(engine::ENGINE_REST, how));
    finish(out, &body, module.as_deref(), opts.max_output_bytes())
}

/// The module of `header` and `body`, the body wrapped in `pub mod <module>` when the
/// options name one, or its refusal past `limit` bytes.
fn finish(
    mut out: String,
    body: &str,
    module: Option<&str>,
    limit: usize,
) -> Result<String, CodegenError> {
    match module {
        None => out.push_str(body),
        Some(name) => {
            // Every line four columns in; the tables were laid out four
            // columns narrower, and the engine's lines leave the room.
            let _ = writeln!(out, "pub mod {name} {{");
            for line in body.lines() {
                if !line.is_empty() {
                    out.push_str("    ");
                    out.push_str(line);
                }
                out.push('\n');
            }
            out.push_str("}\n");
        }
    }
    if out.len() > limit {
        return Err(CodegenError::TooLarge {
            bytes: out.len(),
            limit,
        });
    }
    Ok(out)
}

/// The name of the module the options wrap the output in, or its refusal.
fn module_name(opts: &CodegenOptions) -> Result<Option<String>, CodegenError> {
    match &opts.module {
        Some(name) if !is_module_name(name) => Err(CodegenError::InvalidOverride {
            namespace: Namespace::Module,
            ident: name.clone(),
        }),
        other => Ok(other.as_ref().map(|n| n.to_string())),
    }
}

/// The keywords of Rust, strict and reserved, in every edition.
const KEYWORDS: [&str; 51] = [
    "abstract", "as", "async", "await", "become", "box", "break", "const", "continue", "crate",
    "do", "dyn", "else", "enum", "extern", "false", "final", "fn", "for", "gen", "if", "impl",
    "in", "let", "loop", "macro", "match", "mod", "move", "mut", "override", "priv", "pub", "ref",
    "return", "self", "static", "struct", "super", "trait", "true", "try", "type", "typeof",
    "union", "unsafe", "unsized", "use", "virtual", "where", "while",
];

/// Whether `path` is a Rust path at which a chart module reaches its engine and names it
/// in a `use`, by the rule of [`CodegenError::InvalidEnginePath`].
fn is_engine_path(path: &str) -> bool {
    if path == "crate" {
        return true;
    }
    let segments: Vec<&str> = path.split("::").collect();
    let mut lead = true;
    for (i, &s) in segments.iter().enumerate() {
        let last = i + 1 == segments.len();
        match s {
            "crate" if i == 0 && !last => lead = false,
            "self" if i == 0 && !last => {}
            "super" if lead && !last => {}
            _ if is_identifier(s) => lead = false,
            _ => return false,
        }
    }
    true
}

/// Whether `s` is a Rust identifier that is not a keyword: an ASCII letter or `_`, then
/// ASCII letters, digits and underscores, other than `_` alone.
fn is_identifier(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes
        .next()
        .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && s != "_"
        && !KEYWORDS.contains(&s)
}

/// Whether `name` may name the module the output is wrapped in: an ASCII
/// lowercase letter, then ASCII lowercase letters, digits and underscores,
/// and not a keyword.
fn is_module_name(name: &str) -> bool {
    let mut bytes = name.bytes();
    bytes.next().is_some_and(|b| b.is_ascii_lowercase())
        && bytes.all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
        && !KEYWORDS.contains(&name)
}

/// One row of a leaf's priority list, with the positions the tables use.
#[derive(Clone)]
struct RowFacts<'a> {
    t: &'a ResolvedTransition,
    /// The row's position in the transition table, its `TransitionId`.
    id: usize,
    source: usize,
    entry: Vec<usize>,
}

/// The id of the state at position `i`.
fn state_at(i: usize) -> StateId {
    StateId::new(u32::try_from(i).unwrap_or(u32::MAX))
}

/// The leaf a row enters, `None` for a targetless row, or `Err` when its
/// entry set holds more or fewer than one leaf.
fn target_leaf(is_leaf: &[bool], r: &RowFacts<'_>) -> Result<Option<usize>, ()> {
    if matches!(r.t.exit_entry.domain, crate::resolve::Domain::Targetless) {
        return Ok(None);
    }
    let mut leaves = r.entry.iter().copied().filter(|&i| {
        note_leaf_read();
        is_leaf.get(i).copied().unwrap_or(false)
    });
    match (leaves.next(), leaves.next()) {
        (Some(one), None) => Ok(Some(one)),
        _ => Err(()),
    }
}

// The work of generation a test counts on this thread: the row facts built
// and the leaf flags read.
#[cfg(test)]
thread_local! {
    pub(crate) static WORK: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
}

#[cfg(test)]
fn note_row_fact() {
    WORK.with(|w| w.set((w.get().0 + 1, w.get().1)));
}

#[cfg(not(test))]
fn note_row_fact() {}

#[cfg(test)]
fn note_leaf_read() {
    WORK.with(|w| w.set((w.get().0, w.get().1 + 1)));
}

#[cfg(not(test))]
fn note_leaf_read() {}

// The probes of the search for internal events a row takes, and of the
// catalogue for the internal events it lacks, a test counts on this thread.
#[cfg(test)]
thread_local! {
    pub(crate) static FOLLOW_UP_PROBES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    pub(crate) static CATALOGUE_PROBES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_follow_up_probe() {
    FOLLOW_UP_PROBES.with(|v| v.set(v.get() + 1));
}

#[cfg(not(test))]
fn note_follow_up_probe() {}

#[cfg(test)]
fn note_catalogue_probe() {
    CATALOGUE_PROBES.with(|v| v.set(v.get() + 1));
}

#[cfg(not(test))]
fn note_catalogue_probe() {}

/// Whether a step of the chart may take more than its first microstep: it
/// has an eventless row without a delay, or a row whose descriptors match an
/// internal event: the event of a top-level `<raise>` or of a top-level send
/// the engine queues, or a `done.state.<id>` that entering a final state
/// queues: its parent's, and each parallel ancestor's above it while every
/// state between is a parallel state.
fn follow_ups(ir: &ResolvedChart) -> bool {
    // An eventless row with a delay waits for its timer: no step takes it.
    if ir
        .transitions
        .iter()
        .any(|t| t.descriptors.is_empty() && t.delay.is_none())
    {
        return true;
    }
    let mut internal: Vec<String> = ir
        .actions
        .iter()
        .filter_map(|a| content::queued_event(a).map(|e| e.to_string()))
        .collect();
    // The states whose done event is listed. A walk that reaches one of them
    // stops, because the walk above it has been made.
    let mut listed: BTreeSet<usize> = BTreeSet::new();
    for s in ir.states.iter().filter(|s| s.kind == StateKind::Final) {
        let mut above = s.parent;
        let mut parent = true;
        while let Some((id, state)) = above.and_then(|a| ir.state(a).map(|state| (a, state))) {
            if (!parent && state.kind != StateKind::Parallel) || !listed.insert(id.index()) {
                break;
            }
            internal.push(format!("done.state.{}", state.id));
            above = state.parent;
            parent = false;
        }
    }
    // A descriptor matches a name when it is the name or a part of it that
    // ends before a `.`: each descriptor is one lookup among those parts.
    let mut taken: HashSet<&str> = HashSet::new();
    for name in &internal {
        let parts = name
            .match_indices('.')
            .filter_map(|(i, _)| name.get(..i))
            .chain(std::iter::once(name.as_str()));
        for part in parts {
            note_follow_up_probe();
            taken.insert(part);
        }
    }
    ir.transitions.iter().any(|t| {
        t.descriptors.iter().any(|d| {
            note_follow_up_probe();
            match d.name() {
                Some(name) => taken.contains(name),
                None => !internal.is_empty(),
            }
        })
    })
}

struct Chart<'a> {
    ir: &'a ResolvedChart,
    index: IrIndex<'a>,
    leaves: Vec<usize>,
    state_names: Vec<String>,
    /// The identifier of each state that can be active, `Node`'s variants;
    /// empty for a history state.
    node_names: Vec<String>,
    event_names: Vec<String>,
    /// The text of each `Event` variant: the catalogue, then the internal
    /// events it lacks.
    event_texts: Vec<String>,
    guard_names: Vec<String>,
    /// The name of each state's `ENTRY_` constant, `None` for a state with
    /// no entry action.
    entry_names: Vec<Option<String>>,
    /// The name of each state's `EXIT_` constant, `None` for a state with no
    /// exit action.
    exit_names: Vec<Option<String>>,
    /// The name of the module the output is wrapped in, if any.
    module: Option<String>,
    /// The path of the shared engine, `None` when the engine is written into the module.
    engine: Option<String>,
    /// The chart's fingerprint, in hex.
    fingerprint: String,
    /// The facts of every row, by its position in the transition table.
    facts: Vec<RowFacts<'a>>,
    /// The rows of each leaf, in the order of `leaves`, as positions in
    /// `facts`: its own, then those of its ancestors, nearest first.
    leaf_rows: Vec<Vec<usize>>,
    /// Whether every configuration of the chart has one leaf and the leaf a
    /// row enters is known without the configuration, so that `transition`
    /// is emitted.
    sequential: bool,
    /// Whether a step may take more than its first microstep: the chart has
    /// an eventless row, or a row that an internal event matches.
    follow_ups: bool,
    /// Where each state was read from, `<source>:<line>`, when the options
    /// hold the spans of the source.
    state_cites: Vec<Option<String>>,
    /// Where each row was read from.
    row_cites: Vec<Option<String>>,
    /// The default limits the module writes.
    limits: [usize; 3],
    /// Whether serde is derived and the snapshot form written.
    serde: bool,
    /// For each action of the action table, whether a plain call refuses it
    /// ([`content::marking`]).
    marked: Vec<bool>,
}

impl<'a> Chart<'a> {
    /// The facts of a chart that [`ResolvedChart::check`] accepted, so every
    /// position it holds is inside the table it indexes, with the name of
    /// every item the module declares, or the refusal of the first text that
    /// cannot be named.
    fn new(ir: &'a ResolvedChart, opts: &CodegenOptions) -> Result<Self, CodegenError> {
        let module = module_name(opts)?;
        let engine = match &opts.engine {
            EngineMode::Embedded => None,
            EngineMode::Shared(path) if is_engine_path(path) => Some(path.to_string()),
            EngineMode::Shared(path) => {
                return Err(CodegenError::InvalidEnginePath { path: path.clone() });
            }
        };
        let mut leaves = Vec::new();
        let mut namer = Namer::new(Namespace::State);
        let mut state_names = vec![String::new(); ir.states.len()];
        for (i, s) in ir.states.iter().enumerate() {
            if matches!(s.kind, StateKind::Atomic | StateKind::Final) {
                leaves.push(i);
                state_names[i] = namer.name(&s.id, opts.name_of(Namespace::State, &s.id))?;
            }
        }
        // The catalogue, then each internal event the catalogue lacks, so
        // that every event the chart raises for itself names a variant. Both
        // lists are sorted and without repeats, so one walk of the catalogue
        // beside the internal events finds those it lacks.
        let mut catalogue = ir.events.iter().map(CompactString::as_str).peekable();
        let lacking = ir.internal_events.iter().filter(|e| {
            while catalogue
                .next_if(|c| {
                    note_catalogue_probe();
                    *c < e.as_str()
                })
                .is_some()
            {}
            catalogue.peek() != Some(&e.as_str())
        });
        let event_texts: Vec<String> = ir
            .events
            .iter()
            .chain(lacking)
            .map(|e| e.to_string())
            .collect();
        let mut namer = Namer::new(Namespace::Event);
        let event_names = event_texts
            .iter()
            .map(|e| namer.name(e, opts.name_of(Namespace::Event, e)))
            .collect::<Result<_, _>>()?;
        let mut namer = Namer::new(Namespace::Guard);
        let guard_names = ir
            .guards
            .iter()
            .map(|g| namer.name(g, opts.name_of(Namespace::Guard, g)))
            .collect::<Result<_, _>>()?;

        // A history state has no actions of its own; every other state with
        // entry or exit actions gets a constant, named after its identifier.
        let mut entry = Namer::new(Namespace::EntryConstant);
        let mut exit = Namer::new(Namespace::ExitConstant);
        let mut entry_names = vec![None; ir.states.len()];
        let mut exit_names = vec![None; ir.states.len()];
        for (i, s) in ir.states.iter().enumerate() {
            if matches!(s.kind, StateKind::History(_)) {
                continue;
            }
            for (namer, prefix, ids, names) in [
                (&mut entry, "ENTRY", &s.on_entry_ids, &mut entry_names),
                (&mut exit, "EXIT", &s.on_exit_ids, &mut exit_names),
            ] {
                if ids.is_empty() {
                    continue;
                }
                let base = if state_names[i].is_empty() {
                    let namespace = namer.namespace();
                    ident(namespace, &s.id, opts.name_of(namespace, &s.id))?
                } else {
                    state_names[i].clone()
                };
                names[i] = Some(namer.claim(&s.id, format!("{prefix}_{}", screaming(&base)))?);
            }
        }
        // Every state that can be active, for `Node` and the typed view:
        // a leaf keeps the identifier of its `State` variant.
        let mut namer = Namer::new(Namespace::State);
        let mut node_names = vec![String::new(); ir.states.len()];
        for (i, s) in ir.states.iter().enumerate() {
            if !matches!(s.kind, StateKind::History(_)) {
                node_names[i] = namer.name(&s.id, opts.name_of(Namespace::State, &s.id))?;
            }
        }
        let index = ir.index();
        let facts: Vec<RowFacts<'a>> = ir
            .transitions
            .iter()
            .enumerate()
            .map(|(id, t)| {
                note_row_fact();
                RowFacts {
                    t,
                    id,
                    source: t.source.index(),
                    entry: t.exit_entry.entry.iter().map(|s| s.index()).collect(),
                }
            })
            .collect();
        let leaf_rows: Vec<Vec<usize>> = leaves
            .iter()
            .map(|&i| {
                ir.effective_transitions(state_at(i))
                    .map(|id| id.index())
                    .filter(|&id| id < facts.len())
                    .collect()
            })
            .collect();
        let mut is_leaf = vec![false; ir.states.len()];
        for &i in &leaves {
            is_leaf[i] = true;
        }
        let sequential = ir
            .states
            .iter()
            .all(|s| !matches!(s.kind, StateKind::Parallel | StateKind::History(_)))
            && facts.iter().all(|r| target_leaf(&is_leaf, r).is_ok());
        let marked = content::marking(&ir.actions);
        let follow_ups = marked.contains(&true) || follow_ups(ir);
        let (state_cites, row_cites) = opts.cites(ir);
        Ok(Self {
            ir,
            index,
            leaves,
            state_names,
            node_names,
            event_names,
            event_texts,
            guard_names,
            entry_names,
            exit_names,
            module,
            engine,
            fingerprint: ir.fingerprint().to_string(),
            facts,
            leaf_rows,
            sequential,
            follow_ups,
            state_cites,
            row_cites,
            limits: opts.limits(),
            serde: opts.derive_serde,
            marked,
        })
    }

    /// The states the state at position `i` enters by default, by the
    /// crate's one default-entry rule; empty for a state that is not
    /// compound.
    fn initial_of(&self, i: usize) -> Vec<usize> {
        crate::resolve::entry_exit::initial_of(&self.index, i)
    }

    /// The compound states of the stored set `entry`, whose row (or the
    /// chart's `initial`) writes `targets`, that the set enters by default,
    /// as Appendix D's `addDescendantStatesToEnter` would, in document order:
    /// a target; a state that the default entry of a compound state of the
    /// set entered by default names (its initial list, or its first child);
    /// and a region of a parallel state of the set below which no such state
    /// lies. A compound state above a target, or between a compound state
    /// entered by default and a deeper state its default entry names, is
    /// entered as an ancestor (`addAncestorStatesToEnter`) and is not. A
    /// history target counts as a target here; what its record or default
    /// enters is noted by the engine's descent. The interpreter notes the
    /// same states at each entry; the set and the targets are the row's, so
    /// the generator notes them once. The set is in document order, so a
    /// state entered by default is met before the states its default entry
    /// names and the regions between, and the walk is linear in the set and
    /// the depth of the states named.
    fn stored_defaults(&self, entry: &[StateId], targets: &[StateId]) -> Vec<usize> {
        let (ir, index) = (self.ir, &self.index);
        let set: BTreeSet<usize> = entry.iter().map(|s| s.index()).collect();
        let written: BTreeSet<usize> = targets.iter().map(|t| t.index()).collect();
        let mut above = BTreeSet::new();
        for &t in targets {
            for a in index.ancestors(t) {
                if !set.contains(&a.index()) || !above.insert(a.index()) {
                    break;
                }
            }
        }
        let mut named = BTreeSet::new();
        let mut by_default = BTreeSet::new();
        for &s in &set {
            if ir.states.get(s).map(|state| state.kind) != Some(StateKind::Compound) {
                continue;
            }
            let parent_kind = index
                .parent(state_at(s))
                .map(StateId::index)
                .filter(|p| set.contains(p))
                .and_then(|p| ir.states.get(p))
                .map(|p| p.kind);
            let defaulted = written.contains(&s)
                || (!above.contains(&s)
                    && (named.contains(&s) || parent_kind == Some(StateKind::Parallel)));
            if !defaulted {
                continue;
            }
            by_default.insert(s);
            for n in self.initial_of(s) {
                named.insert(n);
                for a in index.ancestors(state_at(n)) {
                    if a.index() == s || !set.contains(&a.index()) || !above.insert(a.index()) {
                        break;
                    }
                }
            }
        }
        by_default.into_iter().collect()
    }
}
