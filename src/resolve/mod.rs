//! Semantic resolution: the executable IR of a chart, with positions for names.
//!
//! [`resolve()`] lowers a [`Statechart`] to a [`ResolvedChart`] with its
//! implicit semantics made explicit:
//!
//! * one table of transitions, with the domain and entry set of each (the
//!   exit set follows from the domain);
//! * the default entry of every compound and parallel state;
//! * the default of every history state;
//! * the chart's initial entry;
//! * the event catalog and the events the chart raises for itself;
//! * hierarchy metadata.
//!
//! A state is referred to by its position, a [`StateId`]. A transition is
//! referred to by its position in the table, a [`TransitionId`].
//!
//! `resolve` refuses a chart that the structural checks of validation refuse,
//! and a chart over the bounds of its call ([`ResolveLimits`]). It does not
//! run the later checks of validation: reachability, deadlocks, the semantic
//! rules, the data model.
//!
//! The `Statechart` is the source form (parser output). The `ResolvedChart`
//! is the resolved IR (compiler frontend output), for code generators,
//! runtimes and static analysis.
//!
//! # Canonical ordering
//!
//! Every list in the IR follows one ordering rule. The same chart, parsed
//! twice or from a reformatted document with the same semantics, lowers to an
//! equal [`ResolvedChart`].
//!
//! * **States** (`states`, and each state's `children`): document order, a
//!   depth-first pre-order walk with children in the order written. A
//!   [`StateId`] is a position in `states`.
//! * **Transitions** (`transitions`): document order of the transitions, a
//!   depth-first pre-order walk of the states in which each state's own
//!   transitions, in the order written, stand among its children where
//!   [`Transition::children_before`](crate::Transition::children_before)
//!   places them. A [`TransitionId`] is a position in `transitions`.
//!   Section 3.13 runs the content of a microstep's transitions in this
//!   order, so a transition's place among its state's children is part of
//!   the IR, even where no run depends on it. Each state lists the
//!   transitions it defines itself. [`ResolvedChart::effective_transitions`]
//!   gives a state's transitions in priority order: its own, then its
//!   parent's, then its grandparent's, and so on. The W3C selection
//!   algorithm tries them in this order, so this order is fixed.
//! * **Targets** of a transition and of a history default: document order of
//!   the target states, without duplicates.
//! * **Initial lists** (the chart's `initial` and each state's): as targets,
//!   so `initial="b a"` and `initial="a b"` lower alike.
//! * **Entry sets** and their **history** targets: document order. **Exit
//!   sets**, not stored in the IR: reverse document order (see
//!   [`ExitEntry`]).
//! * **Id lists** (`initial_action_ids`, `on_entry_ids`, `on_exit_ids`, a
//!   transition's and a history default's `action_ids`, an invocation's
//!   `finalize_ids`, a state's `invoke_ids`): the order of the source list as
//!   written. An action written twice is listed twice, both times as its one
//!   entry in the action table.
//! * **Guard and action tables** (`guards`, `actions`): each distinct entry
//!   once, in order of first use in one walk. The walk visits states in
//!   document order. For each state it takes its entry actions, initial
//!   actions, exit actions, the `<finalize>` actions of each invocation, the
//!   history default's actions, then the guard and actions of each
//!   transition the state defines. The chart's `<script>` comes last. An
//!   action's own `<if>` and `<elseif>` conditions come before the guards of
//!   the actions in its branches. The action table holds the top-level
//!   actions of each list, each with the actions it holds.
//! * **Invocation table** (`invokes`): document order of the states, then of
//!   each state's invocations.
//! * **Descriptors** (a transition's `descriptors`): the canonical list of
//!   its `event` attribute, as [`EventDescriptor::parse_list`] builds it.
//!   Repeats are dropped, as is every descriptor that another in the list
//!   subsumes. `*` subsumes every descriptor. A name subsumes each name that
//!   continues it after a `.`: `a` subsumes `a.b`, not `ab`. The rest is
//!   ordered `*` first, then by name. `event="b a a.c"` and `event="a b"`
//!   lower to equal rows and one fingerprint.
//! * **Events** (`events`): the names in every transition's descriptors, in
//!   lexicographic order without repeats. A `*` names no event, so a
//!   wildcard is in no list of names. Neither is a name its own list drops.
//! * **Internal events** (`internal_events`): the events the chart raises
//!   for itself, in lexicographic order without repeats. They are:
//!   * the event of every `<raise>` in the action table;
//!   * the event of every `<send>` in the action table whose `target` is the
//!     value `#_internal` and whose event is a value, with or without a
//!     delay;
//!   * `done.state.<id>` of every state that can complete. A compound state
//!     can complete when one of its children is a final state. A parallel
//!     state can complete when every region (each child that is not a
//!     history state) is a compound or parallel state that can complete.
//!
//!   The action table holds only top-level actions, so a `<raise>` or
//!   `<send>` inside an `<if>` or `<foreach>` is not listed. A `*` names no
//!   event.
//! * **Data items**: document order.
//!
//! Attribute order, white space and comments in the source have no effect.
//! Nor does the place of a child that is neither a state nor a transition,
//! such as `<onentry>` or `<datamodel>`.
//! The guard table follows its walk:
//!
//! ```rust
//! use scxml::{Action, ActionKind, State, Statechart, Transition, resolve};
//!
//! // `a` tests `c1` in an entry action and guards its transition by `c0`;
//! // `b` guards its transition by `c1` again.
//! let mut a = State::atomic("a");
//! a.on_entry.push(Action {
//!     kind: ActionKind::If {
//!         cond: "c1".into(),
//!         actions: vec![Action::raise("checked")],
//!         else_ifs: Vec::new(),
//!         else_actions: None,
//!     },
//! });
//! a.transitions.push(Transition::new("go", "b").with_guard("c0"));
//! let mut b = State::atomic("b");
//! b.transitions.push(Transition::new("back", "a").with_guard("c1"));
//!
//! let resolved = resolve(&Statechart::new("a", vec![a, b])).unwrap();
//! // `a`'s actions before its transitions, and `a` before `b`.
//! assert_eq!(resolved.guards, ["c1", "c0"]);
//! ```
//!
//! Each transition is stored once and taken in priority order:
//!
//! ```rust
//! # #[cfg(all(feature = "xml", feature = "validate"))]
//! # {
//! use scxml::resolve::EventDescriptor;
//! use scxml::{parse_xml, resolve};
//!
//! let chart = parse_xml(r#"
//!     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="idle">
//!         <state id="parent" initial="idle">
//!             <transition event="reset" target="idle"/>
//!             <state id="idle">
//!                 <transition event="start" target="running"/>
//!             </state>
//!             <state id="running">
//!                 <transition event="stop" target="idle"/>
//!             </state>
//!         </state>
//!     </scxml>
//! "#).unwrap();
//!
//! scxml::validate(&chart).unwrap();
//! let resolved = resolve(&chart).unwrap();
//!
//! // Each transition is stored once: "reset" belongs to "parent".
//! assert_eq!(resolved.transitions.len(), 3);
//! // "running" takes its own "stop" first, then the "reset" of its parent.
//! let running = resolved.states.iter().position(|s| s.id == "running").unwrap();
//! let rows: Vec<_> = resolved
//!     .effective_transitions(scxml::StateId::new(running as u32))
//!     .map(|id| &resolved.transitions[id.index()])
//!     .collect();
//! assert_eq!(rows[0].descriptors, [EventDescriptor::Prefix("stop".into())]);
//! assert_eq!(rows[1].descriptors, [EventDescriptor::Prefix("reset".into())]);
//! assert_eq!(resolved.states[rows[1].source.index()].id, "parent");
//! # }
//! ```
//!
//! # The JSON form
//!
//! With the `json` feature, `ResolvedChart::to_json` writes the IR in an
//! envelope with the chart under `chart` and these fields: its format
//! (`"scxml-ir"`), its layout ([`IR_LAYOUT`]), its [`FINGERPRINT_VERSION`]
//! and its [`fingerprint`](ResolvedChart::fingerprint).
//! `ResolvedChart::from_json` reads it back and checks each field, the
//! chart's form, its bounds and its structure.
//!
//! Versioning rules:
//!
//! * Each layout has one closed schema. A released layout's schema is never
//!   edited to change its fields.
//! * A field added, removed or retyped makes a new layout. `from_json` keeps
//!   reading every released layout, at the current fingerprint version.
//! * A change in how fields are derived, with the same fields, moves
//!   `FINGERPRINT_VERSION`, not the layout. The schema admits any
//!   fingerprint version from 1. `from_json` refuses a version other than
//!   its own by name, since the chart and its fingerprint follow the
//!   derivation of their version; resolve the source chart again to write
//!   such a document anew. Layout 1 as first released pinned the version to
//!   1. Admitting any version is the one edit made to its schema.

use compact_str::CompactString;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;

mod canonical;
mod check;
mod duration;
pub(crate) mod entry_exit;
mod events;
mod fingerprint;
mod ids;
pub(crate) mod index;
#[cfg(feature = "json")]
mod json;
#[cfg(feature = "json")]
pub use json::RESOLVED_CHART_SCHEMA;
mod limits;
mod moves;
mod refs;
mod source;
pub(crate) mod structure;

pub use check::{DerivedField, IrError, IrTable};
pub use duration::{IsoDuration, IsoDurationParts, ParseDurationError, Unresolvable};
pub use entry_exit::{
    Domain, ExitEntry, HistoryDefaultEntry, HistoryDefaultTargets, HistoryTarget,
};
pub use events::EventDescriptor;
pub use fingerprint::{FINGERPRINT_VERSION, Fingerprint, ParseFingerprintError};
pub use ids::{InvokeId, StateId, TransitionId};
pub use index::IrIndex;
pub use limits::ResolveLimits;
pub use moves::MoveMap;
pub use refs::{ActionId, GuardId};
pub use source::{SourceMap, WrittenTransition};

use crate::error::{Limit, Result, ScxmlError};
use crate::model::action::{
    Action, ActionKind, MAX_ACTION_DEPTH, action_depth_past_bound, state_action_lists,
};
use crate::model::state::StateKind;
use crate::model::transition::TransitionType;
use crate::model::{
    Binding, DataModel, DoneData, InvokeData, InvokeSource, SendMessage, State, Statechart,
    ValueOrExpr, Visit,
};

/// The layout of the resolved chart's types: the set of their fields and
/// what each one holds. This is layout 1. The JSON envelope names it, and the
/// JSON readers refuse a layout they do not read.
pub const IR_LAYOUT: u32 = 1;

// ── Types ──────────────────────────────────────────────────────────────────────

/// A resolved view of a Statechart: one table of transitions, positions for
/// names.
///
/// Produced by [`resolve()`]. Implicit semantics are made explicit: the
/// domain and entry set of every transition, the default entry of every
/// compound and parallel state, the default of every history state, the
/// initial entry, the event catalog and the events the chart raises for
/// itself. Hierarchy is preserved. Every list is ordered by the rule of the
/// module's canonical ordering.
///
/// With the `json` feature, `to_json` writes it inside the versioned
/// envelope of the module's JSON form, and `from_json` reads that envelope
/// back after checking it. Its serde form is the envelope's `chart`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct ResolvedChart {
    /// Chart name (from source).
    pub name: Option<CompactString>,
    /// The chart's `binding` attribute (from source).
    pub binding: Binding,
    /// The chart's data model language, as written
    /// ([`Statechart::datamodel_language`]).
    pub datamodel_language: Option<CompactString>,
    /// The states the chart enters first: its `initial` list, or its first
    /// top-level state when the list is empty, in document order without
    /// repeats. `resolve` refuses a chart with no state and a name that
    /// names no state.
    pub initial: Vec<StateId>,
    /// The entry set the chart starts with, by the rule of [`ExitEntry`]: the
    /// states it enters first, their ancestors, every region of each
    /// parallel state among those, and their default descendants, in
    /// document order, with the domain [`Domain::Root`]. A parallel state
    /// whose history child the set enters is entered without completing its
    /// regions, which the history state's substitution decides.
    pub initial_entry: ExitEntry,
    /// Every state, in document order; a [`StateId`] is a position here.
    pub states: Vec<ResolvedState>,
    /// Every transition, each stored once, in document order (the module's
    /// canonical ordering), the order in which section 3.13 runs a
    /// microstep's transition content. A [`TransitionId`] is a position
    /// here.
    pub transitions: Vec<ResolvedTransition>,
    /// Event catalog: the event names of the
    /// [`descriptors`](ResolvedTransition::descriptors) of every transition,
    /// sorted and without repeats, by the rule of the module's canonical
    /// ordering. A wildcard names no event and is not listed.
    pub events: Vec<CompactString>,
    /// The events the chart raises for itself, sorted and without repeats:
    /// raised and internally sent names, and the `done.state.<id>` events of
    /// the states that can complete, by the rule of the module's canonical
    /// ordering.
    pub internal_events: Vec<CompactString>,
    /// Guard table: each distinct guard string once, trimmed, in order of first
    /// use in the walk of the module's canonical ordering; [`GuardId`]
    /// indexes it.
    pub guards: Vec<CompactString>,
    /// Action table: each distinct action once, in order of first use in the
    /// walk of the module's canonical ordering, the chart's own `<script>`
    /// last; [`ActionId`] indexes it. `<if>` conditions inside are trimmed.
    pub actions: Vec<Action>,
    /// Invocation table: every invocation of every state, in document order
    /// of the states and of each state's invocations; [`InvokeId`] indexes
    /// it.
    pub invokes: Vec<ResolvedInvoke>,
    /// Data model (from source).
    pub datamodel: DataModel,
    /// The chart's own `<script>`, run when the chart is loaded, as an
    /// action of `actions`.
    pub script_id: Option<ActionId>,
}

/// A state of the resolved chart, with its place in the hierarchy as
/// positions.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct ResolvedState {
    /// State identifier.
    pub id: CompactString,
    /// State kind (atomic, compound, parallel, final, history).
    pub kind: StateKind,
    /// The parent state (`None` for top-level states).
    pub parent: Option<StateId>,
    /// Direct child states, in document order.
    pub children: Vec<StateId>,
    /// Nesting depth (0 = top level).
    pub depth: u32,
    /// For compound states: the states entered by default, in document
    /// order without repeats. That is the declared `initial` list when there
    /// is one (children or deeper descendants), otherwise the first child
    /// that is not a history state. Empty for other kinds. `resolve` refuses
    /// a compound state whose list names a state that is not its proper
    /// descendant, or that has no list and only history children.
    pub initial: Vec<StateId>,
    /// The entry set of the state's default entry: `Some` for a compound and
    /// a parallel state, `None` for every other state. A compound state
    /// enters its [`initial`](Self::initial) states, a parallel state every
    /// region (each child that is not a history state), each with its
    /// ancestors below the state and its default descendants, by the rule of
    /// [`ExitEntry`]. The domain is [`Domain::State`] of this state, which
    /// the set does not hold: the set is relative to the state, as a
    /// transition's is relative to its domain.
    pub default_entry: Option<ExitEntry>,
    /// The state's `initial_actions` (the content of its `<initial>`
    /// transition) as indices into [`ResolvedChart::actions`], with every
    /// `<if>` condition trimmed there.
    pub initial_action_ids: Vec<ActionId>,
    /// The state's entry actions as indices into [`ResolvedChart::actions`].
    pub on_entry_ids: Vec<ActionId>,
    /// The state's exit actions as indices into [`ResolvedChart::actions`].
    pub on_exit_ids: Vec<ActionId>,
    /// The transitions the state defines itself, in the order written, as
    /// positions in [`ResolvedChart::transitions`]. The transitions it
    /// inherits are those of its ancestors:
    /// [`ResolvedChart::effective_transitions`] lists both in priority order.
    /// A history state lists none: its own transition is its
    /// [`history_default`](Self::history_default).
    pub transitions: Vec<TransitionId>,
    /// The default of a history state: the states it enters when its parent
    /// has no recorded configuration. `Some` for every history state, `None`
    /// for every other state. With a transition of its own, its targets are
    /// [`HistoryDefaultTargets::Written`], the targets and actions of its
    /// first transition. Without one, they are
    /// [`HistoryDefaultTargets::ParentsDefault`]: its parent's default entry
    /// and no action, which the default does not list. That is a compound
    /// parent's [`initial`](Self::initial) states, or, when that list names
    /// a history state, the parent's first child that is not a history
    /// state; every region of a parallel parent. Its entry set lies below the
    /// parent ([`HistoryDefault::entry`]), and a default whose targets are
    /// those of the parent's default entry, or that first child, refers to
    /// the default entry it enters instead of holding a copy of it.
    pub history_default: Option<HistoryDefault>,
    /// The state's own `<datamodel>` (from source).
    pub datamodel: DataModel,
    /// The state's invocations as indices into [`ResolvedChart::invokes`],
    /// in the order written.
    pub invoke_ids: Vec<InvokeId>,
    /// The `<donedata>` of a final state, sent with its `done.state.<id>`
    /// event (from source).
    pub donedata: DoneData,
}

/// The default of a history state: the states it enters when its parent has
/// no recorded configuration, the actions its transition runs, and their entry
/// set below the parent. A history state that writes no transition takes its
/// parent's default entry, with no action
/// ([`ResolvedState::history_default`] has the rule).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct HistoryDefault {
    /// The targets and actions the history state writes, or its parent's
    /// default entry when it writes no transition.
    pub targets: HistoryDefaultTargets,
    /// The entry set of the default below the history state's parent, with
    /// the domain [`Domain::State`] of the parent: the targets, their
    /// ancestors below the parent, every region of each parallel state among
    /// those, and their default descendants, by the rule of [`ExitEntry`],
    /// which enters every parallel state at or below the parent of a history
    /// state the set enters without completing its regions. It holds neither
    /// the parent nor the parent's other regions, which an engine enters
    /// after it substitutes the default. A target outside the parent brings
    /// its ancestors up to the top.
    ///
    /// The set is stored ([`HistoryDefaultEntry::Stored`]) unless it is a
    /// default entry the IR already holds:
    ///
    /// - When the targets are those of the parent's default entry (a
    ///   compound parent's [`initial`](ResolvedState::initial) list when it
    ///   names no history state, or every region of a parallel parent), as
    ///   for a history state that writes no transition, the set is the
    ///   parent's [`default_entry`](ResolvedState::default_entry), and
    ///   `entry` is [`HistoryDefaultEntry::ParentsDefault`].
    /// - When the parent is a compound state whose initial list names a
    ///   history state, and the targets are the parent's first child that is
    ///   not a history state, as for a history state that writes no
    ///   transition there, the set is that child and its `default_entry`, and
    ///   `entry` is [`HistoryDefaultEntry::SubstitutedChild`].
    ///
    /// So a set that several history children enter is stored once.
    pub entry: HistoryDefaultEntry,
}

/// An invocation of a state, with its `<finalize>` content interned in
/// [`ResolvedChart::actions`].
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct ResolvedInvoke {
    /// The `id` pair, as written.
    pub id: Option<ValueOrExpr>,
    /// The `type` pair, as written.
    pub invoke_type: Option<ValueOrExpr>,
    /// The `src` pair or the `<content>` child, as written.
    pub source: Option<InvokeSource>,
    /// The `autoforward` attribute.
    pub autoforward: bool,
    /// The `namelist` or the `<param>` children, as written.
    pub data: InvokeData,
    /// The `<finalize>` actions, in the order written, as indices into
    /// [`ResolvedChart::actions`].
    pub finalize_ids: Vec<ActionId>,
}

/// A transition of the resolved chart, stored once and relative to the state
/// that defines it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct ResolvedTransition {
    /// The state that defines the transition.
    pub source: StateId,
    /// The canonical descriptors of the `event` attribute, as
    /// [`EventDescriptor::parse_list`] builds them by the rule of the module's
    /// canonical ordering; empty for an eventless transition. `resolve`
    /// refuses an attribute that `parse_list` refuses (one with no token, or
    /// a token that names nothing, such as `.*`).
    pub descriptors: Vec<EventDescriptor>,
    /// The named guard predicate (the caller resolves it to a boolean), as
    /// an index into [`ResolvedChart::guards`], which holds it trimmed;
    /// `None` when the source `cond` is absent or blank.
    pub guard_id: Option<GuardId>,
    /// The target states in document order, without repeats; `resolve`
    /// refuses a name that names no state of the chart. An empty list is a
    /// targetless transition: it runs its actions without leaving or
    /// entering any state. A self-transition is not targetless: it names its
    /// own state as a target.
    pub targets: Vec<StateId>,
    /// External (default) or internal transition, as written. A targetless
    /// transition exits and enters no state whichever type it carries.
    pub transition_type: TransitionType,
    /// The actions to execute during the transition, as indices into
    /// [`ResolvedChart::actions`]; [`actions`](Self::actions) reads them.
    pub action_ids: Vec<ActionId>,
    /// The delay of a timed transition (gnomes extension), parsed by
    /// [`IsoDuration::parse`]; `None` when there is no delay. `resolve`
    /// refuses a delay that does not parse.
    pub delay: Option<IsoDuration>,
    /// Approval quorum (gnomes extension).
    pub quorum: Option<u32>,
    /// The precomputed domain and entry set of this transition, relative to
    /// its `source`, by the rule [`ExitEntry`] states; the exit set follows
    /// from the domain.
    pub exit_entry: ExitEntry,
}

impl ResolvedChart {
    /// The guard text at `id`, `None` when the table holds no such guard.
    pub fn guard(&self, id: GuardId) -> Option<&str> {
        self.guards.get(id.index()).map(CompactString::as_str)
    }

    /// The id of the guard `text`, trimmed as `resolve` trims a guard;
    /// `None` when the table does not hold it. The search is linear in the
    /// table.
    pub fn guard_id(&self, text: &str) -> Option<GuardId> {
        let text = text.trim();
        self.guards
            .iter()
            .position(|g| g == text)
            .map(|i| GuardId::new(position(i)))
    }

    /// The action at `id`, `None` when the table holds no such action.
    pub fn action(&self, id: ActionId) -> Option<&Action> {
        self.actions.get(id.index())
    }

    /// The invocation at `id`, `None` when the table holds no such
    /// invocation.
    pub fn invoke(&self, id: InvokeId) -> Option<&ResolvedInvoke> {
        self.invokes.get(id.index())
    }

    /// The transitions `state` takes, in priority order: its own in the
    /// order written, then those of its parent, then its grandparent's, and
    /// so on up to its top-level ancestor. The walk up stops at the first
    /// parent that is not before the state in `states`, so a parent link
    /// that loops ends it; a state out of range yields nothing.
    pub fn effective_transitions(&self, state: StateId) -> impl Iterator<Item = TransitionId> + '_ {
        let chain = std::iter::successors(
            self.states.get(state.index()).map(|s| (state, s)),
            move |&(at, s)| {
                s.parent
                    .filter(|p| p.index() < at.index())
                    .and_then(|p| self.states.get(p.index()).map(|parent| (p, parent)))
            },
        );
        chain.flat_map(|(_, s)| s.transitions.iter().copied())
    }
}

impl ResolvedTransition {
    /// The transition's actions, in the order written, read from `chart`'s
    /// action table; an id the table does not hold is skipped.
    pub fn actions<'c>(
        &'c self,
        chart: &'c ResolvedChart,
    ) -> impl Iterator<Item = &'c Action> + 'c {
        self.action_ids.iter().filter_map(|id| chart.action(*id))
    }
}

// ── Resolution ─────────────────────────────────────────────────────────────────

/// Resolve a Statechart into a [`ResolvedChart`], under the default
/// [`ResolveLimits`].
///
/// Stores every transition once, in one table, computes its domain and
/// entry set relative to its source, the default entry of every compound
/// and parallel state, the default of every history state, the chart's
/// initial entry, the event catalog and the events the chart raises for
/// itself, and turns every name of a state into its position.
/// [`resolve_with`] says what it refuses and in which order.
pub fn resolve(chart: &Statechart) -> Result<ResolvedChart> {
    resolve_with(chart, &ResolveLimits::default())
}

/// Resolve a Statechart into a [`ResolvedChart`] under `limits`.
///
/// It refuses, in this order:
///
/// 1. the first error of the structural checks that validation runs first
///    (an empty or repeated state id; a state id that holds XML white space,
///    which no target or initial list can name, as
///    [`UnsafeIdentifier`](ScxmlError::UnsafeIdentifier) of
///    [`Field::StateId`](crate::Field::StateId); the chart's initial list; a
///    chart with no state; the per-state rules; a target that names no
///    state), with the
///    depth limit of `limits`: a state deeper than
///    [`max_depth`](ResolveLimits::max_depth) is
///    [`DepthLimitExceeded`](ScxmlError::DepthLimitExceeded);
/// 2. more states than [`max_states`](ResolveLimits::max_states) or more
///    transitions than [`max_rows`](ResolveLimits::max_rows), as
///    [`LimitExceeded`](ScxmlError::LimitExceeded), before any table is
///    built;
/// 3. an action nested deeper than [`MAX_ACTION_DEPTH`] below a top-level
///    action (in a state's entry, initial or exit actions, a transition's
///    actions or an invocation's `<finalize>`), as
///    [`LimitExceeded`](ScxmlError::LimitExceeded) of
///    [`Limit::ActionNesting`], before any action is interned or hashed;
/// 4. the first transition (states in document order, each one's as
///    written) whose delay [`IsoDuration::parse`] refuses
///    ([`InvalidDelay`](ScxmlError::InvalidDelay)) or whose event attribute
///    [`EventDescriptor::parse_list`] refuses
///    ([`EmptyEventDescriptor`](ScxmlError::EmptyEventDescriptor));
/// 5. entry sets that list more state ids together than
///    [`max_entry_ids`](ResolveLimits::max_entry_ids) (those of the
///    transitions, the history defaults, the states' default entries and the
///    initial entry; a history default that refers to a default entry the
///    IR holds lists none): the build stops at the first id past the bound,
///    with [`LimitExceeded`](ScxmlError::LimitExceeded) of
///    [`Limit::EntryIds`].
///
/// It does not run the later checks of validation, so a chart with an
/// unreachable state, a deadlock, an internal transition whose target is not
/// a descendant of its source, a zero quorum or conflicting transitions
/// resolves.
///
/// A history state's first transition becomes its
/// [`history_default`](ResolvedState::history_default), and any later one is
/// left out; a history state without one takes its parent's default entry
/// ([`HistoryDefaultTargets::ParentsDefault`]).
pub fn resolve_with(chart: &Statechart, limits: &ResolveLimits) -> Result<ResolvedChart> {
    resolve_within(chart, limits, usize::MAX)
}

/// [`resolve_with`], refusing a chart whose lists take more than
/// `max_history_steps` steps through the defaults of history states as
/// [`LimitExceeded`](ScxmlError::LimitExceeded) of [`Limit::HistorySteps`].
pub(crate) fn resolve_within(
    chart: &Statechart,
    limits: &ResolveLimits,
    max_history_steps: usize,
) -> Result<ResolvedChart> {
    let max_depth = limits.max_depth().get();
    let order = structure::PreOrder::new(chart).with_max_history_steps(max_history_steps);
    let mut sink = structure::Sink::first_error();
    let _ = structure::check_structure(chart, &order, max_depth, &mut sink);
    sink.into_result()?;

    let state_count = order.nodes.len();
    if state_count > limits.max_states() {
        return Err(ScxmlError::LimitExceeded {
            what: Limit::States,
            limit: limits.max_states(),
            actual: state_count,
        });
    }
    let row_count = order.nodes.iter().fold(0usize, |n, node| {
        n.saturating_add(node.state.transitions.len())
    });
    if row_count > limits.max_rows() {
        return Err(ScxmlError::LimitExceeded {
            what: Limit::Transitions,
            limit: limits.max_rows(),
            actual: row_count,
        });
    }
    // The bound on the nesting of actions comes before anything clones,
    // hashes or interns an action, all of which recurse once per level.
    let lists = order
        .nodes
        .iter()
        .flat_map(|node| state_action_lists(node.state));
    if let Some(actual) = action_depth_past_bound(lists) {
        return Err(ScxmlError::LimitExceeded {
            what: Limit::ActionNesting,
            limit: MAX_ACTION_DEPTH,
            actual,
        });
    }
    check_rows(&order)?;

    let Lowered {
        initial,
        mut states,
        mut transitions,
        events,
        sources,
    } = lower(chart);

    let initial_entry = entry_exit::compute(
        &mut states,
        &mut transitions,
        &initial,
        limits.max_entry_ids(),
    )
    .map_err(|actual| ScxmlError::LimitExceeded {
        what: Limit::EntryIds,
        limit: limits.max_entry_ids(),
        actual,
    })?;
    let (guards, actions, invokes, script_id) = refs::intern(
        &mut states,
        &mut transitions,
        &sources,
        chart.script.as_deref(),
    );
    let internal_events = internal_events(&states, &actions);

    Ok(ResolvedChart {
        name: chart.name.clone(),
        binding: chart.binding,
        datamodel_language: chart.datamodel_language.clone(),
        initial,
        initial_entry,
        states,
        transitions,
        events: events.into_iter().collect(),
        internal_events,
        guards,
        actions,
        invokes,
        datamodel: chart.datamodel.clone(),
        script_id,
    })
}

/// The events a chart of `states` and of the action table `actions` raises
/// for itself, by the rule of the module's canonical ordering: the event of
/// each `<raise>` of the table, of each `<send>` of the table to the value
/// `#_internal` whose event is a value, and `done.state.<id>` of each state
/// that can complete; sorted, without repeats, and without `*`.
///
/// One pass over the table and one over the states from the last to the
/// first, in which a state's children, which follow it, are seen before it.
fn internal_events(states: &[ResolvedState], actions: &[Action]) -> Vec<CompactString> {
    let mut names: BTreeSet<CompactString> = BTreeSet::new();
    for action in actions {
        match &action.kind {
            ActionKind::Raise { event } => {
                names.insert(event.clone());
            }
            ActionKind::Send {
                message:
                    SendMessage::Event {
                        event: ValueOrExpr::Value(event),
                        ..
                    },
                target: Some(ValueOrExpr::Value(target)),
                ..
            } if target == "#_internal" => {
                names.insert(event.clone());
            }
            _ => {}
        }
    }
    names.remove("*");
    let mut completes = vec![false; states.len()];
    for (i, s) in states.iter().enumerate().rev() {
        let mut kids = s
            .children
            .iter()
            .filter_map(|c| states.get(c.index()).map(|k| (c.index(), k)));
        let can = match s.kind {
            StateKind::Compound => kids.any(|(_, k)| k.kind == StateKind::Final),
            StateKind::Parallel => {
                let mut regions = kids
                    .filter(|(_, k)| !matches!(k.kind, StateKind::History(_)))
                    .peekable();
                regions.peek().is_some()
                    && regions.all(|(j, k)| {
                        matches!(k.kind, StateKind::Compound | StateKind::Parallel)
                            && completes.get(j) == Some(&true)
                    })
            }
            _ => false,
        };
        if can {
            if let Some(done) = completes.get_mut(i) {
                *done = true;
            }
            names.insert(compact_str::format_compact!("done.state.{}", s.id));
        }
    }
    names.into_iter().collect()
}

/// The first transition, in document order of its state and of the state's
/// transitions, whose delay or event attribute does not parse.
fn check_rows(order: &structure::PreOrder<'_>) -> Result<()> {
    for node in &order.nodes {
        let state = node.state;
        for (index, t) in state.transitions.iter().enumerate() {
            if let Some(delay) = &t.delay
                && IsoDuration::parse(delay).is_err()
            {
                return Err(ScxmlError::InvalidDelay {
                    state: state.id.to_string(),
                    transition: Some(index),
                    delay: delay.to_string(),
                });
            }
            if let Some(event) = &t.event
                && EventDescriptor::parse_list(event).is_none()
            {
                return Err(ScxmlError::EmptyEventDescriptor {
                    state: state.id.to_string(),
                    transition: index,
                    event: event.to_string(),
                });
            }
        }
    }
    Ok(())
}

/// The ids a state enters by default: a compound state's declared
/// `initial` list, else its first child that is not a history state; empty
/// for other kinds and for a compound state whose children are all history
/// states.
///
/// This is the one default-entry rule of the crate: `resolve` reports it as
/// [`ResolvedState::initial`], validation follows it when it checks
/// reachability, the writers and the bridge draw and write it, and the entry
/// sets of the IR apply it to resolved states through [`default_entry_by`].
pub(crate) fn default_entry(state: &State) -> &[CompactString] {
    default_entry_by(
        state.kind,
        &state.initial,
        state
            .children
            .iter()
            .map(|c| (&c.id, matches!(c.kind, StateKind::History(_)))),
    )
}

/// The ids a chart enters first: its `initial` list, else its first
/// top-level state; empty for a chart with no state. It is the rule of
/// [`default_entry`] with the chart as a compound state whose children are
/// the top-level states, none of them taken for a history state.
pub(crate) fn chart_default_entry(chart: &Statechart) -> &[CompactString] {
    default_entry_by(
        StateKind::Compound,
        &chart.initial,
        chart.states.iter().map(|s| (&s.id, false)),
    )
}

/// The first id [`chart_default_entry`] names, or the empty string for a
/// chart with no state.
#[cfg(feature = "xstate")]
pub(crate) fn chart_entry(chart: &Statechart) -> &str {
    chart_default_entry(chart)
        .first()
        .map_or("", |id| id.as_str())
}

/// The rule of [`default_entry`] over any view of a state: its `kind`, its
/// declared initial list, and its children in document order, each with
/// whether it is a history state. Returns the declared list of a compound
/// state when it is not empty, otherwise its first child that is not a
/// history state; empty for other kinds.
pub(crate) fn default_entry_by<'a, T>(
    kind: StateKind,
    declared: &'a [T],
    children: impl IntoIterator<Item = (&'a T, bool)>,
) -> &'a [T] {
    if kind != StateKind::Compound {
        return &[];
    }
    if !declared.is_empty() {
        return declared;
    }
    children
        .into_iter()
        .find(|&(_, is_history)| {
            note_default_scan();
            !is_history
        })
        .map_or(&[], |(child, _)| std::slice::from_ref(child))
}

/// A chart turned into positions, before the exit and entry sets and the
/// tables are filled.
struct Lowered<'a> {
    /// The states the chart enters first, by [`chart_default_entry`].
    initial: Vec<StateId>,
    /// Every state of the chart, in document order.
    states: Vec<ResolvedState>,
    /// Every transition of the chart, in document order.
    transitions: Vec<ResolvedTransition>,
    /// The event catalog.
    events: BTreeSet<CompactString>,
    /// For each state, its source, whose actions, guards and invocations
    /// are interned after the walk.
    sources: Vec<&'a State>,
}

/// A position as the `u32` of an id.
fn position(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

/// Lower the states of `chart` and their transitions.
///
/// The states come from the chart's walk, which keeps its own stack, and
/// each state's parent is the state above it, so the work is linear in the
/// chart whatever its depth and its ids. Every state is lowered: the
/// structural pass of [`resolve_with`] has refused a state deeper than its
/// depth limit before this runs. A name is the position of the first state
/// that carries it, read from the [`IrIndex`] of the lowered states, which
/// is built once.
fn lower(chart: &Statechart) -> Lowered<'_> {
    let mut sources: Vec<&State> = Vec::new();
    let mut states: Vec<ResolvedState> = Vec::new();
    let mut open: Vec<StateId> = Vec::new();
    for visit in chart.walk() {
        let Visit::Enter { state, depth, .. } = visit else {
            continue;
        };
        let id = StateId::new(position(states.len()));
        open.truncate(depth);
        let parent = open.last().copied();
        open.push(id);
        if let Some(p) = parent.and_then(|p| states.get_mut(p.index())) {
            p.children.push(id);
        }
        sources.push(state);
        states.push(ResolvedState {
            id: state.id.clone(),
            kind: state.kind,
            parent,
            children: Vec::new(),
            depth: position(depth),
            initial: Vec::new(),
            default_entry: None,
            initial_action_ids: Vec::new(),
            on_entry_ids: Vec::new(),
            on_exit_ids: Vec::new(),
            transitions: Vec::new(),
            history_default: None,
            datamodel: state.datamodel.clone(),
            invoke_ids: Vec::new(),
            donedata: state.donedata.clone(),
        });
    }

    // Every name is read through the index while it borrows the states, and
    // each state's lists are written after it.
    let mut own: Vec<Own> = Vec::with_capacity(states.len());
    // Sized once: the table is the largest allocation of the lowering.
    let mut transitions = Vec::with_capacity(sources.iter().map(|s| s.transitions.len()).sum());
    let mut events = BTreeSet::new();
    let initial = {
        let index = IrIndex::new(&states);
        for state in &sources {
            let mut lists = Own {
                initial: canonical::targets(default_entry(state), &index),
                history_default: None,
                transitions: Vec::new(),
            };
            if matches!(state.kind, StateKind::History(_)) {
                // A history state's transition is its default, not a row of
                // the table; a second one has no meaning. Without one, the
                // default is its parent's default entry, which the parent
                // holds.
                let targets = match state.transitions.first() {
                    Some(t) => HistoryDefaultTargets::Written {
                        targets: canonical::targets(&t.targets, &index),
                        action_ids: Vec::new(),
                    },
                    None => HistoryDefaultTargets::ParentsDefault,
                };
                lists.history_default = Some(HistoryDefault {
                    targets,
                    entry: HistoryDefaultEntry::Stored(ExitEntry::none()),
                });
            }
            own.push(lists);
        }
        for (at, k) in canonical::rows_in_document_order(&states, &sources) {
            let (Some(state), Some(lists)) = (sources.get(at), own.get_mut(at)) else {
                continue;
            };
            let Some(t) = state.transitions.get(k) else {
                continue;
            };
            let descriptors = t
                .event
                .as_deref()
                .and_then(EventDescriptor::parse_list)
                .unwrap_or_default();
            events.extend(
                descriptors
                    .iter()
                    .filter_map(EventDescriptor::name)
                    .map(CompactString::from),
            );
            lists
                .transitions
                .push(TransitionId::new(position(transitions.len())));
            transitions.push(ResolvedTransition {
                source: StateId::new(position(at)),
                descriptors,
                guard_id: None,
                targets: canonical::targets(&t.targets, &index),
                transition_type: t.transition_type,
                action_ids: Vec::new(),
                delay: t.delay.as_deref().and_then(|d| IsoDuration::parse(d).ok()),
                quorum: t.quorum,
                exit_entry: ExitEntry::none(),
            });
        }
        canonical::targets(chart_default_entry(chart), &index)
    };
    for (resolved, lists) in states.iter_mut().zip(own) {
        resolved.initial = lists.initial;
        resolved.history_default = lists.history_default;
        resolved.transitions = lists.transitions;
    }

    Lowered {
        initial,
        states,
        transitions,
        events,
        sources,
    }
}

/// The lists of one state that name other states or rows, built while the
/// index borrows the states.
struct Own {
    initial: Vec<StateId>,
    history_default: Option<HistoryDefault>,
    transitions: Vec<TransitionId>,
}

// ── Tests ──────────────────────────────────────────────────────────────────────

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::state::State;
    use crate::model::transition::Transition;

    fn simple_chart() -> Statechart {
        Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions.push(Transition::new("go", "b"));
                    s
                },
                {
                    let mut s = State::atomic("b");
                    s.transitions.push(Transition::new("next", "c"));
                    s
                },
                State::final_state("c"),
            ],
        )
    }

    fn at(resolved: &ResolvedChart, id: &str) -> StateId {
        let index = resolved
            .states
            .iter()
            .position(|s| s.id == id)
            .expect("the state is resolved");
        StateId::new(position(index))
    }

    /// The effective transitions of `id` as (event attribute's first
    /// descriptor, source id) pairs.
    fn rows<'r>(resolved: &'r ResolvedChart, id: &str) -> Vec<(String, &'r str)> {
        resolved
            .effective_transitions(at(resolved, id))
            .map(|t| {
                let t = &resolved.transitions[t.index()];
                let event = t.descriptors.first().map(ToString::to_string);
                (
                    event.unwrap_or_default(),
                    resolved.states[t.source.index()].id.as_str(),
                )
            })
            .collect()
    }

    #[test]
    fn resolve_simple_linear() {
        let chart = simple_chart();
        let resolved = resolve(&chart).unwrap();

        assert_eq!(resolved.states.len(), 3);
        assert_eq!(resolved.transitions.len(), 2);
        assert_eq!(resolved.initial, [StateId::new(0)]);
        assert_eq!(resolved.initial_entry.domain, Domain::Root);
        assert_eq!(resolved.initial_entry.entry, [StateId::new(0)]);
        assert!(resolved.initial_entry.history.is_empty());

        let a = &resolved.states[0];
        assert_eq!(a.id.as_str(), "a");
        assert_eq!(a.transitions, [TransitionId::new(0)]);
        assert_eq!(rows(&resolved, "a"), [("go".to_string(), "a")]);
        assert_eq!(resolved.transitions[0].targets, [StateId::new(1)]);

        let c = &resolved.states[2];
        assert_eq!(c.kind, StateKind::Final);
        assert!(c.transitions.is_empty());
    }

    #[test]
    fn resolve_inherited_transitions() {
        let chart = Statechart::new(
            "idle",
            vec![{
                let mut parent = State::compound(
                    "parent",
                    "idle",
                    vec![
                        {
                            let mut s = State::atomic("idle");
                            s.transitions.push(Transition::new("start", "running"));
                            s
                        },
                        State::atomic("running"),
                    ],
                );
                parent.transitions.push(Transition::new("reset", "idle"));
                parent
            }],
        );

        let resolved = resolve(&chart).unwrap();

        // "running" takes "reset" from its parent; the row is stored once.
        assert_eq!(
            rows(&resolved, "running"),
            [("reset".to_string(), "parent")]
        );
        assert_eq!(resolved.transitions.len(), 2);
    }

    #[test]
    fn resolve_own_before_inherited() {
        let chart = Statechart::new(
            "idle",
            vec![{
                let mut parent = State::compound(
                    "parent",
                    "idle",
                    vec![
                        {
                            let mut s = State::atomic("idle");
                            s.transitions.push(Transition::new("start", "running"));
                            s
                        },
                        {
                            let mut s = State::atomic("running");
                            s.transitions.push(Transition::new("stop", "idle"));
                            s
                        },
                    ],
                );
                parent.transitions.push(Transition::new("reset", "idle"));
                parent
            }],
        );

        let resolved = resolve(&chart).unwrap();

        // Own first, then inherited.
        assert_eq!(
            rows(&resolved, "running"),
            [
                ("stop".to_string(), "running"),
                ("reset".to_string(), "parent")
            ]
        );
    }

    #[test]
    fn resolve_initial_child() {
        let chart = Statechart::new(
            "idle",
            vec![State::compound(
                "wrapper",
                "idle",
                vec![State::atomic("idle"), State::atomic("active")],
            )],
        );

        let resolved = resolve(&chart).unwrap();
        let wrapper = &resolved.states[at(&resolved, "wrapper").index()];
        assert_eq!(wrapper.initial, [at(&resolved, "idle")]);
        let default = wrapper
            .default_entry
            .as_ref()
            .expect("a compound state has a default entry");
        assert_eq!(default.domain, Domain::State(at(&resolved, "wrapper")));
        assert_eq!(default.entry, [at(&resolved, "idle")]);
        assert_eq!(wrapper.children, [StateId::new(1), StateId::new(2)]);
    }

    #[test]
    fn resolve_parallel_children() {
        let chart = Statechart::new(
            "main",
            vec![State::parallel(
                "main",
                vec![State::atomic("region_a"), State::atomic("region_b")],
            )],
        );

        let resolved = resolve(&chart).unwrap();
        let main = &resolved.states[0];
        assert_eq!(main.kind, StateKind::Parallel);
        assert_eq!(main.children.len(), 2);
        assert!(main.initial.is_empty()); // parallel, not compound
        assert_eq!(resolved.states[1].parent, Some(StateId::new(0)));
    }

    #[test]
    fn resolve_event_catalog() {
        let chart = simple_chart();
        let resolved = resolve(&chart).unwrap();

        assert_eq!(resolved.events, vec!["go", "next"]);
        assert!(resolved.internal_events.is_empty());
    }

    #[test]
    fn resolve_defined_in_tag() {
        let chart = Statechart::new(
            "child",
            vec![{
                let mut outer = State::compound("outer", "child", vec![State::atomic("child")]);
                outer.transitions.push(Transition::new("escape", "child"));
                outer
            }],
        );

        let resolved = resolve(&chart).unwrap();
        assert_eq!(rows(&resolved, "child"), [("escape".to_string(), "outer")]);
        assert!(
            resolved.states[at(&resolved, "child").index()]
                .transitions
                .is_empty()
        );
    }

    #[test]
    fn resolve_depth() {
        let chart = Statechart::new(
            "a",
            vec![State::compound(
                "level0",
                "a",
                vec![State::compound("level1", "a", vec![State::atomic("a")])],
            )],
        );

        let resolved = resolve(&chart).unwrap();
        let depth = |id: &str| resolved.states[at(&resolved, id).index()].depth;
        assert_eq!(depth("level0"), 0);
        assert_eq!(depth("level1"), 1);
        assert_eq!(depth("a"), 2);
    }
}

/// Count the children the default-entry rule scans in unit tests; nothing
/// outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_default_scan() {}

#[cfg(test)]
thread_local! {
    /// Children scanned by `default_entry` on this thread.
    pub(crate) static DEFAULT_SCANS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_default_scan() {
    DEFAULT_SCANS.with(|v| v.set(v.get() + 1));
}
