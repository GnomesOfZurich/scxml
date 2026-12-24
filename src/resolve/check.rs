//! The refusals of a resolved chart read from outside the crate.

use std::cell::OnceCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt;

use super::entry_exit::{
    self, default_targets, default_targets_of, entry_reference, shareable, unshared_defaults,
};
use super::refs::{self, Slot};
use super::structure::{ListFacts, SetTree, Site, histories_reaching_a_cycle, illegal_set};
use super::{
    ActionId, Domain, EventDescriptor, ExitEntry, Fingerprint, GuardId, HistoryDefault,
    HistoryDefaultEntry, HistoryDefaultTargets, IrIndex, ResolveLimits, ResolvedChart,
    ResolvedState, StateId, TransitionId, position,
};
use crate::error::bounded;
use crate::model::action::{Action, ActionKind, action_depth_past_bound};
use crate::model::is_xml_space;
use crate::model::state::StateKind;
use crate::model::transition::TransitionType;

impl ResolvedChart {
    /// The check of a resolved chart read from outside the crate, under the
    /// default [`ResolveLimits`]: [`check_with`](Self::check_with) with
    /// `ResolveLimits::default()`.
    ///
    /// It applies the structural rules, each in one pass that is linear in
    /// the chart, in this order, and returns the first refusal:
    ///
    /// 1. Every index is inside the table it indexes: a state's parent, the
    ///    ids of its entry sets, its actions, its transitions, its history
    ///    default and its invocations; a transition's source, guard,
    ///    targets, actions and entry set; an invocation's `<finalize>`
    ///    actions; the chart's script and initial entry set. Otherwise
    ///    [`IrError::OutOfRange`], which names the table and the state or the
    ///    transition that holds the index (neither, for an index the chart
    ///    or an invocation holds). Two kinds of index are left to their own
    ///    rules: a child out of range is [`IrError::MissingChild`], reported
    ///    in this pass, and an initial id out of range is rule 9's.
    /// 2. Every state id is non-empty ([`IrError::EmptyId`]) and holds no
    ///    XML white space ([`IrError::WhiteSpaceInId`]), and no two states
    ///    share one ([`IrError::DuplicateId`]). No target or initial list can
    ///    name a state whose id holds white space, so `resolve` refuses it.
    /// 3. The states are in pre-order: the parent of each state after the
    ///    first is the state just before it or one of that state's
    ///    ancestors, and the first state has none
    ///    ([`IrError::ParentOrder`]). This refuses a cycle of parents and a
    ///    parent that comes after its child, and makes every subtree one
    ///    contiguous range of positions.
    /// 4. A state's depth is its parent's plus one, 0 at the top level
    ///    ([`IrError::Depth`]), and no deeper than the limit's
    ///    [`max_depth`](ResolveLimits::max_depth) ([`IrError::TooDeep`]).
    /// 5. A state's children are, in order, the states whose parent it is
    ///    ([`IrError::Children`]).
    /// 6. A state's kind agrees with its children: an atomic, a final and a
    ///    history state have none, a compound state has at least one that is
    ///    not a history state and so has a parallel state (a region), and a
    ///    history state has a parent ([`IrError::Kind`]); a final state is
    ///    not the child of a parallel state ([`IrError::FinalInParallel`]).
    /// 7. A state's transitions are, in order, the rows whose source it is
    ///    ([`IrError::OwnTransitions`]).
    /// 8. A final or a history state lists no transition
    ///    ([`IrError::TransitionsNotAllowed`]).
    /// 9. The chart's initial list and every state's are inside the state
    ///    table, and a chart with states has an initial list that is not
    ///    empty ([`IrError::Initial`]). The rule tests the range only.
    ///
    /// It then applies the full tier, which holds every list and every
    /// derived field to what `resolve` writes from the primary fields, by the
    /// derivations `resolve` uses, in this order:
    ///
    /// 10. The chart's initial list is in document order without repeats;
    ///     each compound state's is not empty, in that order, and names
    ///     proper descendants of the state; every other state's is empty
    ///     ([`IrError::Initial`]). The chart's list and each compound
    ///     state's are legal state specifications (W3C SCXML 3.11) by the
    ///     rule of the structural pass of `resolve`: no state of a list is an
    ///     ancestor of another and the nearest common ancestor of any two is a
    ///     parallel state, for every record state the history states of the
    ///     list can hold, each history state replaced by its record or its
    ///     default ([`IrError::IllegalSet`]). What that rule leaves to the
    ///     run is left to it here.
    /// 11. Each transition's targets are in document order without repeats
    ///     ([`IrError::TargetsNotCanonical`]), and the written targets of
    ///     each history default are not empty and in that order
    ///     ([`IrError::DerivedMismatch`] of
    ///     [`DerivedField::HistoryDefault`]); each such list is a legal state
    ///     specification by the same rule ([`IrError::IllegalSet`]). The
    ///     table holds its rows in document order, the order in which a
    ///     microstep runs its transitions' content: a walk of the states in
    ///     pre-order reaches the source of each row, as the innermost state
    ///     it holds open, no earlier than the source of the row before it
    ///     ([`IrError::RowOrder`]).
    /// 12. Each transition's descriptors are the canonical list that
    ///     [`EventDescriptor::parse_list`] reads back from them written out,
    ///     `events` is the names of every transition's descriptors, sorted
    ///     and without repeats, and `internal_events` is the list the module's
    ///     canonical ordering derives from the action table and the states
    ///     ([`IrError::EventsNotCanonical`]).
    /// 13. No action of the table nests deeper than
    ///     [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH), found before any
    ///     action is hashed; no two entries of the guard table or of the
    ///     action table are equal; every guard and every `<if>` condition of
    ///     the table is trimmed and not empty, as `resolve` writes them (the
    ///     structural pass it shares with `validate` refuses a blank `<if>`
    ///     condition); the walk of the module's canonical ordering over the
    ///     stored ids uses every guard and every action, each first in table
    ///     order, the script last; and the states' invocations are, together,
    ///     the invocation table in order ([`IrError::TablesNotCanonical`]).
    /// 14. Every history state has a default and no other state has one, and
    ///     each default's entry is the reference
    ///     [`HistoryDefaultEntry::ParentsDefault`] when its targets are its
    ///     parent's default entry's, the reference
    ///     [`HistoryDefaultEntry::SubstitutedChild`] when they are the child
    ///     its compound parent's default substitutes for a history state,
    ///     and otherwise the stored set its targets give below the history
    ///     state's parent (its parent's default for
    ///     [`HistoryDefaultTargets::ParentsDefault`])
    ///     ([`IrError::DerivedMismatch`]
    ///     of [`DerivedField::HistoryDefault`], naming the state); a compound
    ///     and a parallel state have a default entry, no other state has one,
    ///     and its domain, entry ids and history targets are those its default
    ///     targets give ([`DerivedField::Domain`], [`DerivedField::Entry`] or
    ///     [`DerivedField::History`], naming the state); each transition's
    ///     domain, then entry ids, then history targets are those its source,
    ///     targets and type give, the [`Domain::ThroughHistory`] marking
    ///     included (naming the transition); and the chart's initial entry is
    ///     the one its initial list gives ([`DerivedField::InitialEntry`]).
    /// 15. No cycle of written history defaults can be reached from a
    ///     history state, so that replacing each by its default ends
    ///     ([`IrError::HistoryDefaultCycle`], naming the first such history
    ///     state), by the rule of the structural pass of `resolve`.
    ///
    /// Each entry set is built again with a bound of one id more than the
    /// stored set lists, and a build that reaches the bound is a mismatch,
    /// so no build adds more states than the stored set holds and one more,
    /// whatever a short stored set leaves out. A build tests the regions of
    /// each parallel state it completes once, however many of its targets
    /// lie below it, so its work is linear in the states it adds and, for
    /// each target, the walk up to the domain. The full tier is linear in
    /// the stored chart and its depth, except for the binary searches below;
    /// the legal-set test of rules 10 and 11 walks up from each listed state
    /// to its common ancestor with the one before it, at most the depth, and
    /// what its history rows read about the chart is built once per check,
    /// the first time a list names a history state, with one sort of the
    /// lists the states write. The rows add binary searches of history
    /// defaults, as `illegal_set` in the structural pass states: for each
    /// atomic state inside a parent that a deep history stands beside, one
    /// for each listed history child of the parent that writes its own
    /// default, and one for the parent's default. The envelope's variants
    /// are returned by the JSON readers, not by `check`.
    ///
    /// [`IrIndex`] never panics on a chart `check` refuses, and its answers
    /// are exact on every chart `check` accepts.
    pub fn check(&self) -> std::result::Result<(), IrError> {
        self.check_with(&ResolveLimits::default())
    }

    /// The check of a resolved chart read from outside the crate, under
    /// `limits`; a refusal is an [`IrError`]. It applies the rules of
    /// [`check`](Self::check), in the same order.
    ///
    /// The limits give it the depth for [`IrError::TooDeep`] and nothing
    /// else. The counts of states and of transitions are applied by
    /// `ResolvedChart::from_json_with`, which refuses more than the limits
    /// allow as [`LimitExceeded`](crate::ScxmlError::LimitExceeded), and so
    /// are the steps through the defaults of history states.
    pub fn check_with(&self, limits: &ResolveLimits) -> std::result::Result<(), IrError> {
        self.check_within(limits, usize::MAX).unwrap_or(Ok(()))
    }

    /// The answer of [`check_with`](Self::check_with), `None` when the lists
    /// take more than `max_history_steps` steps through the defaults of
    /// history states.
    pub(crate) fn check_within(
        &self,
        limits: &ResolveLimits,
        max_history_steps: usize,
    ) -> Option<std::result::Result<(), IrError>> {
        if let Err(refusal) = self.check_structure_with(limits) {
            return Some(Err(refusal));
        }
        let index = self.index();
        let lists = ListIndex::new(&index, max_history_steps);
        let legal =
            initials_canonical(self, &index, &lists).and_then(|()| targets_canonical(self, &lists));
        if !lists.facts.get().is_none_or(ListFacts::within) {
            return None;
        }
        Some(legal.and_then(|()| {
            rows_in_document_order(self)?;
            events_canonical(self)?;
            tables_canonical(self)?;
            derived_fields(self, &index)?;
            history_defaults_enter(&lists)
        }))
    }

    /// Rules 1 to 9 of [`check`](Self::check), the structural tier, under
    /// `limits`: what an engine needs for its walks to stay inside the
    /// tables and end.
    pub(crate) fn check_structure_with(
        &self,
        limits: &ResolveLimits,
    ) -> std::result::Result<(), IrError> {
        indices_in_range(self)?;
        ids_unique(&self.states)?;
        pre_order(&self.states)?;
        depths(&self.states, limits.max_depth().get())?;
        children_match(&self.states)?;
        kinds_match(&self.states)?;
        own_transitions(self)?;
        no_transitions_where_none_belong(&self.states)?;
        initials_in_range(self)
    }
}

/// Why a resolved chart read from outside the crate is refused: its envelope, or a rule of
/// the chart's structure, names and derived fields.
///
/// It names states and transitions by position (`StateId`, `TransitionId`), not by id
/// text, since an id may itself be what is wrong.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum IrError {
    /// The envelope names a format that is not this crate's.
    #[error("unknown format '{}'", bounded(.found))]
    UnknownFormat {
        /// The format as written.
        found: String,
    },
    /// The envelope names a layout this build does not read.
    #[error("unknown layout {found}")]
    UnknownLayout {
        /// The layout as written.
        found: u32,
    },
    /// The envelope states a fingerprint version this build cannot compute.
    #[error("unknown fingerprint version {found}")]
    UnknownFingerprintVersion {
        /// The version as written.
        found: u32,
    },
    /// The fingerprint the envelope states is not the one the chart computes to.
    #[error("the stated fingerprint is not the chart's")]
    FingerprintMismatch {
        /// The fingerprint the envelope states.
        stated: Fingerprint,
        /// The fingerprint the chart computes to.
        computed: Fingerprint,
    },
    /// A state has an empty id.
    #[error("state {state} has an empty id")]
    EmptyId {
        /// The state.
        state: StateId,
    },
    /// The id of a state holds XML white space (space, tab, line feed or
    /// carriage return). Every reader splits targets and initial lists at
    /// white space, so none can name the state. `resolve` refuses such a
    /// chart as `ScxmlError::UnsafeIdentifier`.
    #[error("the id of state {state} holds XML white space")]
    WhiteSpaceInId {
        /// The state.
        state: StateId,
    },
    /// A state repeats the id of an earlier state.
    #[error("state {state} repeats the id of state {first}")]
    DuplicateId {
        /// The state that repeats the id.
        state: StateId,
        /// The earlier state with that id.
        first: StateId,
    },
    /// The parent of a state is not the state just before it or one of that
    /// state's ancestors, so the states are not in pre-order. This covers a
    /// cycle of parents, a parent that comes after its child and a parent of
    /// the first state.
    #[error(
        "the parent of state {state} is not the state before it or one of that state's ancestors"
    )]
    ParentOrder {
        /// The state.
        state: StateId,
    },
    /// The depth of a state is not its parent's plus one.
    #[error("the depth of state {state} is not its parent's plus one")]
    Depth {
        /// The state.
        state: StateId,
    },
    /// A state is nested deeper than the depth limit.
    #[error("state {state} is nested deeper than {limit}")]
    TooDeep {
        /// The state.
        state: StateId,
        /// The depth limit.
        limit: usize,
    },
    /// The children a state lists are not the states whose parent it is.
    #[error("the children of state {state} are not the states whose parent it is")]
    Children {
        /// The state.
        state: StateId,
    },
    /// A state lists a child that is missing.
    #[error("state {state} lists child {child}, which is missing")]
    MissingChild {
        /// The state.
        state: StateId,
        /// The child it lists.
        child: StateId,
    },
    /// The kind of a state does not agree with its children.
    #[error("the kind of state {state} does not agree with its children")]
    Kind {
        /// The state.
        state: StateId,
    },
    /// A final state is a child of a parallel state, which holds regions
    /// and history states only.
    #[error("final state {state} is a child of parallel state {parallel}")]
    FinalInParallel {
        /// The final state.
        state: StateId,
        /// The parallel state it is a child of.
        parallel: StateId,
    },
    /// The transitions a state lists are not the rows whose source it is.
    #[error("the transitions state {state} lists are not the rows whose source it is")]
    OwnTransitions {
        /// The state.
        state: StateId,
    },
    /// A final or a history state lists transitions.
    #[error("state {state} is a final or history state and lists transitions")]
    TransitionsNotAllowed {
        /// The state.
        state: StateId,
    },
    /// An initial target does not resolve.
    #[error("an initial target does not resolve")]
    Initial {
        /// The state whose initial it is, `None` for the chart's.
        state: Option<StateId>,
    },
    /// An index is outside the table it indexes.
    #[error("index {index} is outside the {table} table")]
    OutOfRange {
        /// The table.
        table: IrTable,
        /// The index.
        index: u32,
        /// The state that holds the index, when a state does.
        state: Option<StateId>,
        /// The transition that holds the index, when a transition does.
        transition: Option<TransitionId>,
    },
    /// The event lists are not the ones the descriptors and actions give: a
    /// transition's descriptors are not their canonical list, or `events` or
    /// `internal_events` is not the list the chart derives.
    #[error("the event lists are not the ones the descriptors and actions give")]
    EventsNotCanonical,
    /// The guard, action and invocation tables are not the ones the chart
    /// interns to, an action of the table nested past the bound included.
    #[error("the guard, action and invocation tables are not the ones the chart interns to")]
    TablesNotCanonical,
    /// The targets of a transition are not in canonical order.
    #[error("the targets of transition {transition} are not in canonical order")]
    TargetsNotCanonical {
        /// The transition.
        transition: TransitionId,
    },
    /// The transition table is not in document order: a walk of the states
    /// in pre-order cannot reach this row's source after the row before it.
    #[error("transition {transition} is not in document order")]
    RowOrder {
        /// The first row out of order.
        transition: TransitionId,
    },
    /// A list of states is not a legal state specification (W3C SCXML
    /// 3.11) for some records its history states can hold: once each
    /// history state is replaced by a record it can hold or by its default
    /// (W3C SCXML 3.10.2), the states `first` and `second` stand for are one
    /// an ancestor of the other, or neither and their nearest common
    /// ancestor is not a parallel state, so they cannot be active together.
    /// These are the tests of the structural pass of `resolve`, which names
    /// what it leaves to the run. The list is named by what holds it: a
    /// transition's targets (`transition`), a state's initial list or a
    /// history state's written default (`state`), or the chart's initial
    /// list (neither). `first` comes before `second` in the list.
    #[error("states {first} and {second} of one list are not a legal state specification")]
    IllegalSet {
        /// The state whose initial list or history default it is.
        state: Option<StateId>,
        /// The transition whose targets it is.
        transition: Option<TransitionId>,
        /// The earlier of the two states.
        first: StateId,
        /// The later of the two states.
        second: StateId,
    },
    /// A cycle of written history defaults can be reached from a history
    /// state, so replacing it by its default never ends.
    #[error("the default of history state {state} reaches a cycle of defaults")]
    HistoryDefaultCycle {
        /// The history state.
        state: StateId,
    },
    /// A derived field differs from a fresh derivation from the primary fields.
    #[error("{field} differs from a fresh derivation")]
    DerivedMismatch {
        /// The field.
        field: DerivedField,
        /// The state that holds the field, when a state does.
        state: Option<StateId>,
        /// The transition that holds the field, when a transition does.
        transition: Option<TransitionId>,
    },
}

/// A table of the resolved chart, the `table` of `IrError::OutOfRange`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IrTable {
    /// The states.
    States,
    /// The transitions.
    Transitions,
    /// The guards.
    Guards,
    /// The actions.
    Actions,
    /// The invokes.
    Invokes,
}

impl fmt::Display for IrTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::States => "states",
            Self::Transitions => "transitions",
            Self::Guards => "guards",
            Self::Actions => "actions",
            Self::Invokes => "invokes",
        })
    }
}

/// A derived field of the resolved chart, the `field` of `IrError::DerivedMismatch`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DerivedField {
    /// The domain of a transition, or of a state's default entry.
    Domain,
    /// The entry set of a transition, or a state's default entry.
    Entry,
    /// The history targets of a transition, or of a state's default entry.
    History,
    /// The default of a history state.
    HistoryDefault,
    /// The entry set of the chart's initial configuration.
    InitialEntry,
}

impl fmt::Display for DerivedField {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Domain => "the domain",
            Self::Entry => "the entry set",
            Self::History => "the history targets",
            Self::HistoryDefault => "the history default",
            Self::InitialEntry => "the initial entry",
        })
    }
}

type Checked = std::result::Result<(), IrError>;

/// The entry that holds an index, for [`IrError::OutOfRange`].
#[derive(Clone, Copy)]
struct Holder {
    state: Option<StateId>,
    transition: Option<TransitionId>,
}

impl Holder {
    const CHART: Self = Self {
        state: None,
        transition: None,
    };

    fn state(i: usize) -> Self {
        Self {
            state: Some(StateId::new(position(i))),
            transition: None,
        }
    }

    fn transition(i: usize) -> Self {
        Self {
            state: None,
            transition: Some(TransitionId::new(position(i))),
        }
    }
}

/// `Ok` when each of `indices` is below `len`, else the first one out of
/// range as [`IrError::OutOfRange`] of `table`, held by `holder`.
fn in_range(
    table: IrTable,
    len: usize,
    indices: impl IntoIterator<Item = usize>,
    holder: Holder,
) -> Checked {
    for index in indices {
        note_check_step();
        if index >= len {
            return Err(IrError::OutOfRange {
                table,
                index: position(index),
                state: holder.state,
                transition: holder.transition,
            });
        }
    }
    Ok(())
}

/// The states an entry set names: its domain, its entry list and its
/// history targets.
fn entry_states(entry: &ExitEntry) -> impl Iterator<Item = usize> + '_ {
    let domain = match entry.domain {
        Domain::State(s) | Domain::ThroughHistory { upper: Some(s), .. } => Some(s.index()),
        Domain::Targetless | Domain::Root | Domain::ThroughHistory { upper: None } => None,
    };
    domain
        .into_iter()
        .chain(entry.entry.iter().map(|s| s.index()))
        .chain(entry.history.iter().map(|h| h.state.index()))
}

/// Rule 1: every index is inside its table; a child out of range is
/// [`IrError::MissingChild`].
fn indices_in_range(chart: &ResolvedChart) -> Checked {
    let states = chart.states.len();
    let rows = chart.transitions.len();
    let guards = chart.guards.len();
    let actions = chart.actions.len();
    let invokes = chart.invokes.len();

    in_range(
        IrTable::States,
        states,
        entry_states(&chart.initial_entry),
        Holder::CHART,
    )?;
    in_range(
        IrTable::Actions,
        actions,
        chart.script_id.map(|a| a.index()),
        Holder::CHART,
    )?;
    for (i, s) in chart.states.iter().enumerate() {
        let holder = Holder::state(i);
        in_range(
            IrTable::States,
            states,
            s.parent.map(StateId::index),
            holder,
        )?;
        for child in &s.children {
            note_check_step();
            if child.index() >= states {
                return Err(IrError::MissingChild {
                    state: StateId::new(position(i)),
                    child: *child,
                });
            }
        }
        if let Some(entry) = &s.default_entry {
            in_range(IrTable::States, states, entry_states(entry), holder)?;
        }
        let own_actions = s
            .initial_action_ids
            .iter()
            .chain(&s.on_entry_ids)
            .chain(&s.on_exit_ids)
            .map(|a| a.index());
        in_range(IrTable::Actions, actions, own_actions, holder)?;
        in_range(
            IrTable::Transitions,
            rows,
            s.transitions.iter().map(|t| t.index()),
            holder,
        )?;
        if let Some(default) = &s.history_default {
            if let HistoryDefaultTargets::Written {
                targets,
                action_ids,
            } = &default.targets
            {
                in_range(
                    IrTable::States,
                    states,
                    targets.iter().map(|t| t.index()),
                    holder,
                )?;
                in_range(
                    IrTable::Actions,
                    actions,
                    action_ids.iter().map(|a| a.index()),
                    holder,
                )?;
            }
            if let HistoryDefaultEntry::Stored(entry) = &default.entry {
                in_range(IrTable::States, states, entry_states(entry), holder)?;
            }
        }
        in_range(
            IrTable::Invokes,
            invokes,
            s.invoke_ids.iter().map(|v| v.index()),
            holder,
        )?;
    }
    for (i, t) in chart.transitions.iter().enumerate() {
        let holder = Holder::transition(i);
        in_range(IrTable::States, states, [t.source.index()], holder)?;
        in_range(
            IrTable::Guards,
            guards,
            t.guard_id.map(|g| g.index()),
            holder,
        )?;
        in_range(
            IrTable::States,
            states,
            t.targets.iter().map(|s| s.index()),
            holder,
        )?;
        in_range(
            IrTable::Actions,
            actions,
            t.action_ids.iter().map(|a| a.index()),
            holder,
        )?;
        in_range(IrTable::States, states, entry_states(&t.exit_entry), holder)?;
    }
    for invoke in &chart.invokes {
        in_range(
            IrTable::Actions,
            actions,
            invoke.finalize_ids.iter().map(|a| a.index()),
            Holder::CHART,
        )?;
    }
    Ok(())
}

/// Rule 2: every id non-empty and free of XML white space, and no id
/// repeated.
fn ids_unique(states: &[ResolvedState]) -> Checked {
    let mut first: HashMap<&str, StateId> = HashMap::with_capacity(states.len());
    for (i, s) in states.iter().enumerate() {
        note_check_step();
        let state = StateId::new(position(i));
        if s.id.is_empty() {
            return Err(IrError::EmptyId { state });
        }
        if s.id.contains(is_xml_space) {
            return Err(IrError::WhiteSpaceInId { state });
        }
        if let Some(&first) = first.get(s.id.as_str()) {
            return Err(IrError::DuplicateId { state, first });
        }
        first.insert(s.id.as_str(), state);
    }
    Ok(())
}

/// Rule 3: the states are in pre-order. One stack holds the chain from the
/// top-level ancestor of the state before down to that state; each state is
/// pushed once and popped at most once.
fn pre_order(states: &[ResolvedState]) -> Checked {
    let mut chain: Vec<usize> = Vec::new();
    for (i, s) in states.iter().enumerate() {
        note_check_step();
        match s.parent {
            None => {
                for _ in chain.drain(..) {
                    note_check_step();
                }
            }
            Some(parent) => {
                while chain.last().is_some_and(|&top| top != parent.index()) {
                    note_check_step();
                    chain.pop();
                }
                if chain.is_empty() {
                    return Err(IrError::ParentOrder {
                        state: StateId::new(position(i)),
                    });
                }
            }
        }
        chain.push(i);
    }
    Ok(())
}

/// Rule 4: each depth is the parent's plus one, and within `limit`. Rule 3
/// holds, so the parent's depth is checked before its child's.
fn depths(states: &[ResolvedState], limit: usize) -> Checked {
    for (i, s) in states.iter().enumerate() {
        note_check_step();
        let state = StateId::new(position(i));
        let expected = match s.parent {
            None => Some(0),
            Some(p) => states.get(p.index()).and_then(|p| p.depth.checked_add(1)),
        };
        if expected != Some(s.depth) {
            return Err(IrError::Depth { state });
        }
        if usize::try_from(s.depth).ok().is_none_or(|d| d > limit) {
            return Err(IrError::TooDeep { state, limit });
        }
    }
    Ok(())
}

/// Rule 5: each state's children are, in order, the states whose parent it
/// is. One pass over the states matches each child against the next entry
/// of its parent's list; a list that is longer than its matches, or that
/// disagrees with one, marks the parent, and the first state marked is
/// returned.
fn children_match(states: &[ResolvedState]) -> Checked {
    let mut next = vec![0usize; states.len()];
    let mut wrong = vec![false; states.len()];
    for (i, s) in states.iter().enumerate() {
        note_check_step();
        let Some(p) = s.parent.map(StateId::index) else {
            continue;
        };
        let (Some(parent), Some(at)) = (states.get(p), next.get_mut(p)) else {
            continue;
        };
        if parent.children.get(*at).map(|c| c.index()) != Some(i)
            && let Some(flag) = wrong.get_mut(p)
        {
            *flag = true;
        }
        *at += 1;
    }
    for (p, s) in states.iter().enumerate() {
        note_check_step();
        if wrong[p] || next[p] != s.children.len() {
            return Err(IrError::Children {
                state: StateId::new(position(p)),
            });
        }
    }
    Ok(())
}

/// Rule 6: each state's kind agrees with its children.
fn kinds_match(states: &[ResolvedState]) -> Checked {
    let is_history = |c: &StateId| {
        note_check_step();
        states
            .get(c.index())
            .is_some_and(|c| matches!(c.kind, StateKind::History(_)))
    };
    for (i, s) in states.iter().enumerate() {
        note_check_step();
        let agrees = match s.kind {
            StateKind::Atomic | StateKind::Final => s.children.is_empty(),
            StateKind::History(_) => s.children.is_empty() && s.parent.is_some(),
            StateKind::Compound | StateKind::Parallel => s.children.iter().any(|c| !is_history(c)),
        };
        if !agrees {
            return Err(IrError::Kind {
                state: StateId::new(position(i)),
            });
        }
        if let (StateKind::Final, Some(parent)) = (s.kind, s.parent)
            && states
                .get(parent.index())
                .is_some_and(|p| matches!(p.kind, StateKind::Parallel))
        {
            return Err(IrError::FinalInParallel {
                state: StateId::new(position(i)),
                parallel: parent,
            });
        }
    }
    Ok(())
}

/// Rule 7: each state's transitions are, in order, the rows whose source it
/// is, matched as rule 5 matches children.
fn own_transitions(chart: &ResolvedChart) -> Checked {
    let states = &chart.states;
    let mut next = vec![0usize; states.len()];
    let mut wrong = vec![false; states.len()];
    for (i, t) in chart.transitions.iter().enumerate() {
        note_check_step();
        let s = t.source.index();
        let (Some(source), Some(at)) = (states.get(s), next.get_mut(s)) else {
            continue;
        };
        if source.transitions.get(*at).map(|t| t.index()) != Some(i)
            && let Some(flag) = wrong.get_mut(s)
        {
            *flag = true;
        }
        *at += 1;
    }
    for (s, state) in states.iter().enumerate() {
        note_check_step();
        if wrong[s] || next[s] != state.transitions.len() {
            return Err(IrError::OwnTransitions {
                state: StateId::new(position(s)),
            });
        }
    }
    Ok(())
}

/// Rule 8: a final or a history state lists no transition.
fn no_transitions_where_none_belong(states: &[ResolvedState]) -> Checked {
    for (i, s) in states.iter().enumerate() {
        note_check_step();
        let none_belong = matches!(s.kind, StateKind::Final | StateKind::History(_));
        if none_belong && !s.transitions.is_empty() {
            return Err(IrError::TransitionsNotAllowed {
                state: StateId::new(position(i)),
            });
        }
    }
    Ok(())
}

/// Rule 9: every initial list inside the state table, and a chart with
/// states has an initial list.
fn initials_in_range(chart: &ResolvedChart) -> Checked {
    let n = chart.states.len();
    let inside = |list: &[StateId]| {
        list.iter().all(|s| {
            note_check_step();
            s.index() < n
        })
    };
    if (n > 0 && chart.initial.is_empty()) || !inside(&chart.initial) {
        return Err(IrError::Initial { state: None });
    }
    for (i, s) in chart.states.iter().enumerate() {
        note_check_step();
        if !inside(&s.initial) {
            return Err(IrError::Initial {
                state: Some(StateId::new(position(i))),
            });
        }
    }
    Ok(())
}

/// Whether `list` is in document order without repeats.
fn increasing(list: &[StateId]) -> bool {
    list.windows(2).all(|w| {
        note_check_step();
        w[0].index() < w[1].index()
    })
}

/// Rule 10: the initial lists in document order, a compound state's not
/// empty and below it, every other state's empty.
fn initials_canonical(
    chart: &ResolvedChart,
    index: &IrIndex<'_>,
    lists: &ListIndex<'_, '_>,
) -> Checked {
    if !increasing(&chart.initial) {
        return Err(IrError::Initial { state: None });
    }
    legal_set(lists, &chart.initial, Holder::CHART, Site::Chart)?;
    for (i, s) in chart.states.iter().enumerate() {
        note_check_step();
        let at = StateId::new(position(i));
        let agrees = match s.kind {
            StateKind::Compound => {
                !s.initial.is_empty()
                    && increasing(&s.initial)
                    && s.initial.iter().all(|&c| index.is_descendant(c, at))
            }
            _ => s.initial.is_empty(),
        };
        if !agrees {
            return Err(IrError::Initial { state: Some(at) });
        }
        legal_set(lists, &s.initial, Holder::state(i), Site::Initial)?;
    }
    Ok(())
}

/// Rule 11, its last part: the rows in document order. The walk enters the
/// states in pre-order, leaves each once, and for each row goes only as far
/// as it must: until the row's source is the innermost state it holds open.
/// A row the walk cannot reach that way stands before the row it follows in
/// document order. The structural tier has put the states in pre-order, so
/// the walk is linear in the states and the rows.
fn rows_in_document_order(chart: &ResolvedChart) -> Checked {
    let states = &chart.states;
    let mut open: Vec<usize> = Vec::new();
    let mut next = 0usize;
    for (row, t) in chart.transitions.iter().enumerate() {
        let source = t.source.index();
        while open.last() != Some(&source) {
            note_check_step();
            match states.get(next) {
                Some(s) if s.parent.map(StateId::index) == open.last().copied() => {
                    open.push(next);
                    next += 1;
                }
                _ => {
                    if open.pop().is_none() {
                        return Err(IrError::RowOrder {
                            transition: TransitionId::new(position(row)),
                        });
                    }
                }
            }
        }
    }
    Ok(())
}

/// Rule 11: the targets of each transition and those each history default
/// writes in document order without repeats, a history default's not empty.
fn targets_canonical(chart: &ResolvedChart, index: &ListIndex<'_, '_>) -> Checked {
    for (i, t) in chart.transitions.iter().enumerate() {
        note_check_step();
        if !increasing(&t.targets) {
            return Err(IrError::TargetsNotCanonical {
                transition: TransitionId::new(position(i)),
            });
        }
        let site = Site::Row {
            source: t.source.index(),
            internal: t.transition_type == TransitionType::Internal,
        };
        legal_set(index, &t.targets, Holder::transition(i), site)?;
    }
    for (i, s) in chart.states.iter().enumerate() {
        note_check_step();
        if let Some(HistoryDefault {
            targets: HistoryDefaultTargets::Written { targets, .. },
            ..
        }) = &s.history_default
        {
            if targets.is_empty() || !increasing(targets) {
                return Err(mismatch(DerivedField::HistoryDefault, Some(i), None));
            }
            legal_set(index, targets, Holder::state(i), Site::Default)?;
        }
    }
    Ok(())
}

/// `Ok` when `list`, in document order, is a legal state specification at
/// `site` by the rule of the structural pass ([`illegal_set`]), else its
/// first two states that are not, as [`IrError::IllegalSet`] held by
/// `holder`.
fn legal_set(index: &ListIndex<'_, '_>, list: &[StateId], holder: Holder, site: Site) -> Checked {
    let mut listed: Vec<(usize, usize)> = list
        .iter()
        .enumerate()
        .map(|(written, s)| {
            note_check_step();
            (s.index(), written)
        })
        .collect();
    match illegal_set(index, &mut listed, site) {
        None => Ok(()),
        Some((first, second)) => Err(IrError::IllegalSet {
            state: holder.state,
            transition: holder.transition,
            first: list[first],
            second: list[second],
        }),
    }
}

/// Rule 15: no history state's default reaches a cycle of defaults, by the
/// rule of the structural pass ([`histories_reaching_a_cycle`]); else the
/// first history state whose default does, as
/// [`IrError::HistoryDefaultCycle`].
fn history_defaults_enter(lists: &ListIndex<'_, '_>) -> Checked {
    match histories_reaching_a_cycle(lists).first() {
        None => Ok(()),
        Some(&h) => Err(IrError::HistoryDefaultCycle {
            state: StateId::new(position(h)),
        }),
    }
}

/// The resolved chart's states as the legal-set test reads them, on a
/// chart the structural tier admits: its states in pre-order, each parent
/// before its child, with what the history rows of the test read about
/// them built at most once per check, the first time a list names a
/// history state.
struct ListIndex<'i, 'a> {
    index: &'i IrIndex<'a>,
    facts: OnceCell<ListFacts>,
    max_history_steps: usize,
}

impl<'i, 'a> ListIndex<'i, 'a> {
    fn new(index: &'i IrIndex<'a>, max_history_steps: usize) -> Self {
        Self {
            index,
            facts: OnceCell::new(),
            max_history_steps,
        }
    }
}

impl SetTree for ListIndex<'_, '_> {
    fn state_count(&self) -> usize {
        self.index.states().len()
    }

    fn holds(&self, outer: usize, inner: usize) -> bool {
        self.index
            .is_descendant(StateId::new(position(inner)), StateId::new(position(outer)))
    }

    fn parent_of(&self, state: usize) -> Option<usize> {
        self.index
            .states()
            .get(state)
            .and_then(|s| s.parent)
            .map(StateId::index)
    }

    fn kind(&self, state: usize) -> Option<StateKind> {
        self.index.states().get(state).map(|s| s.kind)
    }

    fn written(&self, state: usize, out: &mut Vec<usize>) -> bool {
        let Some(s) = self.index.states().get(state) else {
            return false;
        };
        let list = match (s.kind, &s.history_default) {
            (
                StateKind::History(_),
                Some(HistoryDefault {
                    targets: HistoryDefaultTargets::Written { targets, .. },
                    ..
                }),
            ) => targets,
            (StateKind::Compound, _) => &s.initial,
            _ => return false,
        };
        out.extend(list.iter().map(|t| {
            note_check_step();
            t.index()
        }));
        true
    }

    fn resting_children(&self, state: usize, out: &mut Vec<usize>) {
        let states = self.index.states();
        let Some(s) = states.get(state) else {
            return;
        };
        out.extend(s.children.iter().map(|c| c.index()).filter(|&c| {
            note_check_step();
            states
                .get(c)
                .is_some_and(|child| !matches!(child.kind, StateKind::History(_)))
        }));
    }

    fn facts(&self) -> &ListFacts {
        self.facts
            .get_or_init(|| ListFacts::new(self, self.max_history_steps))
    }

    fn note_parent_step(&self) {
        note_check_step();
    }
}

/// Rule 12: each descriptor list canonical, and the two lists of events
/// those the chart derives.
fn events_canonical(chart: &ResolvedChart) -> Checked {
    let mut names: BTreeSet<&str> = BTreeSet::new();
    for t in &chart.transitions {
        note_check_step();
        if !t.descriptors.is_empty() {
            let mut written = String::new();
            for (k, d) in t.descriptors.iter().enumerate() {
                note_check_step();
                if k > 0 {
                    written.push(' ');
                }
                written.push_str(&d.to_string());
            }
            if EventDescriptor::parse_list(&written).as_deref() != Some(t.descriptors.as_slice()) {
                return Err(IrError::EventsNotCanonical);
            }
        }
        names.extend(t.descriptors.iter().filter_map(EventDescriptor::name));
    }
    let listed = chart.events.len() == names.len()
        && chart.events.iter().zip(&names).all(|(e, n)| {
            note_check_step();
            e.as_str() == *n
        });
    if !listed || super::internal_events(&chart.states, &chart.actions) != chart.internal_events {
        return Err(IrError::EventsNotCanonical);
    }
    Ok(())
}

/// The interner's walk ([`refs::walk`]) over a chart's stored ids: the next
/// guard and the next action a first use must name.
struct Walk<'c> {
    chart: &'c ResolvedChart,
    guard_at: HashMap<&'c str, usize>,
    next_guard: usize,
    next_action: usize,
}

impl Walk<'_> {
    /// A use of the guard at `g`: a first use is the next guard of the table.
    fn guard(&mut self, g: usize) -> Checked {
        note_check_step();
        match g.cmp(&self.next_guard) {
            std::cmp::Ordering::Less => Ok(()),
            std::cmp::Ordering::Equal => {
                self.next_guard += 1;
                Ok(())
            }
            std::cmp::Ordering::Greater => Err(IrError::TablesNotCanonical),
        }
    }

    /// A use of the action `id`: a first use is the next action of the
    /// table, and uses the conditions of its `<if>`s, trimmed, in the order
    /// the interner meets them.
    fn action(&mut self, id: ActionId) -> Checked {
        note_check_step();
        match id.index().cmp(&self.next_action) {
            std::cmp::Ordering::Less => Ok(()),
            std::cmp::Ordering::Greater => Err(IrError::TablesNotCanonical),
            std::cmp::Ordering::Equal => {
                self.next_action += 1;
                let chart = self.chart;
                match chart.actions.get(id.index()) {
                    Some(action) => self.conditions(action),
                    None => Err(IrError::TablesNotCanonical),
                }
            }
        }
    }

    /// The conditions of `action`'s `<if>`s, trimmed, in the order the
    /// interner meets them ([`refs::conditions`]). The nesting is bounded by
    /// the table's bound, checked before the walk.
    fn conditions(&mut self, action: &Action) -> Checked {
        refs::conditions(action, &mut |c| {
            note_check_step();
            if c.trim() != c.as_str() {
                return Err(IrError::TablesNotCanonical);
            }
            let Some(&g) = self.guard_at.get(c.as_str()) else {
                return Err(IrError::TablesNotCanonical);
            };
            self.guard(g)
        })
    }

    /// Uses of the actions `ids`, in order.
    fn actions(&mut self, ids: &[ActionId]) -> Checked {
        ids.iter().try_for_each(|&id| self.action(id))
    }
}

/// Rule 13: the tables are the ones the chart interns to.
fn tables_canonical(chart: &ResolvedChart) -> Checked {
    // Before anything hashes an action, each of which recurses once a level.
    if action_depth_past_bound([chart.actions.as_slice()]).is_some() {
        return Err(IrError::TablesNotCanonical);
    }
    let mut guard_at: HashMap<&str, usize> = HashMap::with_capacity(chart.guards.len());
    for (i, g) in chart.guards.iter().enumerate() {
        note_check_step();
        if g.is_empty() || g.trim() != g.as_str() || guard_at.insert(g.as_str(), i).is_some() {
            return Err(IrError::TablesNotCanonical);
        }
    }
    let mut seen: HashSet<&Action> = HashSet::with_capacity(chart.actions.len());
    for a in &chart.actions {
        note_check_step();
        if !seen.insert(a) {
            return Err(IrError::TablesNotCanonical);
        }
    }
    let mut walk = Walk {
        chart,
        guard_at,
        next_guard: 0,
        next_action: 0,
    };
    let mut next_invoke = 0usize;
    let counts = chart
        .states
        .iter()
        .map(|s| (s.invoke_ids.len(), s.transitions.len()));
    for slot in refs::walk(counts) {
        note_check_step();
        let state = |i: usize| chart.states.get(i);
        let row = |i: usize, k: usize| {
            state(i)
                .and_then(|s| s.transitions.get(k))
                .and_then(|t| chart.transitions.get(t.index()))
        };
        match slot {
            Slot::OnEntry(i) => {
                walk.actions(state(i).map_or(&[][..], |s| s.on_entry_ids.as_slice()))?
            }
            Slot::InitialActions(i) => {
                walk.actions(state(i).map_or(&[][..], |s| s.initial_action_ids.as_slice()))?;
            }
            Slot::OnExit(i) => {
                walk.actions(state(i).map_or(&[][..], |s| s.on_exit_ids.as_slice()))?
            }
            Slot::Finalize(i, k) => {
                let Some(v) = state(i).and_then(|s| s.invoke_ids.get(k)) else {
                    continue;
                };
                if v.index() != next_invoke {
                    return Err(IrError::TablesNotCanonical);
                }
                next_invoke += 1;
                let finalize = chart
                    .invokes
                    .get(v.index())
                    .map_or(&[][..], |i| i.finalize_ids.as_slice());
                walk.actions(finalize)?;
            }
            Slot::HistoryDefault(i) => {
                let written = state(i)
                    .and_then(|s| s.history_default.as_ref())
                    .and_then(|d| match &d.targets {
                        HistoryDefaultTargets::Written { action_ids, .. } => Some(action_ids),
                        HistoryDefaultTargets::ParentsDefault => None,
                    });
                walk.actions(written.map_or(&[][..], |ids| ids.as_slice()))?;
            }
            Slot::Guard(i, k) => {
                if let Some(g) = row(i, k).and_then(|r| r.guard_id) {
                    if chart.guard(g).is_none_or(str::is_empty) {
                        return Err(IrError::TablesNotCanonical);
                    }
                    walk.guard(GuardId::index(g))?;
                }
            }
            Slot::Actions(i, k) => {
                walk.actions(row(i, k).map_or(&[][..], |r| r.action_ids.as_slice()))?
            }
            Slot::Script => {
                if let Some(script) = chart.script_id {
                    let is_script = chart
                        .action(script)
                        .is_some_and(|a| matches!(a.kind, ActionKind::Script { .. }));
                    if !is_script {
                        return Err(IrError::TablesNotCanonical);
                    }
                    walk.action(script)?;
                }
            }
        }
    }
    let whole = next_invoke == chart.invokes.len()
        && walk.next_action == chart.actions.len()
        && walk.next_guard == chart.guards.len();
    if whole {
        Ok(())
    } else {
        Err(IrError::TablesNotCanonical)
    }
}

/// `IrError::DerivedMismatch` of `field`, held by the state at `state` or
/// the transition at `transition`.
fn mismatch(field: DerivedField, state: Option<usize>, transition: Option<usize>) -> IrError {
    IrError::DerivedMismatch {
        field,
        state: state.map(|i| StateId::new(position(i))),
        transition: transition.map(|i| TransitionId::new(position(i))),
    }
}

/// Whether the entry list and the history targets of `stored` are those
/// `enter` builds for `targets` below `upper`, built with a bound of one id
/// more than `stored` lists: `(entry, history)`.
fn fresh(
    index: &IrIndex<'_>,
    targets: &BTreeSet<usize>,
    upper: Option<usize>,
    stored: &ExitEntry,
) -> (bool, bool) {
    let cap = stored.entry.len().saturating_add(1);
    let (built, ids) = entry_exit::built_within(index, targets, upper, stored.domain.clone(), cap);
    note_fresh(ids);
    match built {
        None => (false, false),
        Some(built) => (built.entry == stored.entry, built.history == stored.history),
    }
}

/// Rule 14: every derived field is the one a fresh derivation gives.
fn derived_fields(chart: &ResolvedChart, index: &IrIndex<'_>) -> Checked {
    let n = chart.states.len();
    let own: Vec<Option<Vec<usize>>> = (0..n)
        .map(|i| {
            note_check_step();
            default_targets(index, i)
        })
        .collect();
    let shareable = shareable(index, &own);
    let unshared = unshared_defaults(index, &shareable);
    for (i, s) in chart.states.iter().enumerate() {
        note_check_step();
        let history = matches!(s.kind, StateKind::History(_));
        let agrees = match (&s.history_default, history) {
            (None, false) => true,
            (Some(d), true) => {
                match (
                    entry_reference(index, &own, &shareable, &unshared, i, &d.targets),
                    &d.entry,
                ) {
                    (Some(reference), stored) => *stored == reference,
                    (None, HistoryDefaultEntry::Stored(stored)) => {
                        let upper = s.parent.map(StateId::index);
                        let targets: BTreeSet<usize> =
                            default_targets_of(index, &unshared, i, &d.targets)
                                .into_iter()
                                .collect();
                        let domain = match upper {
                            Some(p) => Domain::State(StateId::new(position(p))),
                            None => Domain::Root,
                        };
                        let (entry, history) = fresh(index, &targets, upper, stored);
                        stored.domain == domain && entry && history
                    }
                    (None, _) => false,
                }
            }
            _ => false,
        };
        if !agrees {
            return Err(mismatch(DerivedField::HistoryDefault, Some(i), None));
        }
    }
    for (i, (s, targets)) in chart.states.iter().zip(&own).enumerate() {
        note_check_step();
        match (targets, &s.default_entry) {
            (None, None) => {}
            (Some(targets), Some(stored)) => {
                if stored.domain != Domain::State(StateId::new(position(i))) {
                    return Err(mismatch(DerivedField::Domain, Some(i), None));
                }
                let targets: BTreeSet<usize> = targets.iter().copied().collect();
                let (entry, history) = fresh(index, &targets, Some(i), stored);
                if !entry {
                    return Err(mismatch(DerivedField::Entry, Some(i), None));
                }
                if !history {
                    return Err(mismatch(DerivedField::History, Some(i), None));
                }
            }
            _ => return Err(mismatch(DerivedField::Entry, Some(i), None)),
        }
    }
    for (i, t) in chart.transitions.iter().enumerate() {
        note_check_step();
        let stored = &t.exit_entry;
        let Some((targets, upper)) =
            entry_exit::domain(index, t.source, &t.targets, t.transition_type)
        else {
            let none = ExitEntry::none();
            let field = if stored.domain != none.domain {
                Some(DerivedField::Domain)
            } else if !stored.entry.is_empty() {
                Some(DerivedField::Entry)
            } else if !stored.history.is_empty() {
                Some(DerivedField::History)
            } else {
                None
            };
            match field {
                Some(field) => return Err(mismatch(field, None, Some(i))),
                None => continue,
            }
        };
        let domain = entry_exit::transition_domain(index, t.source, &targets, upper);
        if stored.domain != domain {
            return Err(mismatch(DerivedField::Domain, None, Some(i)));
        }
        let (entry, history) = fresh(index, &targets, upper, stored);
        if !entry {
            return Err(mismatch(DerivedField::Entry, None, Some(i)));
        }
        if !history {
            return Err(mismatch(DerivedField::History, None, Some(i)));
        }
    }
    let targets: BTreeSet<usize> = chart.initial.iter().map(|s| s.index()).collect();
    let stored = &chart.initial_entry;
    let (entry, history) = fresh(index, &targets, None, stored);
    if stored.domain != Domain::Root || !entry || !history {
        return Err(mismatch(DerivedField::InitialEntry, None, None));
    }
    Ok(())
}

/// Count the steps of the check in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_check_step() {}

/// Note the ids of the last entry set the full tier built, in unit tests;
/// nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_fresh(_: usize) {}

#[cfg(test)]
thread_local! {
    /// Steps of the structural rules on this thread: one per state, row,
    /// index and stack move each rule visits.
    static CHECK_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_check_step() {
    CHECK_STEPS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
thread_local! {
    /// The ids of the last entry set the full tier built on this thread.
    static FRESH_IDS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_fresh(ids: usize) {
    FRESH_IDS.with(|v| v.set(ids));
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    use super::{CHECK_STEPS, DerivedField, FRESH_IDS, IrError, IrTable};
    use crate::depth::Depth;
    use crate::model::transition::TransitionType;
    use crate::model::{Action, HistoryKind, Invoke, State, StateKind, Statechart, Transition};
    use crate::resolve::entry_exit::ENTER_STEPS;
    use crate::resolve::{
        ActionId, Domain, EventDescriptor, ExitEntry, GuardId, HistoryDefault, HistoryDefaultEntry,
        HistoryDefaultTargets, InvokeId, ResolveLimits, ResolvedChart, ResolvedState, StateId,
        TransitionId, entry_exit, position, resolve, resolve_with,
    };

    /// Run `f` on its own thread and wait at most 60 seconds for its answer,
    /// with the time the call took. This guards that the call ends; it
    /// asserts nothing about its cost.
    fn within_a_minute<T: Send + 'static>(
        what: &str,
        f: impl FnOnce() -> T + Send + 'static,
    ) -> (T, Duration) {
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let start = Instant::now();
            let answer = f();
            let _ = tx.send((answer, start.elapsed()));
        });
        match rx.recv_timeout(Duration::from_secs(60)) {
            Ok(answer) => answer,
            Err(e) => panic!("{what}: no answer within 60 seconds ({e})"),
        }
    }

    fn sid(i: usize) -> StateId {
        StateId::new(position(i))
    }

    fn tid(i: usize) -> TransitionId {
        TransitionId::new(position(i))
    }

    /// `p` (compound, entered at `a`) holding `a` and `b`, then the final
    /// `f`. `a` has an entry action, an invocation with a `<finalize>`
    /// action, and the one transition, on `go` to `b` with a guard and an
    /// action; the chart has a script. Positions: p 0, a 1, b 2, f 3.
    fn base() -> ResolvedChart {
        let mut a = State::atomic("a");
        a.on_entry.push(Action::raise("in"));
        let mut invoke = Invoke::new();
        invoke.finalize.push(Action::raise("done"));
        a.invokes.push(invoke);
        a.transitions.push(
            Transition::new("go", "b")
                .with_guard("ready")
                .with_action(Action::raise("out")),
        );
        let p = State::compound("p", "a", vec![a, State::atomic("b")]);
        let mut chart = Statechart::new("p", vec![p, State::final_state("f")]);
        chart.script = Some("setup".into());
        resolve(&chart).unwrap()
    }

    /// `x` holding `y` holding the atomic `z`: positions 0, 1, 2.
    fn nested() -> ResolvedChart {
        let y = State::compound("y", "z", vec![State::atomic("z")]);
        resolve(&Statechart::new(
            "x",
            vec![State::compound("x", "y", vec![y])],
        ))
        .unwrap()
    }

    /// A state with no lists, of `kind`, under `parent`, at `depth`.
    fn bare(id: &str, kind: StateKind, parent: Option<usize>, depth: u32) -> ResolvedState {
        ResolvedState {
            id: id.into(),
            kind,
            parent: parent.map(sid),
            children: Vec::new(),
            depth,
            initial: Vec::new(),
            default_entry: None,
            initial_action_ids: Vec::new(),
            on_entry_ids: Vec::new(),
            on_exit_ids: Vec::new(),
            transitions: Vec::new(),
            history_default: None,
            datamodel: Default::default(),
            invoke_ids: Vec::new(),
            donedata: Default::default(),
        }
    }

    /// A chart of `states` alone, entered at the first, with empty tables.
    fn of_states(states: Vec<ResolvedState>) -> ResolvedChart {
        let mut chart = base();
        chart.initial = vec![sid(0)];
        chart.states = states;
        chart.transitions.clear();
        chart.guards.clear();
        chart.actions.clear();
        chart.invokes.clear();
        chart.script_id = None;
        chart
    }

    /// A parent chain of `n` states with true depth fields: each but the
    /// last a compound holding the next.
    fn chain(n: usize) -> ResolvedChart {
        let states = (0..n)
            .map(|i| {
                let kind = if i + 1 < n {
                    StateKind::Compound
                } else {
                    StateKind::Atomic
                };
                let mut s = bare(&format!("s{i}"), kind, i.checked_sub(1), position(i));
                if i + 1 < n {
                    s.children.push(sid(i + 1));
                    s.initial.push(sid(i + 1));
                }
                s
            })
            .collect();
        of_states(states)
    }

    const CHAIN: usize = 100_000;

    /// One chart per structural variant and one per table of `OutOfRange`,
    /// each with the refusal `check` gives it.
    fn hostile() -> Vec<(&'static str, ResolvedChart, IrError)> {
        let edit = |f: fn(&mut ResolvedChart)| {
            let mut chart = base();
            f(&mut chart);
            chart
        };
        let unordered = {
            // [A (top, compound, children [A1]), B (top, atomic), A1 (parent A)]
            let mut a = bare("A", StateKind::Compound, None, 0);
            a.children.push(sid(2));
            a.initial.push(sid(2));
            of_states(vec![
                a,
                bare("B", StateKind::Atomic, None, 0),
                bare("A1", StateKind::Atomic, Some(0), 1),
            ])
        };
        let cycle = {
            let mut chart = nested();
            chart.states[0].parent = Some(sid(1));
            chart.states[0].initial = vec![sid(1)];
            chart.states[1].initial = vec![sid(0)];
            chart
        };
        let out_of_range =
            |table, index, state: Option<usize>, transition: Option<usize>| IrError::OutOfRange {
                table,
                index,
                state: state.map(sid),
                transition: transition.map(|t| TransitionId::new(position(t))),
            };
        vec![
            (
                "a state whose parent is itself",
                edit(|c| c.states[2].parent = Some(StateId::new(2))),
                IrError::ParentOrder { state: sid(2) },
            ),
            (
                "two compounds that are each other's parent and initial child",
                cycle,
                IrError::ParentOrder { state: sid(0) },
            ),
            (
                "states that are not in pre-order",
                unordered,
                IrError::ParentOrder { state: sid(2) },
            ),
            (
                "a 100,000-long parent chain",
                chain(CHAIN),
                IrError::TooDeep {
                    state: sid(crate::DEFAULT_MAX_DEPTH + 1),
                    limit: crate::DEFAULT_MAX_DEPTH,
                },
            ),
            (
                "a depth that is not the parent's plus one",
                edit(|c| c.states[2].depth = 5),
                IrError::Depth { state: sid(2) },
            ),
            (
                "an empty id",
                edit(|c| c.states[3].id = "".into()),
                IrError::EmptyId { state: sid(3) },
            ),
            (
                "an id that holds XML white space",
                edit(|c| c.states[3].id = "f g".into()),
                IrError::WhiteSpaceInId { state: sid(3) },
            ),
            (
                "a repeated id",
                edit(|c| c.states[2].id = "a".into()),
                IrError::DuplicateId {
                    state: sid(2),
                    first: sid(1),
                },
            ),
            (
                "a child its parent does not list",
                edit(|c| c.states[0].children.retain(|&k| k != StateId::new(2))),
                IrError::Children { state: sid(0) },
            ),
            (
                "a listed child that is missing",
                edit(|c| c.states[0].children.push(StateId::new(99))),
                IrError::MissingChild {
                    state: sid(0),
                    child: StateId::new(99),
                },
            ),
            (
                "a childless compound",
                edit(|c| c.states[2].kind = StateKind::Compound),
                IrError::Kind { state: sid(2) },
            ),
            (
                "a parallel state whose children are history states",
                edit(|c| {
                    c.states[0].kind = StateKind::Parallel;
                    c.states[1].kind = StateKind::History(HistoryKind::Shallow);
                    c.states[2].kind = StateKind::History(HistoryKind::Shallow);
                }),
                IrError::Kind { state: sid(0) },
            ),
            (
                "a final child of a parallel state",
                edit(|c| {
                    c.states[0].kind = StateKind::Parallel;
                    c.states[2].kind = StateKind::Final;
                }),
                IrError::FinalInParallel {
                    state: sid(2),
                    parallel: sid(0),
                },
            ),
            (
                "a state whose transitions are not its rows",
                edit(|c| c.states[1].transitions.clear()),
                IrError::OwnTransitions { state: sid(1) },
            ),
            (
                "a final state listing a transition",
                edit(|c| c.states[1].kind = StateKind::Final),
                IrError::TransitionsNotAllowed { state: sid(1) },
            ),
            (
                "a dangling initial",
                edit(|c| c.states[0].initial = vec![StateId::new(99)]),
                IrError::Initial {
                    state: Some(sid(0)),
                },
            ),
            (
                "an empty chart initial",
                edit(|c| c.initial.clear()),
                IrError::Initial { state: None },
            ),
            (
                "a guard id beyond its table",
                edit(|c| c.transitions[0].guard_id = Some(GuardId::new(7))),
                out_of_range(IrTable::Guards, 7, None, Some(0)),
            ),
            (
                "a target beyond the states",
                edit(|c| c.transitions[0].targets = vec![StateId::new(50)]),
                out_of_range(IrTable::States, 50, None, Some(0)),
            ),
            (
                "an entry id beyond the states",
                edit(|c| c.transitions[0].exit_entry.entry.push(StateId::new(51))),
                out_of_range(IrTable::States, 51, None, Some(0)),
            ),
            (
                "an action id beyond its table",
                edit(|c| c.states[1].on_entry_ids.push(ActionId::new(60))),
                out_of_range(IrTable::Actions, 60, Some(1), None),
            ),
            (
                "an invoke id beyond its table",
                edit(|c| c.states[1].invoke_ids.push(InvokeId::new(70))),
                out_of_range(IrTable::Invokes, 70, Some(1), None),
            ),
            (
                "a transition id beyond its table",
                edit(|c| c.states[2].transitions.push(TransitionId::new(80))),
                out_of_range(IrTable::Transitions, 80, Some(2), None),
            ),
            (
                "a finalize action id beyond its table",
                edit(|c| c.invokes[0].finalize_ids.push(ActionId::new(61))),
                out_of_range(IrTable::Actions, 61, None, None),
            ),
            (
                "a script id beyond its table",
                edit(|c| c.script_id = Some(ActionId::new(62))),
                out_of_range(IrTable::Actions, 62, None, None),
            ),
            (
                "a source beyond the states",
                edit(|c| c.transitions[0].source = StateId::new(90)),
                out_of_range(IrTable::States, 90, None, Some(0)),
            ),
            (
                "a parent beyond the states",
                edit(|c| c.states[2].parent = Some(StateId::new(91))),
                out_of_range(IrTable::States, 91, Some(2), None),
            ),
        ]
    }

    /// The chart of [`full_base`] before it is resolved: `c` (compound, entered
    /// at `x1` and `y1`) holding the parallel `par` of the regions `x` (`x1`,
    /// `x2` and the shallow history `hx`, which writes no transition) and `y`
    /// (`y1`, `y2`), and the deep history `hp`, whose default enters `x2` and
    /// `y2`; then the final `f`, whose entry action is the chart's script.
    /// `c` raises `r0` on entry and `x1` on exit; `c` resets on `reset` to `x2`
    /// and `y2`; `x1` goes on `go` to `x2` under `g1`, raising `r1`; `x2` goes
    /// on `hist` to `hx`; `y1` goes on `done` to `f` under `g2`, sending `ping`
    /// to the chart itself. `x1` and `y1` each invoke, `x1`'s with a
    /// `<finalize>` action.
    fn full_base_chart() -> Statechart {
        let mut x1 = State::atomic("x1");
        x1.on_exit.push(Action::raise("r0"));
        x1.transitions.push(
            Transition::new("go", "x2")
                .with_guard("g1")
                .with_action(Action::raise("r1")),
        );
        let mut finalized = Invoke::new();
        finalized.finalize.push(Action::raise("fin"));
        x1.invokes.push(finalized);
        let mut x2 = State::atomic("x2");
        x2.transitions.push(Transition::new("hist", "hx"));
        let x = State::compound(
            "x",
            "x1",
            vec![x1, x2, State::history("hx", HistoryKind::Shallow)],
        );
        let mut y1 = State::atomic("y1");
        y1.transitions.push(
            Transition::new("done", "f")
                .with_guard("g2")
                .with_action(Action::send_to("ping", "#_internal")),
        );
        y1.invokes.push(Invoke::new());
        let y = State::compound("y", "y1", vec![y1, State::atomic("y2")]);
        let mut hp = State::history("hp", HistoryKind::Deep);
        let mut restore = Transition::eventless("x2");
        restore.targets.push("y2".into());
        hp.transitions.push(restore);
        let par = State::parallel("par", vec![x, y, hp]);
        let mut c = State::compound("c", "x1", vec![par]);
        c.initial.push("y1".into());
        c.on_entry.push(Action::raise("r0"));
        let mut reset = Transition::new("reset", "x2");
        reset.targets.push("y2".into());
        c.transitions.push(reset);
        let mut f = State::final_state("f");
        f.on_entry.push(Action::script("setup"));
        let mut chart = Statechart::new("c", vec![c, f]);
        chart.script = Some("setup".into());
        chart
    }

    /// [`full_base_chart`] resolved. Positions: c 0, par 1, x 2, x1 3, x2 4,
    /// hx 5, y 6, y1 7, y2 8, hp 9, f 10; rows: reset 0, go 1, hist 2, done 3.
    fn full_base() -> ResolvedChart {
        resolve(&full_base_chart()).expect("the full base chart resolves")
    }

    /// The position of the state `id` of `chart`.
    fn at(chart: &ResolvedChart, id: &str) -> usize {
        chart
            .states
            .iter()
            .position(|s| s.id == id)
            .unwrap_or_else(|| panic!("no state {id}"))
    }

    /// The position of the transition of `chart` on `event`.
    fn row(chart: &ResolvedChart, event: &str) -> usize {
        chart
            .transitions
            .iter()
            .position(|t| t.descriptors == [EventDescriptor::Prefix(event.into())])
            .unwrap_or_else(|| panic!("no transition on {event}"))
    }

    /// The state `id` of `chart`, to edit.
    fn state<'c>(chart: &'c mut ResolvedChart, id: &str) -> &'c mut ResolvedState {
        let i = at(chart, id);
        &mut chart.states[i]
    }

    /// The rows of the full tier, on [`full_base`].
    fn full_rows() -> Vec<(&'static str, ResolvedChart, IrError)> {
        let base = full_base();
        let edit = |f: &dyn Fn(&mut ResolvedChart)| {
            let mut chart = base.clone();
            f(&mut chart);
            chart
        };
        let s = |id: &str| Some(sid(at(&base, id)));
        let t = |event: &str| Some(tid(row(&base, event)));
        let derived = |field, state, transition| IrError::DerivedMismatch {
            field,
            state,
            transition,
        };
        vec![
            (
                "an initial list out of order",
                edit(&|c| state(c, "c").initial.reverse()),
                IrError::Initial { state: s("c") },
            ),
            (
                "an initial that is not a descendant",
                edit(&|c| {
                    let y1 = sid(at(c, "y1"));
                    state(c, "x").initial = vec![y1];
                }),
                IrError::Initial { state: s("x") },
            ),
            (
                "targets out of order",
                edit(&|c| {
                    let reset = row(c, "reset");
                    c.transitions[reset].targets.reverse();
                }),
                IrError::TargetsNotCanonical {
                    transition: tid(row(&base, "reset")),
                },
            ),
            (
                "a history default's targets out of order",
                edit(&|c| {
                    if let Some(HistoryDefault {
                        targets: HistoryDefaultTargets::Written { targets, .. },
                        ..
                    }) = state(c, "hp").history_default.as_mut()
                    {
                        targets.reverse();
                    }
                }),
                derived(DerivedField::HistoryDefault, s("hp"), None),
            ),
            (
                "an event list out of order",
                edit(&|c| c.events.swap(0, 1)),
                IrError::EventsNotCanonical,
            ),
            (
                "a descriptor list that is not canonical",
                edit(&|c| {
                    let go = row(c, "go");
                    c.transitions[go].descriptors = vec![EventDescriptor::Prefix("go.".into())];
                }),
                IrError::EventsNotCanonical,
            ),
            (
                "internal events without a raised name",
                edit(&|c| c.internal_events.retain(|e| e != "r1")),
                IrError::EventsNotCanonical,
            ),
            (
                "a guard table out of first-use order",
                edit(&|c| {
                    c.guards.swap(0, 1);
                    for t in &mut c.transitions {
                        t.guard_id = t.guard_id.map(|g| GuardId::new(1 - g.index() as u32));
                    }
                }),
                IrError::TablesNotCanonical,
            ),
            (
                "an action written twice in the table",
                edit(&|c| {
                    let script = c.script_id.expect("the chart has a script");
                    let copy = c.actions[script.index()].clone();
                    c.script_id = Some(ActionId::new(c.actions.len() as u32));
                    c.actions.push(copy);
                }),
                IrError::TablesNotCanonical,
            ),
            (
                "invocation ids out of order",
                edit(&|c| {
                    state(c, "x1").invoke_ids = vec![InvokeId::new(1)];
                    state(c, "y1").invoke_ids = vec![InvokeId::new(0)];
                    c.invokes.swap(0, 1);
                }),
                IrError::TablesNotCanonical,
            ),
            (
                "an entry naming two siblings",
                edit(&|c| {
                    let (go, x1) = (row(c, "go"), sid(at(c, "x1")));
                    c.transitions[go].exit_entry.entry.insert(0, x1);
                }),
                derived(DerivedField::Entry, None, t("go")),
            ),
            (
                "a domain that is not an ancestor",
                edit(&|c| {
                    let (go, y) = (row(c, "go"), sid(at(c, "y")));
                    c.transitions[go].exit_entry.domain = Domain::State(y);
                }),
                derived(DerivedField::Domain, None, t("go")),
            ),
            (
                "a history list that misses a history target",
                edit(&|c| {
                    let hist = row(c, "hist");
                    c.transitions[hist].exit_entry.history.clear();
                }),
                derived(DerivedField::History, None, t("hist")),
            ),
            (
                "a history state without a default",
                edit(&|c| state(c, "hx").history_default = None),
                derived(DerivedField::HistoryDefault, s("hx"), None),
            ),
            (
                "a history default whose entry is not fresh",
                edit(&|c| {
                    if let Some(HistoryDefault {
                        entry: HistoryDefaultEntry::Stored(stored),
                        ..
                    }) = state(c, "hp").history_default.as_mut()
                    {
                        stored.entry.pop();
                    }
                }),
                derived(DerivedField::HistoryDefault, s("hp"), None),
            ),
            (
                "a history default that copies its parent's default entry",
                edit(&|c| {
                    let copy = state(c, "x").default_entry.clone().expect("x has one");
                    if let Some(d) = state(c, "hx").history_default.as_mut() {
                        d.entry = HistoryDefaultEntry::Stored(copy);
                    }
                }),
                derived(DerivedField::HistoryDefault, s("hx"), None),
            ),
            (
                "a written default read as its parent's default",
                edit(&|c| {
                    if let Some(d) = state(c, "hp").history_default.as_mut() {
                        d.targets = HistoryDefaultTargets::ParentsDefault;
                    }
                }),
                derived(DerivedField::HistoryDefault, s("hp"), None),
            ),
            (
                "a parent's default read as a substituted child",
                edit(&|c| {
                    if let Some(d) = state(c, "hx").history_default.as_mut() {
                        d.entry = HistoryDefaultEntry::SubstitutedChild;
                    }
                }),
                derived(DerivedField::HistoryDefault, s("hx"), None),
            ),
            (
                "a state's default entry that is not fresh",
                edit(&|c| {
                    let x2 = sid(at(c, "x2"));
                    if let Some(e) = state(c, "x").default_entry.as_mut() {
                        e.entry = vec![x2];
                    }
                }),
                derived(DerivedField::Entry, s("x"), None),
            ),
            (
                "an initial entry that is not fresh",
                edit(&|c| {
                    c.initial_entry.entry.pop();
                }),
                derived(DerivedField::InitialEntry, None, None),
            ),
            (
                "a domain through history where none belongs",
                edit(&|c| {
                    let (go, x) = (row(c, "go"), sid(at(c, "x")));
                    c.transitions[go].exit_entry.domain = Domain::ThroughHistory { upper: Some(x) };
                }),
                derived(DerivedField::Domain, None, t("go")),
            ),
            (
                "a transition's targets naming a parallel state beside a state of one of its regions",
                with_one_more_target(
                    &|chart| chart.states[0].transitions[0].targets = vec!["par".into()],
                    "reset",
                    "y2",
                ),
                IrError::IllegalSet {
                    state: None,
                    transition: t("reset"),
                    first: sid(at(&base, "par")),
                    second: sid(at(&base, "y2")),
                },
            ),
            (
                "a transition's targets naming two states of one region",
                with_one_more_target(
                    &|chart| chart.states[0].transitions[0].targets = vec!["x1".into()],
                    "reset",
                    "x2",
                ),
                IrError::IllegalSet {
                    state: None,
                    transition: t("reset"),
                    first: sid(at(&base, "x1")),
                    second: sid(at(&base, "x2")),
                },
            ),
            (
                "an initial list naming a parallel state beside a state of one of its regions",
                edit(&|c| {
                    let (par, y1) = (sid(at(c, "par")), sid(at(c, "y1")));
                    state(c, "c").initial = vec![par, y1];
                }),
                IrError::IllegalSet {
                    state: s("c"),
                    transition: None,
                    first: sid(at(&base, "par")),
                    second: sid(at(&base, "y1")),
                },
            ),
            (
                "the chart's initial list naming a state beside its descendant",
                edit(&|c| {
                    let (top, x1) = (sid(at(c, "c")), sid(at(c, "x1")));
                    c.initial = vec![top, x1];
                }),
                IrError::IllegalSet {
                    state: None,
                    transition: None,
                    first: sid(at(&base, "c")),
                    second: sid(at(&base, "x1")),
                },
            ),
            (
                "a history default naming a region beside a state of it",
                history_default_with_y2(),
                IrError::IllegalSet {
                    state: s("hp"),
                    transition: None,
                    first: sid(at(&base, "y")),
                    second: sid(at(&base, "y2")),
                },
            ),
            (
                "a transition's targets naming a shallow history state beside a child of its \
                 compound parent that has another",
                with_targets("reset", &["x1", "hx"]),
                IrError::IllegalSet {
                    state: None,
                    transition: t("reset"),
                    first: sid(at(&base, "x1")),
                    second: sid(at(&base, "hx")),
                },
            ),
            (
                "a transition's targets naming a deep history state beside a state of a region \
                 of its parent with a second state",
                with_targets("reset", &["y2", "hp"]),
                IrError::IllegalSet {
                    state: None,
                    transition: t("reset"),
                    first: sid(at(&base, "y2")),
                    second: sid(at(&base, "hp")),
                },
            ),
            (
                "a transition's targets naming a history state beside a state its parent cannot \
                 stand beside",
                with_targets("reset", &["hx", "f"]),
                IrError::IllegalSet {
                    state: None,
                    transition: t("reset"),
                    first: sid(at(&base, "hx")),
                    second: sid(at(&base, "f")),
                },
            ),
        ]
    }

    /// [`full_base`] with the row on `event` naming `targets`, in document
    /// order, and with the domain and the entry and history sets that the
    /// derivation of rule 14 builds for them ([`entry_exit::exit_entry`]),
    /// so that the chart breaks the legal-set rule alone: `resolve` refuses
    /// such a list, so the sets are derived here.
    fn with_targets(event: &str, targets: &[&str]) -> ResolvedChart {
        let mut ir = full_base();
        let k = row(&ir, event);
        let mut list: Vec<StateId> = targets.iter().map(|id| sid(at(&ir, id))).collect();
        list.sort_unstable_by_key(|s| s.index());
        let (source, kind) = (ir.transitions[k].source, ir.transitions[k].transition_type);
        let derived = entry_exit::exit_entry(&ir.index(), source, &list, kind);
        ir.transitions[k].targets = list;
        ir.transitions[k].exit_entry = derived;
        ir
    }

    /// [`full_base_chart`] with `edit` applied, resolved, then with the
    /// state `extra` added to the targets and to the entry set of the row on
    /// `event`: when `edit` gives that row one target and the extra state
    /// comes after every state its entry set holds below it, the entry set
    /// is the one the derivation of rule 14 builds for the two targets, so
    /// that the chart breaks the legal-set rule alone.
    fn with_one_more_target(
        edit: &dyn Fn(&mut Statechart),
        event: &str,
        extra: &str,
    ) -> ResolvedChart {
        let mut chart = full_base_chart();
        edit(&mut chart);
        let mut ir = resolve(&chart).expect("the edited chart resolves");
        let (k, s) = (row(&ir, event), sid(at(&ir, extra)));
        insert_in_order(&mut ir.transitions[k].targets, s);
        insert_in_order(&mut ir.transitions[k].exit_entry.entry, s);
        ir
    }

    /// [`full_base`] with the deep history state `hp` defaulting to the
    /// region `y` and to `y2`, a state of it, with the stored entry set rule
    /// 14 derives for them: what the default to `y` alone enters, and `y2`.
    fn history_default_with_y2() -> ResolvedChart {
        let mut chart = full_base_chart();
        chart.states[0].children[0].children[2].transitions[0].targets = vec!["y".into()];
        let mut ir = resolve(&chart).expect("the default to the region resolves");
        let y2 = sid(at(&ir, "y2"));
        if let Some(HistoryDefault {
            targets: HistoryDefaultTargets::Written { targets, .. },
            entry: HistoryDefaultEntry::Stored(stored),
        }) = state(&mut ir, "hp").history_default.as_mut()
        {
            insert_in_order(targets, y2);
            insert_in_order(&mut stored.entry, y2);
        }
        ir
    }

    /// `s` inserted into `list`, which is in document order, in its place.
    fn insert_in_order(list: &mut Vec<StateId>, s: StateId) {
        let at = list.partition_point(|e| e.index() < s.index());
        if list.get(at) != Some(&s) {
            list.insert(at, s);
        }
    }

    /// The rows of the full tier, and a row of the tables' rule that the
    /// JSON readers refuse before the check: an action of the table nested
    /// past the bound.
    fn full_tier() -> Vec<(&'static str, ResolvedChart, IrError)> {
        let mut rows = full_rows();
        let mut deep = full_base();
        let mut action = Action::raise("deep");
        for _ in 0..=crate::MAX_ACTION_DEPTH {
            action = Action {
                kind: crate::model::ActionKind::Foreach {
                    array: "xs".into(),
                    item: "x".into(),
                    index: None,
                    actions: vec![action],
                },
            };
        }
        deep.actions.push(action);
        rows.push((
            "an action nested past the bound",
            deep,
            IrError::TablesNotCanonical,
        ));
        // An `<if>` whose condition is empty in the action and in the guard
        // table alike, which `resolve` never writes: it refuses a blank one.
        let mut chart = full_base_chart();
        chart.states[0].on_entry.push(Action {
            kind: crate::model::ActionKind::If {
                cond: "blank".into(),
                actions: vec![Action::raise("in")],
                else_ifs: Vec::new(),
                else_actions: None,
            },
        });
        let mut blank = resolve(&chart).expect("the chart with a condition resolves");
        for guard in &mut blank.guards {
            if guard.as_str() == "blank" {
                *guard = "".into();
            }
        }
        for action in &mut blank.actions {
            if let crate::model::ActionKind::If { cond, .. } = &mut action.kind
                && cond.as_str() == "blank"
            {
                *cond = "".into();
            }
        }
        rows.push(("an empty if condition", blank, IrError::TablesNotCanonical));
        let no_target = history_default_without_targets();
        let hp = sid(at(&no_target, "hp"));
        rows.push((
            "a history default that writes no target",
            no_target,
            derived_at(hp),
        ));
        rows.extend(substituted_rows());
        rows
    }

    /// [`full_base`] with the deep history state `hp` writing a
    /// default that names no target, which `resolve` refuses, and with every
    /// derived field built again from the edited chart by the derivation
    /// `resolve` uses, so that the chart breaks that rule alone.
    fn history_default_without_targets() -> ResolvedChart {
        let mut ir = full_base();
        if let Some(HistoryDefault {
            targets: HistoryDefaultTargets::Written { targets, .. },
            ..
        }) = state(&mut ir, "hp").history_default.as_mut()
        {
            targets.clear();
        }
        let initial = ir.initial.clone();
        ir.initial_entry =
            entry_exit::compute(&mut ir.states, &mut ir.transitions, &initial, usize::MAX)
                .expect("the derivation stays within the bound");
        ir
    }

    /// The compound state `w`, whose initial names its history child `hw`,
    /// which writes no transition, beside `w1`, a compound state of `w1a`
    /// and `w1b`: `hw`'s default enters `w1`, the first child of `w` that is
    /// not a history state, and `w1`'s default entry.
    fn substituted_base() -> ResolvedChart {
        let w1 = State::compound(
            "w1",
            "w1a",
            vec![State::atomic("w1a"), State::atomic("w1b")],
        );
        let w = State::compound(
            "w",
            "hw",
            vec![State::history("hw", HistoryKind::Shallow), w1],
        );
        resolve(&Statechart::new("w", vec![w])).expect("the substituted base resolves")
    }

    /// The rows of the full tier on [`substituted_base`].
    fn substituted_rows() -> Vec<(&'static str, ResolvedChart, IrError)> {
        let base = substituted_base();
        let hw = sid(at(&base, "hw"));
        let edit = |entry: HistoryDefaultEntry| {
            let mut chart = base.clone();
            if let Some(d) = state(&mut chart, "hw").history_default.as_mut() {
                d.entry = entry;
            }
            chart
        };
        let expanded = {
            let w1 = sid(at(&base, "w1"));
            let of_w1 = base.states[w1.index()]
                .default_entry
                .clone()
                .expect("w1 has a default entry");
            let mut entry = vec![w1];
            entry.extend(of_w1.entry);
            ExitEntry {
                domain: Domain::State(sid(at(&base, "w"))),
                entry,
                history: of_w1.history,
            }
        };
        let refused = derived_at(hw);
        vec![
            (
                "a substituted child stored as its set",
                edit(HistoryDefaultEntry::Stored(expanded)),
                refused.clone(),
            ),
            (
                "a substituted child read as its parent's default",
                edit(HistoryDefaultEntry::ParentsDefault),
                refused,
            ),
        ]
    }

    /// The refusal of the history default of the state at `h`.
    fn derived_at(h: StateId) -> IrError {
        IrError::DerivedMismatch {
            field: DerivedField::HistoryDefault,
            state: Some(h),
            transition: None,
        }
    }

    #[test]
    fn a_substituted_child_is_its_set_by_reference() {
        let base = substituted_base();
        assert_eq!(base.check(), Ok(()));
        let index = base.index();
        let hw = at(&base, "hw");
        let default = base.states[hw]
            .history_default
            .as_ref()
            .expect("hw has a default");
        assert_eq!(default.targets, HistoryDefaultTargets::ParentsDefault);
        assert_eq!(default.entry, HistoryDefaultEntry::SubstitutedChild);
        // The set the reference names, `w1` and its default entry, is the
        // one the targets give below `w`, which `resolve` would store.
        let w = at(&base, "w");
        let targets: BTreeSet<usize> = entry_exit::parents_default(&index, hw)
            .into_iter()
            .collect();
        let (built, _) =
            entry_exit::built_within(&index, &targets, Some(w), Domain::State(sid(w)), usize::MAX);
        let w1 = at(&base, "w1");
        let of_w1 = base.states[w1].default_entry.clone().expect("w1 has one");
        let mut entry = vec![sid(w1)];
        entry.extend(of_w1.entry);
        assert_eq!(
            built,
            Some(ExitEntry {
                domain: Domain::State(sid(w)),
                entry,
                history: of_w1.history,
            })
        );
    }

    /// `s`, which goes to `c` on `go`, and `c`, whose initial names `ph`, the
    /// history child of the parallel state `q` of the regions `r1` and `r2`.
    fn initial_history_base() -> ResolvedChart {
        let mut s = State::atomic("s");
        s.transitions.push(Transition::new("go", "c"));
        let q = State::parallel(
            "q",
            vec![
                State::history("ph", HistoryKind::Shallow),
                State::atomic("r1"),
                State::atomic("r2"),
            ],
        );
        let c = State::compound("c", "ph", vec![q]);
        resolve(&Statechart::new("s", vec![s, c])).expect("the initial history base resolves")
    }

    #[test]
    fn the_full_tier_refuses_the_set_completed_through_an_initial_history() {
        let base = initial_history_base();
        assert_eq!(base.check(), Ok(()));
        let go = row(&base, "go");
        // The entry of `go` with `q`'s regions completed before `ph` is
        // substituted, which would enter `r1` and `r2` by default whatever
        // `ph`'s record holds.
        let mut completed = base.clone();
        let mut entry = completed.transitions[go].exit_entry.entry.clone();
        entry.extend([sid(at(&base, "r1")), sid(at(&base, "r2"))]);
        entry.sort();
        entry.dedup();
        completed.transitions[go].exit_entry.entry = entry;
        assert_eq!(
            completed.check(),
            Err(IrError::DerivedMismatch {
                field: DerivedField::Entry,
                state: None,
                transition: Some(tid(go)),
            })
        );
        // The rule holds `q` back, as it does for `ph` as a target.
        let names: Vec<&str> = base.transitions[go]
            .exit_entry
            .entry
            .iter()
            .map(|s| base.states[s.index()].id.as_str())
            .collect();
        assert_eq!(names, ["c", "q", "ph"]);
    }

    #[test]
    fn the_structural_tier_names_each_rule() {
        assert_eq!(base().check(), Ok(()), "the base chart passes");
        assert_eq!(nested().check(), Ok(()), "the nested chart passes");
        let mut longest = (Duration::ZERO, "");
        for (what, chart, refusal) in hostile() {
            let (answer, took) = within_a_minute(what, move || chart.check());
            assert_eq!(answer, Err(refusal), "{what}");
            if took > longest.0 {
                longest = (took, what);
            }
        }
        eprintln!("the longest check: {:?} ({})", longest.0, longest.1);
    }

    #[test]
    fn the_full_tier_names_each_rule() {
        assert_eq!(full_base().check(), Ok(()), "the full base chart passes");
        let mut longest = (Duration::ZERO, "");
        for (what, chart, refusal) in full_tier() {
            let (answer, took) = within_a_minute(what, move || {
                let structure = chart.check_structure_with(&ResolveLimits::default());
                (structure, chart.check())
            });
            assert_eq!(answer.0, Ok(()), "{what}: the structural tier admits it");
            assert_eq!(answer.1, Err(refusal), "{what}");
            if took > longest.0 {
                longest = (took, what);
            }
        }
        eprintln!("the longest check: {:?} ({})", longest.0, longest.1);
    }

    /// Call every method of the index, the chart's lookups and the entry
    /// walk on `chart`. On the long chain a walk from every state would be
    /// quadratic, so there the walks up run to their end from the first
    /// state, the last two and the one past the table, and two steps from
    /// every other state.
    fn call_everything(chart: &ResolvedChart) -> usize {
        let index = chart.index();
        let n = chart.states.len();
        let rows = chart.transitions.len();
        let small = n <= 64;
        let mut answers = 0usize;
        for i in 0..=n {
            let s = sid(i);
            answers += usize::from(index.parent(s).is_some());
            answers += index.children(s).len();
            answers += usize::from(chart.state(s).is_some());
            if let Some(state) = chart.states.get(i) {
                answers += usize::from(index.state_id(&state.id).is_some());
            }
            let full = small || i == 0 || i + 2 >= n;
            if full {
                answers += index.ancestors(s).take(n + 1).count();
                answers += chart.effective_transitions(s).count();
            } else {
                answers += index.ancestors(s).take(2).count();
            }
            let others: Vec<usize> = if small {
                (0..=n).collect()
            } else {
                vec![0, i.saturating_sub(1), i, i + 1, n]
            };
            for j in others {
                answers += usize::from(index.is_descendant(s, sid(j)));
                answers += usize::from(index.is_descendant(sid(j), s));
            }
        }
        answers += usize::from(index.state_id("no such state").is_some());
        for t in 0..=rows {
            answers += usize::from(chart.transition(TransitionId::new(position(t))).is_some());
        }
        for t in &chart.transitions {
            let entry = entry_exit::exit_entry(&index, t.source, &t.targets, t.transition_type);
            answers += entry.entry.len();
        }
        for (i, s) in chart.states.iter().enumerate() {
            if let Some(default) = &s.history_default {
                let targets: Vec<StateId> =
                    entry_exit::default_targets_of(&index, &[], i, &default.targets)
                        .into_iter()
                        .map(sid)
                        .collect();
                let entry =
                    entry_exit::exit_entry(&index, sid(i), &targets, TransitionType::External);
                answers += entry.entry.len();
            }
        }
        answers
    }

    #[test]
    fn the_index_never_panics_on_a_refused_chart() {
        let mut longest = (Duration::ZERO, "");
        for (what, chart, _) in hostile().into_iter().chain(full_tier()) {
            let (_, took) = within_a_minute(what, move || call_everything(&chart));
            if took > longest.0 {
                longest = (took, what);
            }
        }
        eprintln!("the longest walk: {:?} ({})", longest.0, longest.1);
    }

    /// The steps of the structural tier under `limits` on `chart`.
    fn steps(chart: &ResolvedChart, limits: &ResolveLimits) -> u64 {
        CHECK_STEPS.with(|v| v.set(0));
        assert_eq!(chart.check_structure_with(limits), Ok(()));
        CHECK_STEPS.with(std::cell::Cell::get)
    }

    /// The steps of the whole check under `limits` on `chart`: those of
    /// its rules and those of the entry sets it builds.
    fn all_steps(chart: &ResolvedChart, limits: &ResolveLimits) -> u64 {
        CHECK_STEPS.with(|v| v.set(0));
        ENTER_STEPS.with(|v| v.set(0));
        assert_eq!(chart.check_with(limits), Ok(()));
        CHECK_STEPS.with(std::cell::Cell::get) + ENTER_STEPS.with(std::cell::Cell::get)
    }

    /// A compound holding `n` atomic states, each with a transition to the
    /// next.
    fn wide(n: usize) -> Statechart {
        let children = (0..n)
            .map(|i| {
                let mut s = State::atomic(format!("c{i}"));
                s.transitions
                    .push(Transition::new("next", format!("c{}", (i + 1) % n)));
                s
            })
            .collect();
        Statechart::new("r", vec![State::compound("r", "c0", children)])
    }

    /// A chain of `n` states, each but the last a compound holding the next.
    fn deep(n: usize) -> Statechart {
        let mut state = State::atomic(format!("d{}", n - 1));
        for i in (0..n - 1).rev() {
            state = State::compound(format!("d{i}"), format!("d{}", i + 1), vec![state]);
        }
        Statechart::new("d0", vec![state])
    }

    #[test]
    fn the_structural_tier_is_linear() {
        let defaults = ResolveLimits::default();
        let narrow = steps(&resolve(&wide(1_000)).unwrap(), &defaults);
        let broad = steps(&resolve(&wide(8_000)).unwrap(), &defaults);
        // A chain of `Depth::CEILING` states, within the greatest limit the
        // depth type holds, and a chain of an eighth of that.
        let limits = ResolveLimits::default().with_max_depth(Depth::new(Depth::CEILING).unwrap());
        let shallow_ir = resolve_with(&deep(Depth::CEILING / 8), &limits).unwrap();
        let deeper_ir = resolve_with(&deep(Depth::CEILING), &limits).unwrap();
        let shallow = steps(&shallow_ir, &limits);
        let deeper = steps(&deeper_ir, &limits);
        let (small, large) = (size(&shallow_ir), size(&deeper_ir));
        eprintln!(
            "wide: {narrow} steps for 1,001 states, {broad} for 8,001; \
             deep: {shallow} steps for {} states and {small} ids, {deeper} for {} and {large}",
            Depth::CEILING / 8,
            Depth::CEILING
        );
        assert!(broad <= 8 * narrow + 64, "wide: {narrow} then {broad}");
        // Each compound state of a chain enters by default every state below
        // it, so the chain's IR grows with the square of its depth, and the
        // tier visits each id it holds: the steps per id do not grow.
        assert!(
            deeper * small <= 2 * shallow * large,
            "deep: {shallow} steps for {small} ids, {deeper} for {large}"
        );
    }

    /// The states, the rows and the ids of the entry sets of `chart`: what
    /// the structural tier visits.
    fn size(chart: &ResolvedChart) -> u64 {
        let sets = chart
            .transitions
            .iter()
            .map(|t| &t.exit_entry)
            .chain(chart.states.iter().filter_map(|s| s.default_entry.as_ref()))
            .chain(
                chart
                    .states
                    .iter()
                    .filter_map(|s| match s.history_default.as_ref() {
                        Some(HistoryDefault {
                            entry: HistoryDefaultEntry::Stored(stored),
                            ..
                        }) => Some(stored),
                        _ => None,
                    }),
            )
            .chain(std::iter::once(&chart.initial_entry));
        let ids: usize = sets.map(|set| set.entry.len()).sum();
        (chart.states.len() + chart.transitions.len() + ids) as u64
    }

    /// The steps of rules 10 and 11 on `s` with one transition whose
    /// targets name the state of each of the `n` regions of the parallel
    /// state `q`, each region a compound state of one atomic state. The
    /// chart is resolved with the row into `q` and its targets then set, as
    /// the rules read the targets alone.
    fn legal_set_steps(n: usize) -> u64 {
        let regions: Vec<State> = (0..n)
            .map(|i| {
                State::compound(
                    format!("r{i}"),
                    format!("l{i}"),
                    vec![State::atomic(format!("l{i}"))],
                )
            })
            .collect();
        let mut s = State::atomic("s");
        s.transitions.push(Transition::new("go", "q"));
        let chart = Statechart::new("s", vec![s, State::parallel("q", regions)]);
        let mut ir = resolve(&chart).unwrap();
        ir.transitions[0].targets = (0..n).map(|i| sid(3 + 2 * i)).collect();
        rules_ten_and_eleven_steps(&ir)
    }

    /// The steps of rules 10 and 11 on `ir`, which they admit.
    fn rules_ten_and_eleven_steps(ir: &ResolvedChart) -> u64 {
        let index = ir.index();
        let lists = super::ListIndex::new(&index, usize::MAX);
        CHECK_STEPS.with(|v| v.set(0));
        assert_eq!(super::initials_canonical(ir, &index, &lists), Ok(()));
        assert_eq!(super::targets_canonical(ir, &lists), Ok(()));
        CHECK_STEPS.with(std::cell::Cell::get)
    }

    #[test]
    fn the_legal_set_test_is_linear() {
        let (short, long) = (legal_set_steps(1_000), legal_set_steps(8_000));
        eprintln!("legal sets: {short} steps for 1,000 targets, {long} for 8,000");
        assert!(long <= 8 * short + 64, "legal sets: {short} then {long}");
    }

    /// `s`, with `2 n` transitions into the parallel state `q` of `n` atomic
    /// regions, which holds a shallow history `hs` and a deep history `hd`,
    /// neither writing a default: the first `n` each name `hs` beside one
    /// region, the others `hd` beside one region. Each list is a legal state
    /// specification in every run: a shallow record of `q` is every region,
    /// a deep one holds every region, and so does the default, `q`'s default
    /// entry.
    fn histories_beside_each_region(n: usize) -> Statechart {
        let mut children = vec![
            State::history("hs", HistoryKind::Shallow),
            State::history("hd", HistoryKind::Deep),
        ];
        children.extend((0..n).map(|i| State::atomic(format!("r{i}"))));
        let mut s = State::atomic("s");
        for history in ["hs", "hd"] {
            for i in 0..n {
                let mut t = Transition::new("go", history);
                t.targets.push(format!("r{i}").into());
                s.transitions.push(t);
            }
        }
        Statechart::new("s", vec![s, State::parallel("q", children)])
    }

    #[test]
    fn the_legal_set_test_with_history_states_is_linear() {
        let steps = |n: usize| {
            let ir = resolve(&histories_beside_each_region(n)).expect("each list is legal");
            rules_ten_and_eleven_steps(&ir)
        };
        let (short, long) = (steps(1_000), steps(8_000));
        eprintln!(
            "legal sets with history states: {short} steps for 2,000 lists, {long} for 16,000"
        );
        assert!(long <= 8 * short + 64, "legal sets: {short} then {long}");
    }

    #[test]
    fn the_full_tier_admits_a_history_state_beside_a_state_it_restores_in_every_run() {
        // A shallow history of a parallel state records every region, and
        // its default, written or the parallel state's default entry, names
        // regions: beside a region the list is legal in every run.
        let shallow = State::history("hs", HistoryKind::Shallow);
        let mut written = State::history("hw", HistoryKind::Shallow);
        written.transitions.push(Transition::eventless("r1"));
        let region = |id: &str, leaf: &str| {
            let mut leaf_state = State::atomic(leaf);
            leaf_state.transitions.push(Transition::new("out", "s"));
            State::compound(id, leaf, vec![leaf_state])
        };
        let mut s = State::atomic("s");
        for (history, other) in [("hs", "r2"), ("hw", "r2"), ("hs", "r1")] {
            let mut t = Transition::new("go", history);
            t.targets.push(other.into());
            s.transitions.push(t);
        }
        let chart = Statechart::new(
            "s",
            vec![
                s,
                State::parallel(
                    "q",
                    vec![shallow, written, region("r1", "a"), region("r2", "b")],
                ),
            ],
        );
        let ir = resolve(&chart).expect("each list is legal in every run");
        assert_eq!(ir.check(), Ok(()));
    }

    /// `s`, with one transition into the parallel state `p` of `n` atomic
    /// regions.
    fn into_regions(n: usize) -> Statechart {
        let regions = (0..n).map(|i| State::atomic(format!("r{i}"))).collect();
        let mut s = State::atomic("s");
        s.transitions.push(Transition::new("go", "p"));
        Statechart::new("s", vec![s, State::parallel("p", regions)])
    }

    /// `s`, with one transition whose targets name the second state of
    /// each of the `n` regions of the parallel state `p`, each region a
    /// compound of two atomic states.
    fn into_a_state_of_each_region(n: usize) -> Statechart {
        let regions = (0..n)
            .map(|i| {
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![
                        State::atomic(format!("r{i}a")),
                        State::atomic(format!("r{i}b")),
                    ],
                )
            })
            .collect();
        let mut go = Transition::new("go", "r0b");
        go.targets = (0..n).map(|i| format!("r{i}b").into()).collect();
        let mut s = State::atomic("s");
        s.transitions.push(go);
        Statechart::new("s", vec![s, State::parallel("p", regions)])
    }

    #[test]
    fn the_full_tier_is_linear_for_a_row_naming_a_state_in_each_region() {
        // The check builds the row's entry set again, completing the
        // regions of `p` once, at the first target below it, where testing
        // every region again at each target would take the square of the
        // regions.
        let defaults = ResolveLimits::default();
        let few = all_steps(
            &resolve(&into_a_state_of_each_region(1_000)).unwrap(),
            &defaults,
        );
        let many = all_steps(
            &resolve(&into_a_state_of_each_region(8_000)).unwrap(),
            &defaults,
        );
        eprintln!("spread: {few} steps for 1,000 regions, {many} for 8,000");
        assert!(many <= 8 * few + 64, "spread: {few} then {many}");
    }

    /// The parallel state `p` of `n` atomic regions and `n` history
    /// children that write no transition, each of which takes `p`'s default
    /// entry as its default.
    fn histories_beside_regions(n: usize) -> Statechart {
        let regions = (0..n).map(|i| State::atomic(format!("r{i}")));
        let histories = (0..n).map(|i| State::history(format!("h{i}"), HistoryKind::Shallow));
        Statechart::new(
            "p",
            vec![State::parallel("p", histories.chain(regions).collect())],
        )
    }

    /// The compound state `p`, whose initial names the first of its `n`
    /// history children, none of which writes a transition, and the
    /// parallel state `a` of `n` atomic regions: each history default
    /// enters `a`, the first child of `p` that is not a history state.
    fn histories_beside_a_substituted_child(n: usize) -> Statechart {
        let regions = (0..n).map(|i| State::atomic(format!("r{i}"))).collect();
        let histories = (0..n).map(|i| State::history(format!("h{i}"), HistoryKind::Shallow));
        let children = histories
            .chain(std::iter::once(State::parallel("a", regions)))
            .collect();
        Statechart::new("p", vec![State::compound("p", "h0", children)])
    }

    #[test]
    fn the_full_tier_is_linear() {
        let defaults = ResolveLimits::default();
        let narrow = all_steps(&resolve(&wide(1_000)).unwrap(), &defaults);
        let broad = all_steps(&resolve(&wide(8_000)).unwrap(), &defaults);
        assert!(broad <= 8 * narrow + 64, "wide: {narrow} then {broad}");
        let few = all_steps(&resolve(&into_regions(1_000)).unwrap(), &defaults);
        let many = all_steps(&resolve(&into_regions(8_000)).unwrap(), &defaults);
        assert!(many <= 8 * few + 64, "regions: {few} then {many}");
        // Each history default is checked against its parent's default
        // entry, which it shares, in steps that do not grow with the regions.
        let sparse = all_steps(&resolve(&histories_beside_regions(500)).unwrap(), &defaults);
        let dense = all_steps(
            &resolve(&histories_beside_regions(4_000)).unwrap(),
            &defaults,
        );
        assert!(dense <= 8 * sparse + 64, "histories: {sparse} then {dense}");
        // Each history default of a compound parent whose initial names a
        // history state is checked against the substituted child, in steps
        // that do not grow with that child's regions.
        let narrow_child = all_steps(
            &resolve(&histories_beside_a_substituted_child(500)).unwrap(),
            &defaults,
        );
        let broad_child = all_steps(
            &resolve(&histories_beside_a_substituted_child(4_000)).unwrap(),
            &defaults,
        );
        assert!(
            broad_child <= 8 * narrow_child + 64,
            "substituted: {narrow_child} then {broad_child}"
        );
        // The chain stores the square of its depth in default entries, so
        // the steps are measured per id stored: they do not grow.
        let limits = ResolveLimits::default().with_max_depth(Depth::new(Depth::CEILING).unwrap());
        let shallow_ir = resolve_with(&deep(Depth::CEILING / 8), &limits).unwrap();
        let deeper_ir = resolve_with(&deep(Depth::CEILING), &limits).unwrap();
        let shallow = all_steps(&shallow_ir, &limits);
        let deeper = all_steps(&deeper_ir, &limits);
        let (small, large) = (size(&shallow_ir), size(&deeper_ir));
        eprintln!(
            "wide: {narrow} steps for 1,001 states, {broad} for 8,001; \
             regions: {few} for 1,000, {many} for 8,000; \
             histories: {sparse} for 500 beside 500 regions, {dense} for 4,000 beside 4,000; \
             substituted: {narrow_child} for 500 beside 500 regions, {broad_child} for 4,000 beside 4,000; \
             deep: {shallow} steps for {small} ids, {deeper} for {large}"
        );
        assert!(
            deeper * small <= 2 * shallow * large,
            "deep: {shallow} steps for {small} ids, {deeper} for {large}"
        );
    }

    /// `s`, with one transition into the parallel state `p` of `n` regions
    /// of two states each.
    fn into_wide_regions(n: usize) -> Statechart {
        let regions = (0..n)
            .map(|i| {
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![
                        State::atomic(format!("r{i}a")),
                        State::atomic(format!("r{i}b")),
                    ],
                )
            })
            .collect();
        let mut s = State::atomic("s");
        s.transitions.push(Transition::new("go", "p"));
        Statechart::new("s", vec![s, State::parallel("p", regions)])
    }

    #[test]
    fn a_short_stored_entry_set_stops_the_derivation() {
        let mut ir = resolve(&into_wide_regions(5_000)).unwrap();
        assert_eq!(ir.transitions[0].exit_entry.entry.len(), 10_001);
        let p = ir.transitions[0].exit_entry.entry[0];
        ir.transitions[0].exit_entry.entry = vec![p];
        let (answer, took) = within_a_minute("a cut entry set", move || {
            let answer = ir.check();
            (answer, FRESH_IDS.with(std::cell::Cell::get))
        });
        eprintln!("the check of a cut entry set: {took:?}");
        assert_eq!(
            answer.0,
            Err(IrError::DerivedMismatch {
                field: DerivedField::Entry,
                state: None,
                transition: Some(tid(0)),
            })
        );
        assert!(answer.1 <= 2, "{} ids added before the mismatch", answer.1);
    }

    /// `o`, whose row on `go` targets `targets`, beside the compound state
    /// `P` of the shallow history states `h1` and `h2`, which default to
    /// `to1` and `to2`, and the atomic states `a` and `b`, each with a row
    /// back to `o`.
    fn two_histories(targets: &[&str], to1: &str, to2: &str) -> Statechart {
        let mut o = State::atomic("o");
        let mut go = Transition::new("go", "a");
        go.targets = targets.iter().map(|&t| t.into()).collect();
        o.transitions.push(go);
        let mut h1 = State::history("h1", HistoryKind::Shallow);
        h1.transitions.push(Transition::eventless(to1));
        let mut h2 = State::history("h2", HistoryKind::Shallow);
        h2.transitions.push(Transition::eventless(to2));
        let mut a = State::atomic("a");
        a.transitions.push(Transition::new("back", "o"));
        let mut b = State::atomic("b");
        b.transitions.push(Transition::new("back", "o"));
        Statechart::new("o", vec![o, State::compound("P", "a", vec![h1, h2, a, b])])
    }

    /// `ir` with the written default of the history state `history` set to
    /// `targets`, and every derived field built again by the derivation
    /// `resolve` uses, so that the chart breaks no rule of the stored
    /// fields.
    fn with_default(mut ir: ResolvedChart, history: &str, targets: &[&str]) -> ResolvedChart {
        let list: Vec<StateId> = targets.iter().map(|&t| sid(at(&ir, t))).collect();
        if let Some(HistoryDefault {
            targets: HistoryDefaultTargets::Written { targets, .. },
            ..
        }) = state(&mut ir, history).history_default.as_mut()
        {
            *targets = list;
        }
        let initial = ir.initial.clone();
        ir.initial_entry =
            entry_exit::compute(&mut ir.states, &mut ir.transitions, &initial, usize::MAX)
                .expect("the derivation stays within the bound");
        ir
    }

    #[test]
    fn the_full_tier_refuses_history_defaults_that_disagree() {
        // Two history states of `P` whose defaults both enter `a`.
        let agree = resolve(&two_histories(&["h1", "h2"], "a", "a")).expect("it resolves");
        assert_eq!(agree.check(), Ok(()));
        // `h2` defaulting to `b`: with nothing recorded, the row enters `a`
        // and `b`, two children of the compound state `P`.
        let disagree = with_default(agree, "h2", &["b"]);
        let (go, h1, h2) = (
            row(&disagree, "go"),
            sid(at(&disagree, "h1")),
            sid(at(&disagree, "h2")),
        );
        let refusal = IrError::IllegalSet {
            state: None,
            transition: Some(tid(go)),
            first: h1,
            second: h2,
        };
        assert_eq!(disagree.check(), Err(refusal.clone()));
        #[cfg(feature = "json")]
        {
            let text = disagree.to_json_string().expect("it is written");
            assert_eq!(
                ResolvedChart::from_json(&text),
                Err(crate::ScxmlError::Ir(refusal))
            );
        }
    }

    #[test]
    fn the_full_tier_refuses_history_defaults_that_name_each_other_in_a_cycle() {
        // `h1` defaulting to `h2`, which defaults to `a`.
        let named = resolve(&two_histories(&["h1"], "h2", "a")).expect("it resolves");
        assert_eq!(named.check(), Ok(()));
        // `h2` defaulting to `h1` in turn: neither default enters a state.
        let cycle = with_default(named, "h2", &["h1"]);
        let refusal = IrError::HistoryDefaultCycle {
            state: sid(at(&cycle, "h1")),
        };
        assert_eq!(cycle.check(), Err(refusal.clone()));
        #[cfg(feature = "json")]
        {
            let text = cycle.to_json_string().expect("it is written");
            assert_eq!(
                ResolvedChart::from_json(&text),
                Err(crate::ScxmlError::Ir(refusal))
            );
        }
    }
}
