//! One state of a chart, with everything below it, as a chart of its own.
//!
//! [`cut`] is the reverse of [`compose`](crate::compose::compose): it takes
//! a chart and the id of a state and gives a [`Part`], the chart of that
//! state alone with a record of everything that crossed the cut. A large
//! chart can thus be read, checked and run a part at a time. With `validate`,
//! `narrow` finds the smallest part that shows a finding of the whole chart.
//!
//! ```rust
//! use scxml::cut::cut;
//! use scxml::{State, Statechart, Transition};
//!
//! let mut asking = State::atomic("asking");
//! asking.transitions.push(Transition::new("answer", "paying"));
//! let mut paying = State::atomic("paying");
//! paying.transitions.push(Transition::new("paid", "over"));
//! let order = State::compound("order", "asking", vec![asking, paying]);
//! let chart = Statechart::new("order", vec![order, State::final_state("over")]);
//!
//! let part = cut(&chart, "order").unwrap();
//! assert_eq!(part.chart.initial, ["order"]);
//! // `paid` leaves the part, so it ends it.
//! assert_eq!(part.outside.as_deref(), Some("outside"));
//! assert_eq!(part.leaving[0].targets, ["over"]);
//! # #[cfg(feature = "validate")]
//! scxml::validate(&part.chart).unwrap();
//! ```
//!
//! # What crosses the cut
//!
//! | In the whole chart | In the part |
//! |---|---|
//! | A transition of the part with a target outside it | Goes to a new top-level final state, [`Part::outside`], which ends the part. Dropping it would let a later transition be taken that the whole chart does not take. When its list names states inside the part as well, they are left out of it and listed in [`Part::entering`]. Recorded in [`Part::leaving`]. |
//! | A transition or an `initial` outside that names a state below the cut state | Not there: the part is entered at the cut state, by its default. Recorded in [`Part::entering`]. |
//! | A transition of an ancestor, or of a state in another region of a parallel ancestor | Not there: the part never sees itself left from outside. Recorded in [`Part::surrounding`]. |
//! | A history state inside | Stays, with its default. The part starts with nothing recorded, so it says nothing of a visit after the first. |
//! | A history state as the state to cut | Refused: it stands for states of its parent. Cut the parent. |
//! | An `initial`, or a history state's default, that names a state outside the part | Names the new final state, and is in [`Part::leaving`]. Only a chart that validation refuses has one, and the part has the same error. |
//! | A final state as the state to cut | Becomes a top-level final state, so the part halts as soon as it starts and runs the state's `onexit`. |
//! | An event a transition of the part takes and content outside raises | Comes from the caller, as any external event. Recorded in [`Part::raised`]. |
//! | Data declared outside, and the chart's script | Not there. The data ids are in [`Part::data`]; the crate does not read expressions, so it does not know which of them the part uses. |
//! | A guard or an expression that names a state outside | Kept as written: `In('x')` of a state outside is the evaluator's to answer. |
//!
//! # What a run of the part says of the whole chart
//!
//! Enter the whole chart so that the cut state is entered by its default,
//! and give both charts the same events and the same answers to guards. As
//! long as every transition the whole chart takes is one of the part that
//! does not leave it, and nothing outside raises an event the part takes,
//! both take the same transitions, run the same actions of the part's states
//! and stand in the same states of the part. The first transition from
//! outside, or that leaves, ends what the part says. The part of a final
//! state halts at once and says nothing.
//!
//! # What a finding in the part says of the whole chart
//!
//! Most findings are about what one state writes, and hold in the whole
//! chart. Five kinds need the surroundings, and `Part::carries_over`
//! decides them from the record above:
//!
//! - *Unreachable*: the state may be entered from outside. The finding holds
//!   in the whole chart when the state stays unreachable with every state
//!   of [`Part::entering`] entered, those the cut took out of a list of the
//!   part put back into it and the new state a history state, as a state
//!   outside may be, and no id is in [`Part::repeated`].
//! - *Deadlock*: a transition of an ancestor or of another region may leave
//!   the state. The finding holds when [`Part::surrounding`] is empty.
//! - An *illegal list* of targets or of an `initial`: a history state in it
//!   stands for its default. When a default or an `initial` of the part
//!   leads outside, an error in itself, the finding may be of the new state.
//! - A finding about [`Part::outside`] is one of the cut.
//! - A finding about the *depth* or the *make-up* of a state (its children,
//!   its `initial`, a history state's default): validation reads these down
//!   to its depth limit, which the state may pass in the whole chart. The
//!   finding holds when [`Part::depth`] keeps the state within the limit.
//!
//! The other way, a clean part does not prove a clean whole. A part starts
//! at its state, so that state is reachable there, and so is all that it
//! alone kept unreachable; an id declared twice is declared once in a part
//! with one of the two, and a list of targets that is illegal because of a
//! state outside is no list of the part. When no part shows a finding by
//! itself, it is in the whole chart's context, and `narrow` says so in place
//! of naming a part.

use std::collections::HashSet;

use compact_str::{CompactString, format_compact};

use crate::model::action::{nested_lists, state_action_lists};
use crate::model::{Action, ActionKind, SendMessage, State, StateKind, Statechart, ValueOrExpr};
use crate::resolve::structure::PreOrder;
use crate::resolve::{EventDescriptor, StateId};

/// Why [`cut`] refused a state.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CutError {
    /// No state of the chart has the id.
    #[error("no state has the id {id:?}")]
    UnknownState {
        /// The id asked for.
        id: CompactString,
    },
    /// The state is a history state, which stands for states of its parent
    /// and is never active itself.
    #[error("{id:?} is a history state, which is no chart without its parent")]
    History {
        /// The id asked for.
        id: CompactString,
    },
}

/// A list of ids that crosses the cut.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Crossing {
    /// The state that writes the list, `None` for the chart's `initial`.
    pub state: Option<CompactString>,
    /// The index of the transition among the state's, `None` for an
    /// `initial`.
    pub transition: Option<usize>,
    /// The ids of the list on the other side of the cut, as written.
    pub targets: Vec<CompactString>,
}

/// A state cut out of a chart by [`cut`], and what crossed the cut. The
/// [module](self) says what each means.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Part {
    /// The cut state with everything below it, as the one top-level state
    /// beside [`outside`](Self::outside), and entered first.
    pub chart: Statechart,
    /// The pre-order position of the cut state in the whole chart. The state
    /// at position `i` of the part is at `state + i` in the whole chart.
    pub state: StateId,
    /// How many states hold the cut state in the whole chart: 0 for a
    /// top-level state.
    pub depth: usize,
    /// The id of the new final state that stands for everything outside,
    /// `None` when nothing leaves the part. No state of the whole chart has
    /// it and nothing there names it.
    pub outside: Option<CompactString>,
    /// The lists of the part that name states outside, with those states.
    pub leaving: Vec<Crossing>,
    /// The lists that enter the part below the cut state, with the states
    /// they name there: lists outside it, and lists of
    /// [`leaving`](Self::leaving) that name states inside as well.
    pub entering: Vec<Crossing>,
    /// The transitions of the cut state's ancestors and of the other regions
    /// of its parallel ancestors, which can be taken while the part is
    /// active, with their targets as written.
    pub surrounding: Vec<Crossing>,
    /// The events, by name, that content outside raises (`<raise>`, a
    /// `<send>` to `#_internal`, the `done.state.<id>` of a compound or
    /// parallel state) and a transition of the part takes.
    pub raised: Vec<CompactString>,
    /// The ids of the data declared outside.
    pub data: Vec<CompactString>,
    /// The ids of states of the part that a state outside has too, an error
    /// of the chart. An id means the first state that has it, so a list of
    /// the part that names one may lead outside.
    pub repeated: Vec<CompactString>,
}

/// Cuts the state `id` out of `chart`: the [`Part`] with the state and
/// everything below it. When several states have the id, the first one in
/// document order.
///
/// The part takes the chart's binding and data model language, and has no
/// name, script or data model of its own. `cut` does not validate the chart
/// or the part. Its work is linear in the size of the chart.
///
/// # Errors
///
/// [`CutError`] when no state has the id, or a history state does.
pub fn cut(chart: &Statechart, id: &str) -> Result<Part, CutError> {
    let order = PreOrder::new(chart);
    let at = order
        .first_index(id)
        .ok_or_else(|| CutError::UnknownState { id: id.into() })?;
    cut_at(chart, &order, at).ok_or_else(|| CutError::History { id: id.into() })
}

/// The part of the state at position `at`, `None` for a history state.
fn cut_at(chart: &Statechart, order: &PreOrder<'_>, at: usize) -> Option<Part> {
    let node = order.nodes.get(at)?;
    if matches!(node.state.kind, StateKind::History(_)) {
        return None;
    }
    let inside = at..node.end;
    // Where an id leads: `None` when no state has it.
    let side = |id: &CompactString| order.first_index(id).map(|i| inside.contains(&i));
    let below = |id: &CompactString| {
        order
            .first_index(id)
            .is_some_and(|i| i > at && inside.contains(&i))
    };

    let mut leaving = Vec::new();
    let mut entering = Vec::new();
    let mut data = Vec::new();
    if let Some(entry) = crossing(None, None, &chart.initial, below) {
        entering.push(entry);
    }
    data.extend(chart.datamodel.items.iter().map(|item| item.id.clone()));
    for (i, node) in order.nodes.iter().enumerate() {
        let state = node.state;
        let of_part = inside.contains(&i);
        if !of_part {
            data.extend(state.datamodel.items.iter().map(|item| item.id.clone()));
        }
        let rows = state.transitions.iter().enumerate();
        let lists = std::iter::once((None, &state.initial))
            .chain(rows.map(|(row, t)| (Some(row), &t.targets)));
        for (row, list) in lists {
            let out = if of_part {
                crossing(Some(state), row, list, |id| side(id) == Some(false))
            } else {
                None
            };
            if !of_part || out.is_some() {
                entering.extend(crossing(Some(state), row, list, below));
            }
            leaving.extend(out);
        }
    }

    let outside = (!leaving.is_empty()).then(|| {
        let named = order.nodes.iter().flat_map(|node| {
            let targets = node.state.transitions.iter().flat_map(|t| &t.targets);
            std::iter::once(&node.state.id)
                .chain(&node.state.initial)
                .chain(targets)
        });
        fresh(named.chain(&chart.initial))
    });
    let mut state = node.state.clone();
    if let Some(outside) = &outside {
        let mut open = vec![&mut state];
        while let Some(state) = open.pop() {
            redirect(&mut state.initial, side, outside);
            for transition in &mut state.transitions {
                redirect(&mut transition.targets, side, outside);
            }
            open.extend(&mut state.children);
        }
    }
    let mut part = Statechart::new(state.id.clone(), vec![state]);
    part.states.extend(outside.clone().map(State::final_state));
    part.binding = chart.binding;
    part.datamodel_language
        .clone_from(&chart.datamodel_language);
    Some(Part {
        chart: part,
        state: StateId::new(u32::try_from(at).ok()?),
        depth: node.depth,
        outside,
        leaving,
        entering,
        surrounding: surrounding(order, at),
        raised: raised(order, inside.clone()),
        data,
        repeated: repeated(order, inside),
    })
}

/// The ids of `list` that `crosses` takes, as a crossing, when there are any.
fn crossing(
    state: Option<&State>,
    transition: Option<usize>,
    list: &[CompactString],
    crosses: impl Fn(&CompactString) -> bool,
) -> Option<Crossing> {
    let targets: Vec<_> = list.iter().filter(|id| crosses(id)).cloned().collect();
    (!targets.is_empty()).then(|| Crossing {
        state: state.map(|state| state.id.clone()),
        transition,
        targets,
    })
}

/// Puts `outside` in place of the ids of `list` that lead out of the part,
/// when there are any, and drops those that lead into it. An id no state has
/// stays, since it is an error of its own.
fn redirect(
    list: &mut Vec<CompactString>,
    side: impl Fn(&CompactString) -> Option<bool>,
    outside: &CompactString,
) {
    if list.iter().all(|id| side(id) != Some(false)) {
        return;
    }
    list.retain(|id| side(id).is_none());
    list.insert(0, outside.clone());
}

/// An id that none of `taken` is.
fn fresh<'a>(taken: impl Iterator<Item = &'a CompactString>) -> CompactString {
    let taken: HashSet<&str> = taken.map(CompactString::as_str).collect();
    let mut id = CompactString::const_new("outside");
    let mut count = 1usize;
    while taken.contains(id.as_str()) {
        count += 1;
        id = format_compact!("outside{count}");
    }
    id
}

/// The transitions that can be taken while the state at `at` is active and
/// that are not below it: its ancestors' and those of the other regions of
/// its parallel ancestors, a history state's default aside, in document
/// order.
fn surrounding(order: &PreOrder<'_>, at: usize) -> Vec<Crossing> {
    let mut holders = Vec::new();
    let mut child = at;
    while let Some((parent, node, below)) = order.nodes.get(child).and_then(|below| {
        let parent = below.parent?;
        Some((parent, order.nodes.get(parent)?, below))
    }) {
        holders.push(parent);
        if node.state.kind == StateKind::Parallel {
            let regions = (parent + 1..child).chain(below.end..node.end);
            holders.extend(regions.filter(|&i| {
                order
                    .nodes
                    .get(i)
                    .is_some_and(|node| !matches!(node.state.kind, StateKind::History(_)))
            }));
        }
        child = parent;
    }
    holders.sort_unstable();
    let holders = holders.into_iter().filter_map(|i| order.nodes.get(i));
    holders
        .flat_map(|node| {
            let rows = node.state.transitions.iter().enumerate();
            rows.map(|(row, transition)| Crossing {
                state: Some(node.state.id.clone()),
                transition: Some(row),
                targets: transition.targets.clone(),
            })
        })
        .collect()
}

/// The ids that a state in `inside` and one outside both have, in document
/// order.
fn repeated(order: &PreOrder<'_>, inside: std::ops::Range<usize>) -> Vec<CompactString> {
    let nodes = order.nodes.iter().enumerate();
    let mut outside: HashSet<&str> = nodes
        .filter(|(i, _)| !inside.contains(i))
        .map(|(_, node)| node.state.id.as_str())
        .collect();
    let own = order.nodes.get(inside).unwrap_or_default().iter();
    own.filter(|node| outside.remove(node.state.id.as_str()))
        .map(|node| node.state.id.clone())
        .collect()
}

/// The events that content outside `inside` raises and a transition inside
/// takes, by name.
fn raised(order: &PreOrder<'_>, inside: std::ops::Range<usize>) -> Vec<CompactString> {
    let taken: HashSet<EventDescriptor> = order
        .nodes
        .get(inside.clone())
        .unwrap_or_default()
        .iter()
        .flat_map(|node| &node.state.transitions)
        .filter_map(|transition| EventDescriptor::parse_list(transition.event.as_deref()?))
        .flatten()
        .collect();
    if taken.is_empty() {
        return Vec::new();
    }
    let any = taken.contains(&EventDescriptor::Any);
    // A descriptor matches the name it is and every name that goes on after
    // a dot.
    let takes = |name: &CompactString| {
        let ends = name.match_indices('.').map(|(dot, _)| dot);
        any || ends.chain([name.len()]).any(|end| {
            name.get(..end)
                .is_some_and(|start| taken.contains(&EventDescriptor::Prefix(start.into())))
        })
    };
    let mut names: Vec<CompactString> = Vec::new();
    for (i, node) in order.nodes.iter().enumerate() {
        if inside.contains(&i) {
            continue;
        }
        let state = node.state;
        let mut open: Vec<&[Action]> = state_action_lists(state).collect();
        while let Some(list) = open.pop() {
            names.extend(list.iter().filter_map(raises).cloned());
            open.extend(list.iter().flat_map(nested_lists));
        }
        if matches!(state.kind, StateKind::Compound | StateKind::Parallel) {
            names.push(format_compact!("done.state.{}", state.id));
        }
    }
    names.retain(takes);
    names.sort_unstable();
    names.dedup();
    names
}

/// The event `action` puts on the internal queue, when it writes its name.
fn raises(action: &Action) -> Option<&CompactString> {
    match &action.kind {
        ActionKind::Raise { event } => Some(event),
        ActionKind::Send {
            message:
                SendMessage::Event {
                    event: ValueOrExpr::Value(event),
                    ..
                },
            target: Some(ValueOrExpr::Value(target)),
            ..
        } if target == "#_internal" => Some(event),
        _ => None,
    }
}

#[cfg(feature = "validate")]
pub use narrowing::{Narrowed, narrow};

#[cfg(feature = "validate")]
mod narrowing {
    use std::collections::HashMap;

    use super::*;
    use crate::error::ScxmlError;
    use crate::model::{HistoryKind, Transition};
    use crate::validate::liveness::unreachable_states;
    use crate::validate::validate_all;

    impl Part {
        /// Whether validation of the part reports `finding`, an error that
        /// [`validate_all`] reports for the whole chart.
        ///
        /// The two are the same error when they differ only in what the cut
        /// changed: the position of a state, and the id of a state outside,
        /// which is [`outside`](Self::outside) in the part.
        pub fn shows(&self, finding: &ScxmlError) -> bool {
            self.as_seen_here(finding)
                .is_some_and(|seen| validate_all(&self.chart).contains(&seen))
        }

        /// Whether `finding`, an error that [`validate_all`] reports for the
        /// part, is one of the whole chart too, whatever else the whole
        /// chart holds beside what this part records. `false` says that
        /// the cut may have made it, or that validation does not read the
        /// state as closely where it stands in the whole chart.
        pub fn carries_over(&self, finding: &ScxmlError) -> bool {
            if holder(finding).is_some_and(|state| self.outside.as_deref() == Some(state)) {
                return false;
            }
            if read_to_the_limit(finding) && !self.is_within_the_limit(finding) {
                return false;
            }
            match finding {
                ScxmlError::Deadlock(_) => self.surrounding.is_empty(),
                ScxmlError::Unreachable(_) => {
                    self.repeated.is_empty()
                        && (self.entering.is_empty() && self.leaving.is_empty()
                            || self.unreachable_from_outside().contains(finding))
                }
                ScxmlError::IllegalTargetSet { .. } | ScxmlError::IllegalInitialSet { .. } => {
                    !self.leaving.iter().any(|list| self.is_default(list))
                }
                // Of a part at the top level, the states are as deep in the
                // whole chart, and the first past the limit is the same.
                ScxmlError::DepthLimitExceeded { .. } => self.depth == 0,
                // Where the list ends says nothing of the chart.
                ScxmlError::ErrorsOmitted { .. } => false,
                _ => true,
            }
        }

        /// Whether the state `finding` names is within the depth limit of
        /// validation in the whole chart.
        fn is_within_the_limit(&self, finding: &ScxmlError) -> bool {
            let order = PreOrder::new(&self.chart);
            let named = |state: &State| holder(finding) == Some(state.id.as_str());
            let mut about = order.nodes.iter().filter(|node| named(node.state));
            about.all(|node| self.depth + node.depth <= crate::DEFAULT_MAX_DEPTH)
        }

        /// Whether `list`, one of the part, is an `initial` or the default of
        /// a history state.
        fn is_default(&self, list: &Crossing) -> bool {
            let holder = list.state.as_deref();
            let holder = holder.and_then(|id| self.chart.find_state(id));
            list.transition.is_none()
                || holder.is_some_and(|state| matches!(state.kind, StateKind::History(_)))
        }

        /// `finding` of the whole chart as the part would report it, `None`
        /// when it is about a state at a position outside.
        fn as_seen_here(&self, finding: &ScxmlError) -> Option<ScxmlError> {
            let mut seen = finding.clone();
            match &mut seen {
                ScxmlError::DuplicateStateId { index, .. } | ScxmlError::EmptyStateId { index } => {
                    *index = index.checked_sub(self.state.index())?;
                }
                ScxmlError::InternalTargetNotDescendant { target: id, .. }
                | ScxmlError::HistoryTargetOutsideParent { target: id, .. }
                | ScxmlError::InitialNotDescendant { initial: id, .. } => {
                    let leaves = |list: &Crossing| list.targets.iter().any(|target| target == id);
                    if let Some(outside) = &self.outside
                        && self.leaving.iter().any(leaves)
                    {
                        *id = outside.to_string();
                    }
                }
                _ => {}
            }
            Some(seen)
        }

        /// The unreachable states of the part with every state of `entering`
        /// entered as well, from a state added for it. A list of the part
        /// has the states back that the cut took out of it, since a default
        /// that names a history state enters what that stands for. The new
        /// state is one here, since a state outside may be.
        fn unreachable_from_outside(&self) -> Vec<ScxmlError> {
            let mut chart = self.chart.clone();
            let mut taken_out: HashMap<&str, Vec<&Crossing>> = HashMap::new();
            for list in &self.entering {
                if let Some(state) = &list.state {
                    taken_out.entry(state).or_default().push(list);
                }
            }
            let mut open: Vec<&mut State> = chart.states.iter_mut().collect();
            while let Some(state) = open.pop() {
                if self.outside.as_ref() == Some(&state.id) {
                    state.kind = StateKind::History(HistoryKind::Shallow);
                }
                for list in taken_out.get(state.id.as_str()).into_iter().flatten() {
                    let ids = match list.transition {
                        None => Some(&mut state.initial),
                        Some(row) => state.transitions.get_mut(row).map(|t| &mut t.targets),
                    };
                    if let Some(ids) = ids {
                        ids.extend_from_slice(&list.targets);
                    }
                }
                open.extend(&mut state.children);
            }
            let id = fresh(chart.iter_all_states().map(|state| &state.id));
            let mut entry = State::atomic(id.clone());
            let entered = self.entering.iter().flat_map(|list| &list.targets);
            entry.transitions = chart
                .initial
                .iter()
                .chain(entered)
                .map(|id| Transition::new("enter", id.clone()))
                .collect();
            chart.initial = vec![id];
            chart.states.push(entry);
            unreachable_states(&chart)
        }
    }

    /// Whether `finding` is of a rule that validation does not check for a
    /// state past the depth limit.
    fn read_to_the_limit(finding: &ScxmlError) -> bool {
        use ScxmlError as E;
        matches!(
            finding,
            E::BlankIfCondition { .. }
                | E::FinalInParallel { .. }
                | E::FinalHasTransitions(_)
                | E::ChildrenNotAllowed(_)
                | E::InitialNotAllowed(_)
                | E::ContentNotAllowed { .. }
                | E::CompoundNoInitial(_)
                | E::InitialActionsWithoutTarget(_)
                | E::UnknownInitial { .. }
                | E::InitialNotDescendant { .. }
                | E::IllegalInitialSet { .. }
                | E::ParallelWithoutRegion(_)
                | E::OrphanHistory(_)
                | E::HistoryHasActions(_)
                | E::HistorySeveralTransitions(_)
                | E::HistoryTransitionConditional(_)
                | E::HistoryTransitionWithoutTarget(_)
                | E::HistoryTargetOutsideParent { .. }
                | E::HistoryDefaultCycle(_)
        )
    }

    /// The id of the state `finding`, an error of validation, is about.
    /// `None` for one about the chart, or a limit, and for an error that is
    /// none of validation's. The match names every variant, so a new one
    /// fails to compile until it is placed here.
    fn holder(finding: &ScxmlError) -> Option<&str> {
        use ScxmlError as E;
        match finding {
            E::DepthLimitExceeded { state, .. }
            | E::UnknownTarget { state, .. }
            | E::UnknownInitial { state, .. }
            | E::InitialNotDescendant { state, .. }
            | E::IllegalTargetSet { state, .. }
            | E::FinalInParallel { state, .. }
            | E::ContentNotAllowed { state, .. }
            | E::InvalidDelay { state, .. }
            | E::EmptyEventDescriptor { state, .. }
            | E::InternalTargetNotDescendant { state, .. }
            | E::ZeroQuorum { state, .. }
            | E::ConflictingTransitions { state, .. }
            | E::HistoryTargetOutsideParent { state, .. }
            | E::BlankIfCondition { state, .. }
            | E::DuplicateStateId { id: state, .. }
            | E::FinalHasTransitions(state)
            | E::CompoundNoInitial(state)
            | E::ParallelWithoutRegion(state)
            | E::OrphanHistory(state)
            | E::ChildrenNotAllowed(state)
            | E::InitialNotAllowed(state)
            | E::InitialActionsWithoutTarget(state)
            | E::HistoryHasActions(state)
            | E::HistorySeveralTransitions(state)
            | E::HistoryTransitionConditional(state)
            | E::HistoryTransitionWithoutTarget(state)
            | E::HistoryDefaultCycle(state)
            | E::Unreachable(state)
            | E::Deadlock(state) => Some(state),
            E::UnsafeIdentifier { state, .. }
            | E::UnsafeText { state, .. }
            | E::IllegalInitialSet { state, .. }
            | E::DuplicateId { state, .. }
            | E::UnexpectedAttribute { state, .. }
            | E::UnexpectedElement { state, .. }
            | E::MissingElement { state, .. }
            | E::XStateMismatch { state, .. } => state.as_deref(),
            E::InvalidInitial(_)
            | E::EmptyStateId { .. }
            | E::LimitExceeded { .. }
            | E::ErrorsOmitted { .. }
            | E::Xml(_)
            | E::Json(_)
            | E::MissingAttribute { .. }
            | E::InvalidAttribute { .. }
            | E::XState(_)
            | E::Archive(_)
            | E::OutputRefused
            | E::ForbiddenDeclaration
            | E::UnexpectedKey { .. }
            | E::MissingKey { .. }
            | E::InvalidValue { .. }
            | E::Ir(_)
            | E::SimNoTransition { .. }
            | E::SimFinal { .. }
            | E::SimGuardBlocked { .. }
            | E::SimQuorumBlocked { .. }
            | E::SimStep(_) => None,
        }
    }

    /// What [`narrow`] found.
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum Narrowed {
        /// The smallest part that shows the finding, and in which it holds
        /// for the whole chart ([`Part::carries_over`]).
        Part(Box<Part>),
        /// No part shows the finding, or none without its surroundings. It is
        /// there only in the context of the whole chart, or it is of a history
        /// state at the top level, which has no part and no state around it.
        OnlyInContext,
        /// The finding names no state: it is about the chart itself, or it is
        /// a limit.
        NoState,
        /// Validation of the chart does not report the finding.
        NotFound,
    }

    /// The smallest state of `chart` whose [`Part`] still shows `finding`, an
    /// error that [`validate_all`] reports for `chart`.
    ///
    /// The search tries the state the finding names, then its parent, and so
    /// on to the top. It passes over a part that shows the finding only
    /// because of what the cut left out, so that the part it returns has the
    /// fault in itself. It cuts and validates one part at most for each state
    /// that has the id and each state around one of them, so its work is the
    /// size of the chart times their number: the depth of the state, where
    /// the id is not repeated.
    pub fn narrow(chart: &Statechart, finding: &ScxmlError) -> Narrowed {
        if !validate_all(chart).contains(finding) {
            return Narrowed::NotFound;
        }
        let order = PreOrder::new(chart);
        let named: Vec<usize> = match finding {
            ScxmlError::DuplicateStateId { index, .. } | ScxmlError::EmptyStateId { index } => {
                vec![*index]
            }
            // Where several states have the id, the finding does not say
            // which it is about.
            _ => match holder(finding) {
                Some(id) => {
                    let nodes = order.nodes.iter().enumerate();
                    nodes
                        .filter(|(_, node)| node.state.id == id)
                        .map(|(i, _)| i)
                        .collect()
                }
                None => return Narrowed::NoState,
            },
        };
        // Each state at or above one of them, by the size of its part.
        let mut sizes: HashMap<usize, usize> = HashMap::new();
        for named in named {
            let mut next = Some(named);
            while let Some((at, node)) = next.and_then(|at| Some((at, order.nodes.get(at)?))) {
                if sizes.insert(at, node.end - at).is_some() {
                    break;
                }
                next = node.parent;
            }
        }
        let mut candidates: Vec<_> = sizes.into_iter().map(|(at, size)| (size, at)).collect();
        candidates.sort_unstable();
        for (_, at) in candidates {
            if let Some(part) = cut_at(chart, &order, at)
                && let Some(seen) = part.as_seen_here(finding)
                && part.shows(finding)
                && part.carries_over(&seen)
            {
                return Narrowed::Part(Box::new(part));
            }
        }
        Narrowed::OnlyInContext
    }
}
