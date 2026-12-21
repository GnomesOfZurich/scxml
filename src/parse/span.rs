//! Where the parts of a chart read from XML stand in the source.

use std::collections::HashMap;

use compact_str::CompactString;

use crate::error::ScxmlError;
use crate::resolve::{StateId, TransitionId};

/// A position in an XML source: the byte offset of an element's `<`, and
/// its line and column, both counted from 1, the column in characters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Span {
    /// The byte offset of the element's `<`, counted from 0.
    pub offset: usize,
    /// The line, counted from 1.
    pub line: usize,
    /// The column in characters, counted from 1.
    pub column: usize,
}

/// Where the parts of a chart stand in the XML source it was read from,
/// kept beside the chart and out of it, so equality, serde, the archive and
/// the fingerprint of the chart do not see it.
///
/// It is keyed as the resolved chart keys: a state by its position in a
/// depth-first pre-order walk ([`StateId`]); a transition by its row
/// ([`TransitionId`]): the transitions in document order, where the
/// transition of a history state is no row but its default
/// ([`SpanTable::history_default`]); an action by its
/// state and its position in the pre-order of that state's action lists,
/// taken in this order: entry actions, initial content, exit actions, the
/// actions of each transition, the finalize actions of each invocation.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SpanTable {
    chart: Option<Span>,
    states: Vec<Span>,
    ids: HashMap<CompactString, StateId>,
    /// Per state: where its rows start in `row_ids` and how many it has,
    /// none for a history state.
    rows: Vec<(usize, usize)>,
    /// The row of each transition, the states' in pre-order, each state's in
    /// the order written.
    row_ids: Vec<TransitionId>,
    transitions: Vec<Span>,
    history_defaults: HashMap<usize, Span>,
    actions: Vec<Vec<Span>>,
}

impl SpanTable {
    /// The span of the document element.
    pub fn chart(&self) -> Option<Span> {
        self.chart
    }

    /// The span of the state at pre-order position `id`.
    pub fn state(&self, id: StateId) -> Option<Span> {
        self.states.get(id.index()).copied()
    }

    /// The pre-order position of the first state with the id `id`.
    pub fn state_id(&self, id: &str) -> Option<StateId> {
        self.ids.get(id).copied()
    }

    /// The span of the transition of row `id`.
    pub fn transition(&self, id: TransitionId) -> Option<Span> {
        self.transitions.get(id.index()).copied()
    }

    /// The row of the `index`-th transition of the state `state`, `None`
    /// past its transitions and for a history state, whose transition is no
    /// row.
    pub fn transition_of(&self, state: StateId, index: usize) -> Option<TransitionId> {
        let (first, count) = *self.rows.get(state.index())?;
        if index >= count {
            return None;
        }
        self.row_ids.get(first + index).copied()
    }

    /// The span of the default transition of the history state `state`.
    pub fn history_default(&self, state: StateId) -> Option<Span> {
        self.history_defaults.get(&state.index()).copied()
    }

    /// The span of the action at position `index` in the pre-order of the
    /// action lists of the state `state`.
    pub fn action(&self, state: StateId, index: usize) -> Option<Span> {
        self.actions.get(state.index())?.get(index).copied()
    }

    /// The span an error points at, found from the state, the transition or
    /// the position it names: a transition's for an error that names a
    /// state and a transition (a history state's default for its index 0),
    /// the state's for one that names a state, the state's at its position
    /// for `DuplicateStateId` and `EmptyStateId`, the document element's for
    /// `InvalidInitial`, and `None` for an error that names none of these. A
    /// state named by id is the first state with that id.
    pub fn span_of(&self, error: &ScxmlError) -> Option<Span> {
        use ScxmlError as E;
        match error {
            E::UnknownTarget {
                state, transition, ..
            }
            | E::IllegalTargetSet {
                state, transition, ..
            }
            | E::EmptyEventDescriptor {
                state, transition, ..
            }
            | E::InternalTargetNotDescendant {
                state, transition, ..
            }
            | E::ZeroQuorum { state, transition }
            | E::ConflictingTransitions {
                state, transition, ..
            } => self.transition_span(state, Some(*transition)),
            E::InvalidDelay {
                state, transition, ..
            }
            | E::BlankIfCondition { state, transition } => self.transition_span(state, *transition),
            E::DuplicateId {
                state: Some(state),
                transition,
                ..
            }
            | E::UnsafeIdentifier {
                state: Some(state),
                transition,
                ..
            }
            | E::UnsafeText {
                state: Some(state),
                transition,
                ..
            }
            | E::XStateMismatch {
                state: Some(state),
                transition,
                ..
            } => self.transition_span(state, *transition),
            E::DuplicateId { state: None, .. }
            | E::UnsafeIdentifier { state: None, .. }
            | E::UnsafeText { state: None, .. }
            | E::XStateMismatch { state: None, .. } => None,
            E::DepthLimitExceeded { state, .. }
            | E::UnknownInitial { state, .. }
            | E::InitialNotDescendant { state, .. }
            | E::FinalInParallel { state, .. }
            | E::ContentNotAllowed { state, .. }
            | E::HistoryTargetOutsideParent { state, .. }
            | E::FinalHasTransitions(state)
            | E::CompoundNoInitial(state)
            | E::ParallelWithoutRegion(state)
            | E::OrphanHistory(state)
            | E::HistoryDefaultCycle(state)
            | E::ChildrenNotAllowed(state)
            | E::InitialNotAllowed(state)
            | E::InitialActionsWithoutTarget(state)
            | E::HistoryHasActions(state)
            | E::HistorySeveralTransitions(state)
            | E::HistoryTransitionConditional(state)
            | E::HistoryTransitionWithoutTarget(state)
            | E::Unreachable(state)
            | E::Deadlock(state)
            | E::SimNoTransition { state, .. }
            | E::SimFinal { state }
            | E::SimGuardBlocked { state, .. }
            | E::SimQuorumBlocked { state, .. } => self.state_span(state),
            E::IllegalInitialSet { state, .. }
            | E::UnexpectedElement { state, .. }
            | E::UnexpectedAttribute { state, .. }
            | E::MissingElement { state, .. } => {
                state.as_deref().and_then(|state| self.state_span(state))
            }
            E::DuplicateStateId { index, .. } | E::EmptyStateId { index } => {
                self.states.get(*index).copied()
            }
            E::InvalidInitial(_) => self.chart,
            E::Xml(_)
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
            | E::LimitExceeded { .. }
            | E::ErrorsOmitted { .. }
            | E::Ir(_)
            | E::SimStep(_) => None,
        }
    }

    /// The span of the first state with the id `state`.
    fn state_span(&self, state: &str) -> Option<Span> {
        self.state(self.state_id(state)?)
    }

    /// The span of the `transition`-th transition of the first state with
    /// the id `state`, or of the state itself when no transition is named.
    fn transition_span(&self, state: &str, transition: Option<usize>) -> Option<Span> {
        let id = self.state_id(state)?;
        let Some(index) = transition else {
            return self.state(id);
        };
        match self.transition_of(id, index) {
            Some(row) => self.transition(row),
            None if index == 0 => self.history_default(id),
            None => None,
        }
    }
}

/// What the reader records of one state.
#[derive(Default)]
pub(crate) struct StateSpans {
    /// The spans of its transitions, in document order.
    pub(crate) transitions: Vec<Span>,
    /// Whether it is a history state, whose transition is no row.
    pub(crate) history: bool,
    /// The spans of its actions in the order of [`SpanTable::action`].
    pub(crate) actions: Vec<Span>,
}

/// The table as the reader builds it, with a cursor that carries the line
/// and the column forward with the offset, so the table costs one pass over
/// the source.
pub(crate) struct SpanBuilder {
    chart: Option<Span>,
    states: Vec<Span>,
    ids: HashMap<CompactString, StateId>,
    per_state: Vec<StateSpans>,
    cursor: Span,
}

/// The state id of the pre-order position `index`.
fn position(index: usize) -> StateId {
    StateId::new(u32::try_from(index).unwrap_or(u32::MAX))
}

impl SpanBuilder {
    /// An empty table, its cursor at the start of the source.
    pub(crate) fn new() -> Self {
        Self {
            chart: None,
            states: Vec::new(),
            ids: HashMap::new(),
            per_state: Vec::new(),
            cursor: Span {
                offset: 0,
                line: 1,
                column: 1,
            },
        }
    }

    /// The span of the element whose `<` is at byte `offset` of `src`,
    /// which is not before the last one asked for.
    pub(crate) fn at(&mut self, src: &[u8], offset: usize) -> Span {
        let end = offset.min(src.len());
        let start = self.cursor.offset.min(end);
        for byte in src.get(start..end).unwrap_or_default() {
            note_cursor_byte();
            if *byte == b'\n' {
                self.cursor.line += 1;
                self.cursor.column = 1;
            } else if (*byte & 0xC0) != 0x80 {
                self.cursor.column += 1;
            }
        }
        self.cursor.offset = end;
        self.cursor
    }

    /// Record the span of the document element.
    pub(crate) fn chart(&mut self, span: Span) {
        self.chart = Some(span);
    }

    /// Record the next state in pre-order: its id and span. Returns its
    /// position. The empty id, of a state written without one, is not
    /// recorded: [`Self::name`] records the id the reader generates for it.
    pub(crate) fn state(&mut self, id: &str, span: Span) -> usize {
        let index = self.states.len();
        self.states.push(span);
        if !id.is_empty() {
            self.ids
                .entry(CompactString::from(id))
                .or_insert_with(|| position(index));
        }
        self.per_state.push(StateSpans::default());
        index
    }

    /// Record `id` as the id of the state at the pre-order position `index`,
    /// unless a state before it holds that id.
    pub(crate) fn name(&mut self, index: usize, id: &str) {
        self.ids
            .entry(CompactString::from(id))
            .or_insert_with(|| position(index));
    }

    /// Record what the reader collected for the state at `index`.
    pub(crate) fn finish_state(&mut self, index: usize, spans: StateSpans) {
        if let Some(slot) = self.per_state.get_mut(index) {
            *slot = spans;
        }
    }

    /// The table, with the rows numbered.
    pub(crate) fn finish(self) -> SpanTable {
        let mut table = SpanTable {
            chart: self.chart,
            states: self.states,
            ids: self.ids,
            ..SpanTable::default()
        };
        // The rows in document order, which is the order of the offsets of
        // their elements, as `resolve` numbers them; within a state, that is
        // the order written.
        let mut written: Vec<(Span, usize)> = Vec::new();
        for (index, state) in self.per_state.into_iter().enumerate() {
            if state.history {
                table.rows.push((written.len(), 0));
                if let Some(first) = state.transitions.first() {
                    table.history_defaults.insert(index, *first);
                }
            } else {
                table.rows.push((written.len(), state.transitions.len()));
                written.extend(state.transitions.iter().map(|span| (*span, index)));
            }
            table.actions.push(state.actions);
        }
        // Each state's next slot in `row_ids`, from its first.
        let mut next: Vec<usize> = table.rows.iter().map(|&(first, _)| first).collect();
        table.row_ids = vec![TransitionId::new(0); written.len()];
        written.sort_by_key(|&(span, ..)| span.offset);
        for (row, (span, index)) in written.into_iter().enumerate() {
            if let Some(at) = next.get_mut(index) {
                if let Some(slot) = table.row_ids.get_mut(*at) {
                    *slot = TransitionId::new(u32::try_from(row).unwrap_or(u32::MAX));
                }
                *at += 1;
            }
            table.transitions.push(span);
        }
        table
    }
}

/// Counts the bytes the cursor passes in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_cursor_byte() {}

#[cfg(test)]
thread_local! {
    /// Bytes the cursor passed on this thread. Thread-local, since the unit
    /// tests of one binary run in parallel.
    pub(crate) static CURSOR_BYTES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_cursor_byte() {
    CURSOR_BYTES.with(|count| count.set(count.get() + 1));
}
