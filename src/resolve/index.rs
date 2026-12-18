//! Lookups in a resolved chart by position and by name.

use std::borrow::Cow;
use std::collections::HashMap;

use compact_str::CompactString;

use super::{ResolvedChart, ResolvedState, ResolvedTransition, StateId, TransitionId};

/// The tables of an [`IrIndex`], owned, so that a holder of the chart can
/// keep them beside it and lend them to an index in O(1).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct IndexTables {
    /// The position of the first state that carries each id.
    ids: HashMap<CompactString, StateId>,
    /// For each state, one past the position of the last state of its
    /// subtree.
    end: Vec<usize>,
}

impl IndexTables {
    /// The tables of `states`, built in one pass over them and one pass back.
    pub(crate) fn new(states: &[ResolvedState]) -> Self {
        let mut ids = HashMap::with_capacity(states.len());
        for (i, s) in states.iter().enumerate() {
            ids.entry(s.id.clone())
                .or_insert(StateId::new(super::position(i)));
        }
        let mut end: Vec<usize> = (1..=states.len()).collect();
        for i in (0..states.len()).rev() {
            if let Some(p) = states[i].parent.map(StateId::index).filter(|&p| p < i) {
                end[p] = end[p].max(end[i]);
            }
        }
        Self { ids, end }
    }
}

/// A view of a resolved chart's hierarchy: names to positions, parents,
/// children, ancestors and the descendant test.
///
/// It is built once, in one linear pass over the states: a map from each id
/// to the position of the first state that carries it, and the end of each
/// state's subtree, found by one pass over the positions from the last to
/// the first in which a state counts toward the subtree of its parent only
/// when the parent comes before it. The build follows no chain of parents,
/// so it ends on any chart, a chart whose parent links loop included.
/// `parent` and `children` read the chart's own fields.
///
/// `is_descendant` is a test on the range of positions a subtree spans. It
/// is exact on every chart whose states are in pre-order, where the parent of
/// each state after the first is the state just before it or one of that
/// state's ancestors, as `resolve` writes them and as
/// [`ResolvedChart::check`] requires: there every subtree spans one
/// contiguous range of positions. On a chart whose states are not in
/// pre-order, which `check` refuses, it may answer wrongly. No method panics
/// on any chart, one that `check` refuses included: a position out of range
/// gives an empty answer.
#[derive(Debug, Clone)]
pub struct IrIndex<'a> {
    states: &'a [ResolvedState],
    /// The id map and the subtree ends, built here or lent by a holder.
    tables: Cow<'a, IndexTables>,
}

impl<'a> IrIndex<'a> {
    /// The index of `states`, built in one pass over them and one pass back.
    pub(crate) fn new(states: &'a [ResolvedState]) -> Self {
        Self {
            states,
            tables: Cow::Owned(IndexTables::new(states)),
        }
    }

    /// The index of `states` over `tables`, which [`IndexTables::new`] built
    /// from the same states; it borrows them, in O(1).
    #[cfg(feature = "interpret")]
    pub(crate) fn with_tables(states: &'a [ResolvedState], tables: &'a IndexTables) -> Self {
        Self {
            states,
            tables: Cow::Borrowed(tables),
        }
    }

    /// The states the index was built from.
    pub(crate) fn states(&self) -> &'a [ResolvedState] {
        self.states
    }

    /// The position of the first state named `id`.
    pub fn state_id(&self, id: &str) -> Option<StateId> {
        self.tables.ids.get(id).copied()
    }

    /// The parent of `state` as the state records it; `None` for a
    /// top-level state and for a position out of range.
    pub fn parent(&self, state: StateId) -> Option<StateId> {
        self.states.get(state.index()).and_then(|s| s.parent)
    }

    /// The children of `state` as the state records them; empty for a
    /// position out of range.
    pub fn children(&self, state: StateId) -> &'a [StateId] {
        self.states
            .get(state.index())
            .map_or(&[], |s| s.children.as_slice())
    }

    /// The proper ancestors of `state`, nearest first, following the
    /// parents the states record. The walk stops at the first parent that
    /// is not before the state it was reached from, so it takes fewer steps
    /// than there are states, whatever the parent links hold.
    pub fn ancestors(&self, state: StateId) -> impl Iterator<Item = StateId> + '_ {
        let states = self.states;
        std::iter::successors(Some(state), move |&at| {
            states
                .get(at.index())
                .and_then(|s| s.parent)
                .filter(|p| p.index() < at.index())
        })
        .skip(1)
    }

    /// One past the position of the last state of `state`'s subtree, so that
    /// the proper descendants of `state` are the positions after it and
    /// before this end; `None` for a position out of range. Exact on the
    /// charts on which [`is_descendant`](Self::is_descendant) is.
    #[cfg(any(feature = "interpret", feature = "codegen"))]
    pub(crate) fn subtree_end(&self, state: StateId) -> Option<usize> {
        self.tables.end.get(state.index()).copied()
    }

    /// Whether `descendant` is a proper descendant of `ancestor`: whether it
    /// lies after `ancestor` and inside the range of positions its subtree
    /// spans. One comparison of positions; see the type's documentation for
    /// the charts on which it is exact.
    pub fn is_descendant(&self, descendant: StateId, ancestor: StateId) -> bool {
        let (d, a) = (descendant.index(), ancestor.index());
        a < d && self.tables.end.get(a).is_some_and(|&end| d < end)
    }
}

impl ResolvedChart {
    /// The state at `id`, `None` when there is none.
    pub fn state(&self, id: StateId) -> Option<&ResolvedState> {
        self.states.get(id.index())
    }

    /// The transition at `id`, `None` when there is none.
    pub fn transition(&self, id: TransitionId) -> Option<&ResolvedTransition> {
        self.transitions.get(id.index())
    }

    /// The position of the first state named `id`, by a linear search.
    pub fn state_id(&self, id: &str) -> Option<StateId> {
        self.states
            .iter()
            .position(|s| s.id == id)
            .and_then(|i| u32::try_from(i).ok())
            .map(StateId::new)
    }

    /// The first state named `id`, by a linear search.
    pub fn state_named(&self, id: &str) -> Option<&ResolvedState> {
        self.states.iter().find(|s| s.id == id)
    }

    /// The index of the chart's hierarchy, built in one linear pass; see
    /// [`IrIndex`].
    pub fn index(&self) -> IrIndex<'_> {
        IrIndex::new(&self.states)
    }
}
