//! The moves of a resolved chart between states, and the rows each state
//! offers an event.

use std::collections::{BTreeMap, HashMap};

use compact_str::CompactString;

use super::{EventDescriptor, ResolvedChart, StateId, TransitionId, position};
use crate::model::StateKind;

impl ResolvedChart {
    /// The chart's [`MoveMap`], built in one pass over the rows.
    pub fn moves(&self) -> MoveMap<'_> {
        MoveMap::new(self)
    }
}

/// The rows of a resolved chart indexed by state: the rows that take each
/// move from a source state to a target, and the rows each state offers
/// each event name.
///
/// A move is a row's source state and one of its targets as written. A row
/// with several targets makes one move to each, and a targetless row makes
/// none. A move into a history state names the history state, not the
/// states it restores. An inherited row is listed once, under the state
/// that defines it. For the configurations a row leads to, see the
/// interpreter's `configuration_graph` (feature `interpret`).
///
/// A row matches an event name when one of its descriptors matches it, as
/// in [`EventDescriptor::matches`]. Eventless rows match no name. The map
/// depends only on the resolved chart, so charts with one fingerprint give
/// equal maps.
#[derive(Debug, Clone)]
pub struct MoveMap<'c> {
    chart: &'c ResolvedChart,
    moves: BTreeMap<(StateId, StateId), Vec<TransitionId>>,
    /// The rows whose descriptors include `Prefix(name)`, in table order.
    by_name: HashMap<CompactString, Vec<TransitionId>>,
    /// The rows with the descriptor `*`, in table order.
    any: Vec<TransitionId>,
}

impl<'c> MoveMap<'c> {
    fn new(chart: &'c ResolvedChart) -> Self {
        let mut moves: BTreeMap<(StateId, StateId), Vec<TransitionId>> = BTreeMap::new();
        let mut by_name: HashMap<CompactString, Vec<TransitionId>> = HashMap::new();
        let mut any = Vec::new();
        for (i, row) in chart.transitions.iter().enumerate() {
            let id = TransitionId::new(position(i));
            for &target in &row.targets {
                moves.entry((row.source, target)).or_default().push(id);
            }
            for descriptor in &row.descriptors {
                match descriptor {
                    EventDescriptor::Any => any.push(id),
                    EventDescriptor::Prefix(name) => {
                        by_name.entry(name.clone()).or_default().push(id);
                    }
                }
            }
        }
        Self {
            chart,
            moves,
            by_name,
            any,
        }
    }

    /// The rows that move from `source` to `target`, in table order. Empty
    /// when no row does.
    pub fn rows(&self, source: StateId, target: StateId) -> &[TransitionId] {
        self.moves.get(&(source, target)).map_or(&[], Vec::as_slice)
    }

    /// The descriptors of the rows that move from `source` to `target`,
    /// sorted and without repeats, `*` first. An eventless row adds none, so
    /// a move that only eventless rows take has none.
    pub fn descriptors(&self, source: StateId, target: StateId) -> Vec<&'c EventDescriptor> {
        let chart = self.chart;
        let mut found: Vec<&'c EventDescriptor> = self
            .rows(source, target)
            .iter()
            .filter_map(|t| chart.transition(*t))
            .flat_map(|row| row.descriptors.iter())
            .collect();
        found.sort_unstable();
        found.dedup();
        found
    }

    /// Every move with its rows, in order of the source, then the target.
    pub fn iter(&self) -> impl Iterator<Item = (StateId, StateId, &[TransitionId])> + '_ {
        self.moves
            .iter()
            .map(|(&(source, target), rows)| (source, target, rows.as_slice()))
    }

    /// The rows with a descriptor that matches the event `name`, in table
    /// order: those with `*`, and those with a descriptor that is `name` or
    /// a prefix of it ending before a `.`. The work is one lookup per `.` in
    /// the name, plus the rows found.
    pub fn rows_matching(&self, name: &str) -> Vec<TransitionId> {
        let mut found = self.any.clone();
        let prefixes = name
            .match_indices('.')
            .map(|(at, _)| &name[..at])
            .chain(std::iter::once(name));
        for prefix in prefixes {
            if let Some(rows) = self.by_name.get(prefix) {
                found.extend_from_slice(rows);
            }
        }
        found.sort_unstable();
        found.dedup();
        found
    }

    /// The rows `state` offers the event `name`: those of
    /// [`ResolvedChart::effective_transitions`] that match it, in priority
    /// order, the order the interpreter's selection tries them. Any state
    /// may be asked. The interpreter's selection asks only the active atomic
    /// and final states, which [`offers`](Self::offers) lists.
    pub fn offered(&self, state: StateId, name: &str) -> Vec<TransitionId> {
        let matching = self.rows_matching(name);
        self.offered_from(state, &matching)
    }

    /// The rows each atomic and final state offers the event `name`, in
    /// document order of the states, each state's rows in priority order;
    /// a state that offers none is left out. These are the states that
    /// select in the interpreter, and a row inherited from an ancestor is
    /// listed under each of them. The work is one pass over the states and
    /// their rows in priority order.
    pub fn offers(&self, name: &str) -> Vec<(StateId, Vec<TransitionId>)> {
        let matching = self.rows_matching(name);
        if matching.is_empty() {
            return Vec::new();
        }
        self.chart
            .states
            .iter()
            .enumerate()
            .filter(|(_, s)| matches!(s.kind, StateKind::Atomic | StateKind::Final))
            .filter_map(|(i, _)| {
                let state = StateId::new(position(i));
                let rows = self.offered_from(state, &matching);
                (!rows.is_empty()).then_some((state, rows))
            })
            .collect()
    }

    /// The rows of `state` in priority order that `matching`, sorted, holds.
    fn offered_from(&self, state: StateId, matching: &[TransitionId]) -> Vec<TransitionId> {
        self.chart
            .effective_transitions(state)
            .filter(|t| matching.binary_search(t).is_ok())
            .collect()
    }
}
