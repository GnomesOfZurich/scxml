//! Canonical ordering of the resolved IR.
//!
//! `resolve` emits states and transitions in document order
//! ([`rows_in_document_order`]). A transition's targets and the initial
//! lists each name a set of states, so their written order carries no
//! meaning. This module puts them in the order the [`resolve`](super)
//! module documentation gives.
//!
//! On a list without history states the order carries no meaning: the
//! structural pass admits such a list only when it is a legal state
//! specification, and on a legal one the entry procedure of Appendix D of
//! the standard enters the same set whatever order the targets are written
//! in, while on a list that holds a state beside its own ancestor it would
//! not. A list that names a history state is refused when some records the
//! history states can hold make it no legal state specification, each
//! history state replaced by its record or default, except in the cases the
//! structural pass leaves to the run. The engines replace every history
//! state of a list before they build the entry set, so on such a list the
//! order carries no meaning either.

use compact_str::CompactString;

use super::{IrIndex, ResolvedState, StateId};
use crate::model::State;
use crate::model::state::StateKind;

/// The states `names` name, in document order and without repeats.
///
/// A name is the position of the first state that carries it, as `index`
/// maps it. A name that names no state of the chart has no position and is
/// left out, so even an invalid chart lowers deterministically.
pub(super) fn targets(names: &[CompactString], index: &IrIndex<'_>) -> Vec<StateId> {
    let mut targets: Vec<StateId> = names
        .iter()
        .filter_map(|name| index.state_id(name))
        .collect();
    targets.sort_unstable();
    targets.dedup();
    targets
}

/// The rows of the chart in document order, each as the position of its
/// state and its index among that state's transitions.
///
/// A depth-first pre-order walk of `states` places each transition among
/// its state's children by the largest `children_before` of it and the
/// transitions written before it, so a state's rows keep the order written.
/// A count past the children places the transition after the last child. A
/// history state's transition is its default, not a row.
///
/// `sources[i]` is the source state of `states[i]`. The walk keeps its own
/// stack and is linear in the states and the transitions.
pub(super) fn rows_in_document_order(
    states: &[ResolvedState],
    sources: &[&State],
) -> Vec<(usize, usize)> {
    let mut order = Vec::with_capacity(sources.iter().map(|s| s.transitions.len()).sum());
    let mut open: Vec<Placing> = Vec::new();
    for (at, state) in states.iter().enumerate() {
        let parent = state.parent.map(StateId::index);
        while let Some(mut top) = open.pop() {
            if Some(top.state) == parent {
                open.push(top);
                break;
            }
            top.close(sources, &mut order);
            if let Some(above) = open.last_mut() {
                above.done += 1;
                above.place(sources, &mut order);
            }
        }
        let mut placing = Placing::new(at, sources);
        placing.place(sources, &mut order);
        open.push(placing);
    }
    while let Some(mut top) = open.pop() {
        top.close(sources, &mut order);
        if let Some(above) = open.last_mut() {
            above.done += 1;
            above.place(sources, &mut order);
        }
    }
    order
}

/// A state the walk of [`rows_in_document_order`] holds open: how many of
/// its children are done, its first transition not yet placed, and the
/// largest `children_before` of those placed.
struct Placing {
    state: usize,
    done: usize,
    next: usize,
    reach: u32,
}

impl Placing {
    fn new(state: usize, sources: &[&State]) -> Self {
        let next = match sources.get(state) {
            Some(s) if matches!(s.kind, StateKind::History(_)) => s.transitions.len(),
            _ => 0,
        };
        Self {
            state,
            done: 0,
            next,
            reach: 0,
        }
    }

    /// Place the transitions whose place is reached once `done` children
    /// are done, and every one left when `closed`.
    fn advance(&mut self, sources: &[&State], order: &mut Vec<(usize, usize)>, closed: bool) {
        let Some(source) = sources.get(self.state) else {
            return;
        };
        while let Some(t) = source.transitions.get(self.next) {
            let reach = self.reach.max(t.children_before);
            let fits = usize::try_from(reach).is_ok_and(|r| r <= self.done);
            if !closed && !fits {
                break;
            }
            order.push((self.state, self.next));
            self.reach = reach;
            self.next += 1;
        }
    }

    fn place(&mut self, sources: &[&State], order: &mut Vec<(usize, usize)>) {
        self.advance(sources, order, false);
    }

    fn close(&mut self, sources: &[&State], order: &mut Vec<(usize, usize)>) {
        self.advance(sources, order, true);
    }
}
