//! Three forms XState runs otherwise than the Recommendation, found on the
//! chart a reader built: the strict entry refuses them, and the lenient
//! entries read them (the module documentation states each).
//!
//! Each finder names the form, not the runs that differ: a machine that
//! holds it may never reach the configuration where the two differ, so
//! each is wider than those runs, and each says by how much.

use std::collections::HashMap;

use super::export::step;
use crate::model::state::{HistoryKind, State, StateKind};
use crate::model::transition::{Transition, TransitionType};

/// The states of a chart in document order, each with its parent, its
/// children and the end of its subtree (one past its last descendant).
struct Tree<'a> {
    states: Vec<&'a State>,
    parent: Vec<Option<usize>>,
    children: Vec<Vec<usize>>,
    end: Vec<usize>,
    by_id: HashMap<&'a str, usize>,
}

impl<'a> Tree<'a> {
    /// Bound: one visit per state, with no recursion.
    fn of(states: &'a [State]) -> Self {
        let mut tree = Tree {
            states: Vec::new(),
            parent: Vec::new(),
            children: Vec::new(),
            end: Vec::new(),
            by_id: HashMap::new(),
        };
        let mut stack: Vec<(&State, Option<usize>)> =
            states.iter().rev().map(|s| (s, None)).collect();
        while let Some((state, parent)) = stack.pop() {
            let i = tree.states.len();
            tree.states.push(state);
            tree.parent.push(parent);
            tree.children.push(Vec::new());
            if let Some(p) = parent
                && let Some(siblings) = tree.children.get_mut(p)
            {
                siblings.push(i);
            }
            tree.by_id.entry(state.id.as_str()).or_insert(i);
            stack.extend(state.children.iter().rev().map(|c| (c, Some(i))));
        }
        // A child's index is above its parent's, so a walk down the indices
        // adds each subtree to its parent's after it is complete.
        let mut size = vec![1usize; tree.states.len()];
        for i in (0..tree.states.len()).rev() {
            if let Some(p) = tree.parent[i] {
                size[p] += size[i];
            }
        }
        tree.end = size.iter().enumerate().map(|(i, n)| i + n).collect();
        tree
    }

    fn kind(&self, i: usize) -> &StateKind {
        &self.states[i].kind
    }

    /// Whether `x` is `r` or below it.
    fn within(&self, x: usize, r: usize) -> bool {
        r <= x && x < self.end[r]
    }

    /// Whether `x` is a proper descendant of `r`.
    fn below(&self, x: usize, r: usize) -> bool {
        r < x && x < self.end[r]
    }

    fn targets(&self, t: &Transition) -> Vec<usize> {
        t.targets
            .iter()
            .filter_map(|id| self.by_id.get(id.as_str()).copied())
            .collect()
    }

    /// The domain of transition `t` of state `source` with targets
    /// `targets`, as the Recommendation takes it, `None` for the document:
    /// the source of an internal transition of a compound state whose
    /// targets all lie below it, else the nearest compound proper ancestor
    /// of the source above every target. A history state's default enters
    /// below the history state's parent.
    fn domain(&self, source: usize, t: &Transition, targets: &[usize]) -> Option<usize> {
        if matches!(self.kind(source), StateKind::History(_)) {
            return self.parent[source];
        }
        if t.transition_type == TransitionType::Internal
            && *self.kind(source) == StateKind::Compound
            && targets.iter().all(|&x| self.below(x, source))
        {
            return Some(source);
        }
        let mut at = self.parent[source];
        while let Some(a) = at {
            if *self.kind(a) == StateKind::Compound && targets.iter().all(|&x| self.below(x, a)) {
                return Some(a);
            }
            at = self.parent[a];
        }
        None
    }

    /// Whether state `p` lies strictly below `domain` (`None` for the
    /// document), so that a transition with that domain enters it.
    fn entered_below(&self, p: usize, domain: Option<usize>) -> bool {
        domain.is_none_or(|d| self.below(p, d))
    }
}

/// Whether `state` is a compound state whose `initial` holds actions.
fn initial_content(state: &State) -> bool {
    state.kind == StateKind::Compound && !state.initial_actions.is_empty()
}

/// The first parallel state with eventless transitions in two of its
/// regions that XState can run otherwise than SCXML.
///
/// XState selects eventless transitions over the active atomic states in
/// the order they were entered, SCXML in document order; once a region has
/// moved and another has not, the two orders part. Of two eventless
/// transitions in two regions selected together, the order shows when both
/// have actions (they run in the order selected), and when both have
/// targets and one of them leaves its region (they conflict, and the one
/// selected first is taken). Transitions on the parallel state or above it
/// are selected by the states of every region alike, and a descendant's
/// transition preempts an ancestor's in either order, so only transitions
/// of states in the regions count. The finder asks nothing of guards, of
/// whether the two can be enabled together, or of whether the regions'
/// order of entry can part, so it is wider than the runs that differ.
///
/// Bound: for each parallel state one visit per state below it, so one
/// visit per state for each parallel ancestor.
pub(super) fn eventless_order(states: &[State]) -> Option<&State> {
    let tree = Tree::of(states);
    for p in 0..tree.states.len() {
        if *tree.kind(p) != StateKind::Parallel {
            continue;
        }
        let mut acting = 0;
        let mut targeted = 0;
        let mut leaving = 0;
        for &r in &tree.children[p] {
            if matches!(tree.kind(r), StateKind::History(_)) {
                continue;
            }
            let (mut acts, mut targets, mut leaves) = (false, false, false);
            for x in r..tree.end[r] {
                if matches!(tree.kind(x), StateKind::History(_)) {
                    continue;
                }
                for t in &tree.states[x].transitions {
                    if t.event.is_some() || t.delay.is_some() {
                        continue;
                    }
                    acts |= !t.actions.is_empty();
                    let ts = tree.targets(t);
                    if ts.is_empty() {
                        continue;
                    }
                    targets = true;
                    leaves |= tree.domain(x, t, &ts).is_none_or(|d| !tree.within(d, r));
                }
            }
            acting += usize::from(acts);
            targeted += usize::from(targets);
            leaving += usize::from(leaves);
            // Two regions with actions, or a region whose transition leaves
            // it beside another with a target.
            if acting >= 2 || (leaving >= 1 && targeted >= 2) {
                return Some(tree.states[p]);
            }
        }
    }
    None
}

/// The first compound state in a region of a parallel state whose
/// `initial` holds actions and that a transition enters as the region of a
/// parallel state it enters through a target in another region.
///
/// XState enters such a region without running its initial's actions
/// (only a state a transition targets, or one entered as the default of
/// its parent, runs them); SCXML enters every region that holds no target
/// by default and runs them. A transition counts when the parallel state
/// lies strictly below its domain, a target lies below the parallel state
/// in another region, and no target lies in the region. A history state's
/// default counts as a transition whose domain is the history state's
/// parent. The finder asks nothing of whether the transition can be taken,
/// so it is wider than the runs that differ.
///
/// Bound: for each transition, one step per state on the paths from its
/// targets up to its domain, twice, and at each parallel state on those
/// paths one test per region of the form. A region holds a target when it
/// lies on one of those paths, which the first walk marks, so the test of a
/// region is one read, whatever the number of targets.
pub(super) fn region_initial(states: &[State]) -> Option<&State> {
    let tree = Tree::of(states);
    let n = tree.states.len();
    // For each parallel state, its regions of the form.
    let formed: Vec<Vec<usize>> = (0..n)
        .map(|p| {
            if *tree.kind(p) != StateKind::Parallel {
                return Vec::new();
            }
            tree.children[p]
                .iter()
                .copied()
                .filter(|&r| initial_content(tree.states[r]))
                .collect()
        })
        .collect();
    if formed.iter().all(Vec::is_empty) {
        return None;
    }
    // For each state, the number of the last transition that marked it as
    // holding a target, and of the last whose walk read its regions.
    let mut holds = vec![0usize; n];
    let mut read = vec![0usize; n];
    let mut number = 0usize;
    for source in 0..n {
        for t in &tree.states[source].transitions {
            let ts = tree.targets(t);
            if ts.is_empty() {
                continue;
            }
            let domain = tree.domain(source, t, &ts);
            number += 1;
            // Mark every state below the domain that holds a target: the walk
            // from a target stops at a state an earlier walk marked, whose
            // ancestors that walk marked too.
            for &y in &ts {
                let mut at = Some(y);
                while let Some(s) = at {
                    step(1);
                    if holds[s] == number || !tree.entered_below(s, domain) {
                        break;
                    }
                    holds[s] = number;
                    at = tree.parent[s];
                }
            }
            // The region on the path from a target holds that target, so a
            // region of the form that is not marked is one the transition
            // enters with no target in it. A parallel state's regions are
            // read once per transition, at the first walk that reaches it;
            // a later walk that reaches it stops there, since the first
            // went on above it.
            for &x in &ts {
                let mut at = tree.parent[x];
                while let Some(p) = at {
                    step(1);
                    if read[p] == number || !tree.entered_below(p, domain) {
                        break;
                    }
                    read[p] = number;
                    for &r in &formed[p] {
                        step(1);
                        if holds[r] != number {
                            return Some(tree.states[r]);
                        }
                    }
                    at = tree.parent[p];
                }
            }
        }
    }
    None
}

/// The first shallow history state with a sibling that is a compound state
/// whose `initial` holds actions, and that sibling.
///
/// XState restores a shallow history's record without running the
/// restored state's initial actions; SCXML enters the restored state by
/// default and runs them. The finder asks nothing of whether the sibling
/// is ever recorded and the history state ever entered with that record,
/// so it is wider than the runs that differ.
///
/// Bound: one visit per state, and for each shallow history state one per
/// sibling.
pub(super) fn restored_initial(states: &[State]) -> Option<(&State, &State)> {
    let mut stack: Vec<&State> = states.iter().rev().collect();
    while let Some(parent) = stack.pop() {
        let shallow = parent
            .children
            .iter()
            .find(|c| c.kind == StateKind::History(HistoryKind::Shallow));
        if let Some(history) = shallow
            && let Some(restored) = parent.children.iter().find(|c| initial_content(c))
        {
            return Some((history, restored));
        }
        stack.extend(parent.children.iter().rev());
    }
    None
}

#[cfg(test)]
mod tests {
    use super::region_initial;
    use crate::model::action::Action;
    use crate::model::state::State;
    use crate::model::transition::Transition;
    use crate::xstate::export::counted;

    /// A parallel state of `k` regions, each a compound state whose initial
    /// holds an action, and a state before it with a row that targets the
    /// leaf of every region.
    fn every_region_targeted(k: usize) -> Vec<State> {
        let regions = (0..k)
            .map(|i| {
                let mut r = State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![State::atomic(format!("r{i}a"))],
                );
                r.initial_actions = vec![Action::log(Some("x".into()), None)];
                r
            })
            .collect();
        let mut row = Transition::new("go", "r0a");
        row.targets = (0..k).map(|i| format!("r{i}a").into()).collect();
        let mut s = State::atomic("s");
        s.transitions.push(row);
        vec![s, State::parallel("p", regions)]
    }

    #[test]
    fn the_region_initial_finder_is_linear_in_the_targets_and_regions() {
        // Every region holds a target, so no region is found. Each target's
        // walk marks its region of `p` once, and `p`'s regions are each
        // read once, where a test of each region against every target, for
        // each target, is cubic.
        let [small, large] = [100_u64, 200].map(|k| {
            let states = every_region_targeted(k as usize);
            let (found, steps) = counted(|| region_initial(&states).map(|r| r.id.clone()));
            assert_eq!(found, None);
            assert!(steps >= k, "{steps} steps for {k} regions");
            steps
        });
        println!("steps: {small} at 100 regions, {large} at 200");
        assert!(large <= 2 * small + 4, "{large} at 200 against {small}");
    }
}
