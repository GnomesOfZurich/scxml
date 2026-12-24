use std::collections::HashSet;

use crate::error::{Result, ScxmlError};
use crate::index::StateIndex;
use crate::model::{State, StateKind, Statechart};

use super::{PreOrder, Sink, Stop};

/// `validate_liveness` takes the chart and nothing more;
/// `validate_liveness_with_index` takes the chart and its index.
///
/// ```rust
/// use scxml::validate::liveness::{validate_liveness, validate_liveness_with_index};
/// use scxml::{State, StateIndex, Statechart};
///
/// let chart = Statechart::new("a", vec![State::final_state("a")]);
/// assert_eq!(validate_liveness(&chart), Ok(()));
/// let index = StateIndex::new(&chart);
/// assert_eq!(validate_liveness_with_index(&chart, &index), Ok(()));
/// ```
mod validate_liveness_takes_the_chart_only {}

/// Perform liveness validation on a structurally-valid statechart.
///
/// Checks, in this order:
/// - Every state that is not a history state is reachable. History states
///   are exempt.
/// - Atomic states that no transition can leave are flagged as deadlocks:
///   a non-final atomic state is flagged when it has no transition of its
///   own or of an ancestor, and no other region of a parallel ancestor holds
///   a transition (see below).
///
/// The reachable set is the least set of states such that:
/// 1. every state the chart's `initial` list names is in it;
/// 2. every target of every transition of a state in it is in it, a history
///    state included;
/// 3. every state of the default entry of every compound state in it is in
///    it (each id of the declared `initial`, otherwise the first child that
///    is not a history state), however that compound state was entered;
/// 4. every child of a parallel state in it that is not a history state is
///    in it;
/// 5. every ancestor of a state in it is in it;
/// 6. for a history state in it, the targets of every transition it has
///    (its default) are in it, or, when it has none, its parent's default
///    entry; when that entry names a history state, the parent's first
///    child that is not a history state takes its place, as `resolve`
///    substitutes it.
///
/// It is sound: no state that a run of the chart enters under the W3C
/// standard's entry and exit rules is reported, whatever the guards and the
/// order of events. By induction on the run, every state of every
/// configuration is in the set: each state the standard's entry procedure
/// adds is a target (2), a history state's default target (6), a restored
/// state (active before, so already in the set), a default descendant of an
/// entered compound or parallel state (3, 4), or an ancestor of an entered
/// state, with the other regions of a parallel one (5, 4).
///
/// It over-approximates in one way: a compound state in the set is taken to
/// make its default entry, and a history state in the set to take its
/// default, in some run, and so is a history child without a transition of
/// a compound state in the set whose default entry names a history state.
/// So a default child that the standard never enters (its parent entered
/// only through deeper targets, or a parallel state whose every entry names
/// a state in each region) is not reported. A child
/// that no transition targets and no default entry names is reported, with
/// every state under it, and so are states that only unreachable states
/// target.
///
/// The deadlock rule is sound too: no state that some run of the chart
/// leaves is reported, whatever the guards and the order of events. A run
/// leaves an atomic state only through a transition whose source is active
/// with it: the state, an ancestor, or a state in another region of a
/// parallel ancestor (a transition taken there whose domain lies above that
/// parallel state exits every region of it). A state is reported only when
/// none of these has a transition, history states' defaults aside. It
/// over-approximates the transitions that can leave: any transition of the
/// state or an ancestor, and any transition of a state in another region,
/// is taken to leave, whatever its target, guard and event, and whether or
/// not its source is ever active with the state. So a state that no run
/// leaves is not reported when one of these transitions exists, for
/// example a passive region beside a region whose transitions stay inside
/// it.
///
/// Each state joins the set once and its rules run once, so the search is
/// linear in the number of states plus transitions plus transition targets.
/// The search and the deadlock pass walk the chart with stacks of their
/// own, at every depth.
///
/// Returns the first error: the first unreachable state in document order,
/// otherwise the first deadlocked one.
///
/// Call [`validate_structure`](super::structural::validate_structure) first.
pub fn validate_liveness(chart: &Statechart) -> Result<()> {
    let mut sink = Sink::first_error();
    let order = PreOrder::new(chart);
    let _ = check_liveness(chart, &order, &mut sink);
    sink.into_result()
}

/// Liveness validation using a pre-built [`StateIndex`]: the checks and the
/// entry rules of [`validate_liveness`], with the reachability search over
/// the index's states. An index from [`StateIndex::new`] holds every state
/// of the chart at every depth, so the search follows the whole chart, as
/// that of [`validate_liveness`] does. This function checks no depth.
pub fn validate_liveness_with_index(chart: &Statechart, index: &StateIndex<'_>) -> Result<()> {
    let mut sink = Sink::first_error();
    let order = PreOrder::new(chart);
    let tree = Indexed(index);
    let _ = check_reachability(chart, &tree, &order, true, &mut sink)
        .and_then(|()| check_deadlocks(&order, &mut sink));
    sink.into_result()
}

/// Every unreachable state of `chart`, by the rules of
/// [`validate_liveness`], in document order and up to the cap of a list.
pub(crate) fn unreachable_states(chart: &Statechart) -> Vec<ScxmlError> {
    let mut sink = Sink::collect();
    let order = PreOrder::new(chart);
    let _ = check_reachability(chart, &order, &order, false, &mut sink);
    sink.into_list()
}

/// The liveness rules, written once for both sinks: every unreachable state
/// in document order, then every deadlocked state in document order.
pub(crate) fn check_liveness(
    chart: &Statechart,
    order: &PreOrder<'_>,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    check_reachability(chart, order, order, false, sink)?;
    check_deadlocks(order, sink)
}

/// Count every loop of the reachability search in unit tests; nothing
/// outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_step() {}

/// Count every look-up of an id or of the reached set in unit tests;
/// nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_lookup() {}

#[cfg(test)]
use tests::{note_lookup, note_step};

/// What the search reads of the chart: a state found by its id, held as a
/// position the search follows without a further look-up, the state at a
/// position and the position of its parent, and the set of the states
/// reached.
trait Tree<'a> {
    /// A state as the search holds it.
    type At: Copy;
    /// The set of the states reached.
    type Reached;
    /// The first state with the id `id`.
    fn find(&self, id: &str) -> Option<Self::At>;
    /// The state at `at`.
    fn state(&self, at: Self::At) -> Option<&'a State>;
    /// The parent of the state at `at`, as [`find`](Self::find) finds it by
    /// its id.
    fn parent(&self, at: Self::At) -> Option<Self::At>;
    /// An empty set for a chart of `states` states.
    fn none_reached(&self, states: usize) -> Self::Reached;
    /// Adds the state at `at` to `reached`; whether it was not in it.
    fn reach(&self, reached: &mut Self::Reached, at: Self::At) -> bool;
    /// Whether the state at position `i` of `order` is in `reached` by its
    /// id, as the first state with that id.
    fn was_reached(&self, reached: &Self::Reached, order: &PreOrder<'a>, i: usize) -> bool;
}

/// The chart's own pre-order: a state is held as the position of the first
/// state with its id, and the set is one flag per position, so the search
/// looks up an id once per target, entry and parent it follows.
impl<'a> Tree<'a> for PreOrder<'a> {
    type At = usize;
    type Reached = Vec<bool>;

    fn find(&self, id: &str) -> Option<usize> {
        note_lookup();
        self.first_index(id)
    }

    fn state(&self, at: usize) -> Option<&'a State> {
        self.nodes.get(at).map(|node| node.state)
    }

    fn parent(&self, at: usize) -> Option<usize> {
        let parent = self.nodes.get(at)?.parent?;
        // A parent whose id an earlier state repeats stands for that
        // earlier state, as its id finds it.
        self.find(&self.nodes.get(parent)?.state.id)
    }

    fn none_reached(&self, states: usize) -> Vec<bool> {
        vec![false; states]
    }

    fn reach(&self, reached: &mut Vec<bool>, at: usize) -> bool {
        match reached.get_mut(at) {
            Some(flag) => !std::mem::replace(flag, true),
            None => false,
        }
    }

    fn was_reached(&self, reached: &Vec<bool>, order: &PreOrder<'a>, i: usize) -> bool {
        // Only first positions are reached, so a state that is not
        // reached at its own position is looked up by its id, which finds
        // an earlier state when the id repeats.
        reached.get(i).copied().unwrap_or(false)
            || order
                .nodes
                .get(i)
                .and_then(|node| self.find(&node.state.id))
                .is_some_and(|first| reached.get(first).copied().unwrap_or(false))
    }
}

/// A [`StateIndex`] read as the search reads a chart: a state is held by
/// reference and the set holds ids.
struct Indexed<'i, 'a>(&'i StateIndex<'a>);

impl<'a> Tree<'a> for Indexed<'_, 'a> {
    type At = &'a State;
    type Reached = HashSet<&'a str>;

    fn find(&self, id: &str) -> Option<&'a State> {
        note_lookup();
        self.0.get(id)
    }

    fn state(&self, at: &'a State) -> Option<&'a State> {
        Some(at)
    }

    fn parent(&self, at: &'a State) -> Option<&'a State> {
        note_lookup();
        let parent = self.0.parent(&at.id)?;
        self.find(parent)
    }

    fn none_reached(&self, states: usize) -> HashSet<&'a str> {
        HashSet::with_capacity(states)
    }

    fn reach(&self, reached: &mut HashSet<&'a str>, at: &'a State) -> bool {
        note_lookup();
        reached.insert(at.id.as_str())
    }

    fn was_reached(&self, reached: &HashSet<&'a str>, order: &PreOrder<'a>, i: usize) -> bool {
        note_lookup();
        order
            .nodes
            .get(i)
            .is_some_and(|node| reached.contains(node.state.id.as_str()))
    }
}

/// Add the state at `at` to the reachable set, once.
fn join<'a, T: Tree<'a>>(tree: &T, at: T::At, reached: &mut T::Reached, queue: &mut Vec<T::At>) {
    note_step();
    if tree.reach(reached, at) {
        queue.push(at);
    }
}

/// Add the state named `id` to the reachable set, once. Unknown ids are
/// left out: structural validation reports them.
fn join_id<'a, T: Tree<'a>>(tree: &T, id: &str, reached: &mut T::Reached, queue: &mut Vec<T::At>) {
    match tree.find(id) {
        Some(at) => join(tree, at, reached, queue),
        None => note_step(),
    }
}

/// The reachability search: the least set of [`validate_liveness`], then one
/// error per unreachable state that is not a history state, in document
/// order. With `guard`, a chart with a state the tree does not hold gets no
/// report, since the search could not follow it.
fn check_reachability<'a, T: Tree<'a>>(
    chart: &'a Statechart,
    tree: &T,
    order: &PreOrder<'a>,
    guard: bool,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    let mut reached = tree.none_reached(order.nodes.len());
    let mut queue: Vec<T::At> = Vec::new();
    // Rule 1.
    for id in crate::resolve::chart_default_entry(chart) {
        join_id(tree, id.as_str(), &mut reached, &mut queue);
    }

    while let Some(at) = queue.pop() {
        note_step();
        let Some(state) = tree.state(at) else {
            continue;
        };
        // Rules 2 and 6: the targets of every transition, a history state's
        // default included.
        for t in &state.transitions {
            note_step();
            for target in &t.targets {
                join_id(tree, target.as_str(), &mut reached, &mut queue);
            }
        }
        match state.kind {
            // Rule 3, and rule 6 for the history children of the state
            // that write no transition.
            StateKind::Compound => {
                let mut names_history = false;
                for entry in crate::resolve::default_entry(state) {
                    match tree.find(entry.as_str()) {
                        Some(entered) => {
                            names_history |= tree
                                .state(entered)
                                .is_some_and(|s| matches!(s.kind, StateKind::History(_)));
                            join(tree, entered, &mut reached, &mut queue);
                        }
                        None => note_step(),
                    }
                }
                // A history child that writes no transition takes this
                // default entry, and when it names a history state, the
                // first child that is not a history state in its place.
                // Joined here once, for every such history child.
                if names_history {
                    let mut bare = false;
                    let mut first_plain = None;
                    for child in &state.children {
                        note_step();
                        if matches!(child.kind, StateKind::History(_)) {
                            bare |= child.transitions.is_empty();
                        } else if first_plain.is_none() {
                            first_plain = Some(child.id.as_str());
                        }
                    }
                    if bare && let Some(child) = first_plain {
                        join_id(tree, child, &mut reached, &mut queue);
                    }
                }
            }
            // Rule 4.
            StateKind::Parallel => {
                for child in &state.children {
                    if !matches!(child.kind, StateKind::History(_)) {
                        join_id(tree, child.id.as_str(), &mut reached, &mut queue);
                    }
                }
            }
            // Rule 6 for a history state without a default needs no step of
            // its own: its parent joins by rule 5 and makes its default entry,
            // or the substitution in it, by rule 3, once.
            _ => {}
        }
        // Rule 5.
        if let Some(parent) = tree.parent(at) {
            join(tree, parent, &mut reached, &mut queue);
        }
    }

    if guard
        && order
            .nodes
            .iter()
            .any(|node| tree.find(&node.state.id).is_none())
    {
        return Ok(());
    }

    for (i, node) in order.nodes.iter().enumerate() {
        // History states are exempt from the report.
        if matches!(node.state.kind, StateKind::History(_)) {
            continue;
        }
        if !tree.was_reached(&reached, order, i) {
            sink.at(Some(i));
            sink.push(ScxmlError::Unreachable(node.state.id.to_string()))?;
        }
    }

    Ok(())
}

/// Deadlocks: an atomic state without a transition of its own or of an
/// ancestor, none in another region of a parallel ancestor. In W3C SCXML
/// the transitions of a compound or parallel state are inherited by all its
/// descendants, and a transition taken in one region of a parallel state
/// can exit the others. One walk from the leaves counts the transitions of
/// each subtree, history states' defaults left out; one walk in pre-order
/// then marks each state with whether a transition above it or beside it
/// can leave it, from its parent's mark: the parent has transitions, or it
/// is a parallel state whose subtree holds more transitions than the
/// state's own.
fn check_deadlocks(order: &PreOrder<'_>, sink: &mut Sink) -> std::result::Result<(), Stop> {
    let nodes = &order.nodes;
    let mut below: Vec<usize> = nodes
        .iter()
        .map(|n| match n.state.kind {
            StateKind::History(_) => 0,
            _ => n.state.transitions.len(),
        })
        .collect();
    for (i, node) in nodes.iter().enumerate().rev() {
        let here = below.get(i).copied().unwrap_or(0);
        if let Some(count) = node.parent.and_then(|parent| below.get_mut(parent)) {
            *count = count.saturating_add(here);
        }
    }
    let mut inherited: Vec<bool> = Vec::with_capacity(nodes.len());
    for (i, node) in nodes.iter().enumerate() {
        let from_above = node.parent.is_some_and(|parent| {
            inherited.get(parent).copied().unwrap_or(false)
                || nodes.get(parent).is_some_and(|p| {
                    !p.state.transitions.is_empty()
                        || (p.state.kind == StateKind::Parallel && below.get(parent) > below.get(i))
                })
        });
        inherited.push(from_above);
        if node.state.kind == StateKind::Atomic && node.state.transitions.is_empty() && !from_above
        {
            sink.at(Some(i));
            sink.push(ScxmlError::Deadlock(node.state.id.to_string()))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::model::{State, Transition};

    thread_local! {
        /// Loops of the reachability search made on this thread.
        /// Thread-local, since the unit tests of one binary run in parallel.
        static STEPS: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn note_step() {
        STEPS.with(|v| v.set(v.get() + 1));
    }

    thread_local! {
        /// Look-ups of an id, or of a set keyed by id, made by the search on
        /// this thread.
        static LOOKUPS: Cell<u64> = const { Cell::new(0) };
    }

    pub(super) fn note_lookup() {
        LOOKUPS.with(|v| v.set(v.get() + 1));
    }

    /// The look-ups the liveness checks make on `chart`, which must pass
    /// them.
    fn lookups(chart: &Statechart) -> u64 {
        LOOKUPS.with(|v| v.set(0));
        assert_eq!(validate_liveness(chart), Ok(()));
        LOOKUPS.with(Cell::get)
    }

    /// A chain of `n` states in a row, each with a transition to the next,
    /// the last one final, inside a compound state when `nested`.
    fn chain(n: usize, nested: bool) -> Statechart {
        let mut states: Vec<State> = (0..n - 1)
            .map(|i| {
                let mut s = State::atomic(format!("s{i}"));
                s.transitions
                    .push(Transition::new("next", format!("s{}", i + 1)));
                s
            })
            .collect();
        states.push(State::final_state(format!("s{}", n - 1)));
        if nested {
            states = vec![State::compound("outer", "s0", states)];
        }
        let initial = states[0].id.clone();
        Statechart::new(initial, states)
    }

    /// The search holds the states it reached by position: it looks up the
    /// id of each target and each entry once, and the id of a parent once,
    /// and reads no id to report a state it reached.
    #[test]
    fn the_search_looks_up_each_id_it_follows_once() {
        for n in [50, 500] {
            // Each state: its target's id, and nothing more at the top level.
            let flat = lookups(&chain(n, false));
            assert!(flat <= n as u64 + 1, "{flat} look-ups for a chain of {n}");
            // Inside a compound state, each state's parent as well.
            let nested = lookups(&chain(n, true));
            assert!(
                nested <= 2 * n as u64 + 2,
                "{nested} look-ups for a nested chain of {n}"
            );
        }
    }

    #[test]
    fn liveness_keeps_no_call_depth() {
        let errors = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut inner = State::atomic("leaf");
                inner.transitions.push(Transition::new("go", "done"));
                for i in (0..10_000).rev() {
                    let initial = inner.id.clone();
                    inner = State::compound(format!("n{i}"), initial, vec![inner]);
                }
                let chart = Statechart::new("n0", vec![inner, State::final_state("done")]);
                crate::validate::validate_all(&chart)
            })
            .expect("a thread")
            .join()
            .expect("validation returns on a 256 KiB stack");
        assert_eq!(
            errors,
            [ScxmlError::DepthLimitExceeded {
                state: format!("n{}", crate::DEFAULT_MAX_DEPTH + 1),
                limit: crate::DEFAULT_MAX_DEPTH,
            }]
        );
    }

    /// Two chains of states nested 64 deep, every eighth level a parallel
    /// state with a second region and every eighth level, offset by four, a
    /// compound state with a deep history state; `leaves` atomic states
    /// under each chain, each with a transition naming two targets and one
    /// naming a history state.
    fn chart_at_depth(leaves: usize) -> Statechart {
        const DEPTH: usize = crate::DEFAULT_MAX_DEPTH;
        let leaf = |side: &str, i: usize| format!("{side}_leaf{i}");
        let chain = |side: &str, other: &str| {
            let leaves: Vec<State> = (0..leaves)
                .map(|i| {
                    let mut s = State::atomic(leaf(side, i));
                    let next = if side == "a" { i } else { (i + 1) % leaves };
                    let mut go = Transition::new("go", leaf(other, next));
                    go.targets.push(format!("{other}_side0").into());
                    s.transitions.push(go);
                    s.transitions
                        .push(Transition::new("back", format!("{side}_h4")));
                    s
                })
                .collect();
            let mut inner = State::compound(format!("{side}_{}", DEPTH - 1), "", leaves);
            inner.initial.clear();
            for level in (0..DEPTH - 1).rev() {
                let id = format!("{side}_{level}");
                inner = if level % 8 == 0 {
                    let mut region = State::atomic(format!("{side}_side{level}"));
                    region
                        .transitions
                        .push(Transition::new("go", leaf(other, 0)));
                    State::parallel(id, vec![inner, region])
                } else {
                    let mut children = vec![inner];
                    if level % 8 == 4 {
                        let mut h = State::history(
                            format!("{side}_h{level}"),
                            crate::model::HistoryKind::Deep,
                        );
                        h.transitions.push(Transition::eventless(leaf(side, 0)));
                        children.push(h);
                    }
                    let mut c = State::compound(id, "", children);
                    c.initial.clear();
                    c
                };
            }
            inner
        };
        Statechart::new("a_0", vec![chain("a", "b"), chain("b", "a")])
    }

    /// A compound state with `n` history states without a default before
    /// its one plain child, all of them targeted by one transition.
    fn chart_with_histories(n: usize) -> Statechart {
        let mut go = Transition::new("go", "h0");
        go.targets = (0..n).map(|i| format!("h{i}").into()).collect();
        let mut a = State::atomic("a");
        a.transitions.push(go);
        let mut children: Vec<State> = (0..n)
            .map(|i| State::history(format!("h{i}"), crate::model::HistoryKind::Shallow))
            .collect();
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("back", "a"));
        children.push(x);
        let mut p = State::compound("p", "", children);
        p.initial.clear();
        Statechart::new("a", vec![a, p])
    }

    /// A compound state whose initial names the first of its `n` history
    /// states without a default, before its one plain child, which only
    /// their default enters.
    fn chart_with_an_initial_history(n: usize) -> Statechart {
        let children: Vec<State> = (0..n)
            .map(|i| State::history(format!("h{i}"), crate::model::HistoryKind::Shallow))
            .chain(std::iter::once(State::final_state("x")))
            .collect();
        Statechart::new("p", vec![State::compound("p", "h0", children)])
    }

    /// The loops the search makes on `chart` (the steps of the search and
    /// the children the default-entry rule scans), with its states,
    /// transitions and targets.
    fn count(chart: &Statechart) -> (u64, u64, u64) {
        let states = chart.iter_all_states().count() as u64;
        let transitions: u64 = chart
            .iter_all_states()
            .map(|s| s.transitions.len() as u64)
            .sum();
        let targets: u64 = chart
            .iter_all_states()
            .map(|s| {
                s.transitions
                    .iter()
                    .map(|t| t.targets.len() as u64)
                    .sum::<u64>()
            })
            .sum();
        STEPS.with(|v| v.set(0));
        crate::resolve::DEFAULT_SCANS.with(|v| v.set(0));
        assert_eq!(validate_liveness(chart), Ok(()));
        let loops = STEPS.with(Cell::get) + crate::resolve::DEFAULT_SCANS.with(Cell::get);
        (loops, states, transitions + targets)
    }

    /// The count on `full` stays within 5 x states + transitions + targets,
    /// and grows no faster than the chart from `half` to `full`.
    fn assert_linear(what: &str, full: &Statechart, half: &Statechart) {
        let started = std::time::Instant::now();
        let (steps, states, edges) = count(full);
        let elapsed = started.elapsed();
        let (half_steps, half_states, half_edges) = count(half);
        let bound = 5 * states + edges;
        eprintln!(
            "{what}: {states} states, {edges} transitions and targets: {steps} loops (bound {bound}) in {elapsed:?}; \
             {half_states} states, {half_edges} transitions and targets: {half_steps} loops"
        );
        assert_eq!(states, 4096, "{what}");
        assert!(steps <= bound, "{what}: {steps} loops, bound {bound}");
        let ratio = steps as f64 / half_steps as f64;
        let size_ratio = (states + edges) as f64 / (half_states + half_edges) as f64;
        assert!(
            ratio <= size_ratio * 1.05,
            "{what}: loops grew {ratio:.3} times for {size_ratio:.3} times the size"
        );
    }

    /// At the limits (4,096 states, depth 64, two-target transitions and
    /// history states) and at about half the size, and on 4,093 history
    /// states without a default under one compound state: every loop of the
    /// search counted, within a constant times states plus transitions plus
    /// targets, and growing no faster than the chart.
    #[test]
    fn reachability_cost_at_the_limits() {
        const DEPTH: usize = crate::DEFAULT_MAX_DEPTH;
        let spine = DEPTH + DEPTH / 8 + DEPTH / 8;
        assert_linear(
            "depth 64",
            &chart_at_depth((4096 - 2 * spine) / 2),
            &chart_at_depth((2048 - 2 * spine) / 2),
        );
        assert_linear(
            "history states without a default",
            &chart_with_histories(4093),
            &chart_with_histories(2045),
        );
        assert_linear(
            "an initial history state without a default",
            &chart_with_an_initial_history(4094),
            &chart_with_an_initial_history(2046),
        );
    }

    #[test]
    fn an_initial_history_without_a_default_reaches_the_first_plain_child() {
        // `p` enters `h0`, whose default is `p`'s default entry, which names
        // `h0`: so the first child that is not a history state, `x`.
        assert_eq!(validate_liveness(&chart_with_an_initial_history(3)), Ok(()));
        // A written default is taken as written, and with no history child
        // that writes none, nothing is substituted.
        let mut h = State::history("h", crate::model::HistoryKind::Shallow);
        h.transitions.push(Transition::eventless("y"));
        let chart = Statechart::new(
            "p",
            vec![State::compound(
                "p",
                "h",
                vec![h, State::final_state("x"), State::final_state("y")],
            )],
        );
        assert_eq!(
            validate_liveness(&chart),
            Err(ScxmlError::Unreachable("x".into()))
        );
    }

    #[test]
    fn all_reachable() {
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions.push(Transition::new("go", "b"));
                    s
                },
                {
                    let mut s = State::atomic("b");
                    s.transitions.push(Transition::new("done", "end"));
                    s
                },
                State::final_state("end"),
            ],
        );
        assert!(validate_liveness(&chart).is_ok());
    }

    #[test]
    fn unreachable_state() {
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions.push(Transition::new("done", "end"));
                    s
                },
                State::atomic("orphan"), // no transition leads here
                State::final_state("end"),
            ],
        );
        let err = validate_liveness(&chart);
        assert_eq!(err, Err(ScxmlError::Unreachable("orphan".into())));
    }

    #[test]
    fn deadlock_detected() {
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions.push(Transition::new("go", "b"));
                    s
                },
                State::atomic("b"), // reachable but no transitions and not final
            ],
        );
        let err = validate_liveness(&chart).unwrap_err();
        assert!(err.to_string().contains("deadlock") || err.to_string().contains("no outgoing"));
    }

    #[test]
    fn child_with_parent_transition_not_deadlock() {
        // Parent compound state has a transition; children inherit it.
        let chart = Statechart::new(
            "wrapper",
            vec![
                {
                    let mut wrapper = State::compound(
                        "wrapper",
                        "child",
                        vec![
                            State::atomic("child"), // no own transitions
                        ],
                    );
                    wrapper.transitions.push(Transition::new("escape", "done"));
                    wrapper
                },
                State::final_state("done"),
            ],
        );
        // "child" has no transitions but parent "wrapper" does; not a deadlock.
        assert!(validate_liveness(&chart).is_ok());
    }

    #[test]
    fn compound_children_reachable() {
        let chart = Statechart::new(
            "main",
            vec![State::compound(
                "main",
                "child_a",
                vec![
                    {
                        let mut s = State::atomic("child_a");
                        s.transitions.push(Transition::new("next", "child_b"));
                        s
                    },
                    {
                        let mut s = State::atomic("child_b");
                        s.transitions.push(Transition::new("done", "end"));
                        s
                    },
                    State::final_state("end"),
                ],
            )],
        );
        assert!(validate_liveness(&chart).is_ok());
    }
}
