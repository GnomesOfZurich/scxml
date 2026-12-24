//! Which states a chart can reach: a search over the interpreter's own
//! microstep, with every guard, event and timer free.

use std::borrow::Borrow;
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::rc::Rc;

use super::machine::Pair;
use super::{Env, GuardContext, GuardError, GuardEvaluator, Machine};
use crate::model::StateKind;
use crate::resolve::{GuardId, ResolvedChart, StateId, TransitionId};

/// Bounds on the work of [`reachable`]. Build with `ReachLimits::default()`
/// and the setter.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReachLimits {
    max_pairs: usize,
}

impl ReachLimits {
    /// The default [`max_pairs`](Self::max_pairs).
    pub const DEFAULT_MAX_PAIRS: usize = 20_000;

    /// The most pairs of configuration and history record the search
    /// visits (default: [`DEFAULT_MAX_PAIRS`](Self::DEFAULT_MAX_PAIRS)).
    /// When one more would be visited, the search stops and its answer is
    /// not [`complete`](Reachability::complete).
    pub const fn max_pairs(&self) -> usize {
        self.max_pairs
    }

    /// The same limits with another [`max_pairs`](Self::max_pairs).
    pub const fn with_max_pairs(mut self, value: usize) -> Self {
        self.max_pairs = value;
        self
    }
}

impl Default for ReachLimits {
    fn default() -> Self {
        Self {
            max_pairs: Self::DEFAULT_MAX_PAIRS,
        }
    }
}

/// What [`reachable`] found.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reachability {
    /// The states some visited configuration holds, in document order;
    /// history states, never active, are left out.
    pub states: Vec<StateId>,
    /// Whether the search visited every reachable pair. When false, the
    /// pair limit stopped it, and a state left out of `states` may still be
    /// reachable.
    pub complete: bool,
}

/// An evaluator the search never asks: no guard and no quorum is asked.
struct Unasked;

impl GuardEvaluator for Unasked {
    fn holds(&self, _: GuardId, _: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
        Ok(true)
    }

    fn quorum_met(
        &self,
        _: TransitionId,
        _: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(true)
    }
}

/// The states of `machine`'s chart that a run can enter, by a breadth-first
/// search over pairs of configuration and history record.
///
/// The search starts from the chart's first entry, before any eventless
/// transition. From each pair that is not halted, one move is one
/// transition with a target whose source state is active, taken alone as
/// the interpreter's microstep takes it, the microstep
/// [`Machine::fire`] takes first: no guard or quorum is asked, and no
/// eventless transition and no raised event runs after it. Every guard and
/// quorum may hold or fail, any event or timer may come, and every move is
/// optional: an eventless transition need not be taken, and a transition
/// that a guard or an earlier row would hold back may be.
///
/// So the answer over-approximates: it may list a state that a run whose
/// moves are forced never enters, for instance a state entered only from a
/// state that an eventless transition with a guard that is never false
/// leaves first. It never leaves out a state that a run enters, since a run's
/// microstep takes conflict-free transitions, each of which the search
/// takes alone, in some order. A move the interpreter refuses, as
/// [`StepError::IllegalEntry`](super::StepError::IllegalEntry) on a chart
/// `resolve` accepts, is not taken.
///
/// Each pair is expanded once. The work is the pairs visited times the
/// transitions of their active states, and [`ReachLimits::max_pairs`]
/// bounds the pairs. Each pair found is stored once, shared by the map of
/// pairs seen and the list of pairs in the order found, which is the
/// search's queue. The search makes every move on one run that records no
/// microsteps.
/// [`configuration_graph`] is the same search with its moves kept.
/// `validate` keeps its own closure, a coarser rule that needs no
/// interpreter.
pub fn reachable<C: Borrow<ResolvedChart>>(
    machine: &Machine<C>,
    limits: &ReachLimits,
) -> Reachability {
    let ir = machine.ir();
    let found = search(machine, limits, false);
    let ever: BTreeSet<usize> = found
        .pairs
        .iter()
        .flat_map(|pair| pair.0.iter().copied())
        .collect();
    Reachability {
        states: ever
            .into_iter()
            .map(|s| StateId::new(u32::try_from(s).unwrap_or(u32::MAX)))
            .filter(|&s| {
                ir.state(s)
                    .is_some_and(|state| !matches!(state.kind, StateKind::History(_)))
            })
            .collect(),
        complete: found.complete,
    }
}

/// The graph of the configurations [`reachable`]'s search visits: one node
/// per pair of active states and history record, one edge per move,
/// labelled by its transition.
///
/// The search is `reachable`'s, with the same bound and
/// over-approximation. Every guard and quorum may hold or fail, and any
/// event or timer may come. A move is one transition with a target, taken
/// alone from a node that is not halted, with no eventless transition and
/// no raised event run after it. A move to a node already found is
/// an edge, so a cycle of the chart is a cycle of the graph. A targetless
/// transition is an edge from its node to itself. Node 0 is the chart's
/// first entry, before any eventless transition.
///
/// When the graph is [complete](ConfigurationGraph::is_complete), every
/// configuration and history record a run reaches between microsteps is a
/// node, and every microstep is a path with one edge per transition taken.
/// The path takes the microstep's targetless transitions first, at the node
/// before it, since another transition of the microstep may exit their
/// source state. It takes the others in the order the microstep took them.
/// So every run's trace, with each microstep's targetless transitions moved
/// first, is a path from node 0, and a protocol whose projection admits
/// every path admits every run in that order. Not every path is a run: a
/// guard, row priority or an eventless transition can rule one out. When
/// the bound stopped the search, the graph is the part found, and a run may
/// leave it.
///
/// The graph holds at most [`ReachLimits::max_pairs`] nodes, and at most
/// one edge per node and transition of its active states.
pub fn configuration_graph<C: Borrow<ResolvedChart>>(
    machine: &Machine<C>,
    limits: &ReachLimits,
) -> ConfigurationGraph {
    let found = search(machine, limits, true);
    let at = |s: &usize| StateId::new(u32::try_from(*s).unwrap_or(u32::MAX));
    let nodes = found
        .pairs
        .iter()
        .map(|pair| ConfigurationNode {
            active: pair.0.iter().map(at).collect(),
            history: pair
                .1
                .iter()
                .map(|(h, record)| (at(h), record.iter().map(at).collect()))
                .collect(),
            halted: machine.halted_pair(&pair.0),
        })
        .collect();
    ConfigurationGraph {
        nodes,
        edges: found.edges,
        complete: found.complete,
    }
}

/// The graph [`configuration_graph`] builds. Nodes are numbered from 0 in
/// the order the breadth-first search found them; node 0 is the chart's
/// first entry. Edges are ordered by the node they leave. The edges out of
/// one node are ordered by the active state that defines the transition, in
/// document order, then by the order the state writes its transitions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConfigurationGraph {
    nodes: Vec<ConfigurationNode>,
    edges: Vec<ConfigurationEdge>,
    complete: bool,
}

impl ConfigurationGraph {
    /// The nodes, numbered by their position here.
    pub fn nodes(&self) -> &[ConfigurationNode] {
        &self.nodes
    }

    /// Every edge, ordered by the node it leaves.
    pub fn edges(&self) -> &[ConfigurationEdge] {
        &self.edges
    }

    /// The edges out of `node`, in the order of [`edges`](Self::edges), found
    /// by a binary search. Empty for a halted node, a node with no move, a
    /// node found but not expanded when the graph is not
    /// [complete](Self::is_complete), and a number past the last node.
    pub fn outgoing(&self, node: usize) -> &[ConfigurationEdge] {
        let start = self.edges.partition_point(|e| e.from < node);
        let end = self.edges.partition_point(|e| e.from <= node);
        &self.edges[start..end]
    }

    /// Whether the search visited every reachable pair, as
    /// [`Reachability::complete`] says. When false, the pair limit stopped
    /// the search, and a run may reach a configuration the graph lacks.
    pub fn is_complete(&self) -> bool {
        self.complete
    }
}

/// A node of a [`ConfigurationGraph`]: a configuration and its history
/// record, by position.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ConfigurationNode {
    active: Vec<StateId>,
    history: BTreeMap<StateId, Vec<StateId>>,
    halted: bool,
}

impl ConfigurationNode {
    /// The active states, in document order. A history state is never
    /// active.
    pub fn active(&self) -> &[StateId] {
        &self.active
    }

    /// The record of each history state that has one: the states it
    /// restores, in document order, as [`Configuration::history`] holds
    /// them by id.
    ///
    /// [`Configuration::history`]: super::Configuration::history
    pub fn history(&self) -> &BTreeMap<StateId, Vec<StateId>> {
        &self.history
    }

    /// Whether the configuration is halted: it holds an active top-level
    /// final state, takes no event, and has no edge out of it.
    pub fn is_halted(&self) -> bool {
        self.halted
    }
}

/// An edge of a [`ConfigurationGraph`]: one transition taken alone from a
/// node, and the node it leads to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ConfigurationEdge {
    from: usize,
    to: usize,
    transition: TransitionId,
}

impl ConfigurationEdge {
    /// The node the edge leaves.
    pub fn from(&self) -> usize {
        self.from
    }

    /// The node the edge leads to: `from` itself for a targetless
    /// transition and for a move back to the same configuration and record.
    pub fn to(&self) -> usize {
        self.to
    }

    /// The transition taken. Its descriptors name the events that take it,
    /// and are empty for an eventless one.
    pub fn transition(&self) -> TransitionId {
        self.transition
    }
}

/// What the search found: the pairs in the order found and, when kept, the
/// moves between them.
struct Found {
    pairs: Vec<Rc<Pair>>,
    edges: Vec<ConfigurationEdge>,
    complete: bool,
}

/// The breadth-first search of [`reachable`] and [`configuration_graph`].
/// Each pair is stored once, shared by the map of pairs seen and the list
/// in the order found, which is the queue. The moves are kept when
/// `keep_edges` holds.
fn search<C: Borrow<ResolvedChart>>(
    machine: &Machine<C>,
    limits: &ReachLimits,
    keep_edges: bool,
) -> Found {
    let ir = machine.ir();
    let unasked = Unasked;
    let env = Env::new(&unasked);
    let mut found = Found {
        pairs: Vec::new(),
        edges: Vec::new(),
        complete: true,
    };
    let Ok(start) = machine.first_pair(&env) else {
        return found;
    };
    let mut mover = machine.mover(&env);
    let mut seen: HashMap<Rc<Pair>, usize> = HashMap::new();
    note_pair();
    let start = Rc::new(start);
    seen.insert(Rc::clone(&start), 0);
    found.pairs.push(start);
    let mut from = 0;
    'search: while let Some(pair) = found.pairs.get(from).map(Rc::clone) {
        note_expansion();
        if !machine.halted_pair(&pair.0) {
            for &source in &pair.0 {
                let Some(state) = ir.state(StateId::new(u32::try_from(source).unwrap_or(u32::MAX)))
                else {
                    continue;
                };
                for &transition in &state.transitions {
                    let Some(row) = ir.transition(transition) else {
                        continue;
                    };
                    if row.targets.is_empty() {
                        if keep_edges {
                            found.edges.push(ConfigurationEdge {
                                from,
                                to: from,
                                transition,
                            });
                        }
                        continue;
                    }
                    let Ok(next) = mover.move_pair(&pair, transition) else {
                        continue;
                    };
                    let to = match seen.get(&next) {
                        Some(&to) => to,
                        None if seen.len() >= limits.max_pairs() => {
                            found.complete = false;
                            break 'search;
                        }
                        None => {
                            let to = found.pairs.len();
                            note_pair();
                            let next = Rc::new(next);
                            seen.insert(Rc::clone(&next), to);
                            found.pairs.push(next);
                            to
                        }
                    };
                    if keep_edges {
                        found.edges.push(ConfigurationEdge {
                            from,
                            to,
                            transition,
                        });
                    }
                }
            }
        }
        from += 1;
    }
    found
}

/// Count the pairs the search visits and expands in unit tests; nothing
/// outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_expansion() {}

#[cfg(not(test))]
#[inline(always)]
fn note_pair() {}

#[cfg(test)]
thread_local! {
    /// Pairs expanded by the searches on this thread.
    static EXPANSIONS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Pairs visited by the searches on this thread.
    static PAIRS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_expansion() {
    EXPANSIONS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
fn note_pair() {
    PAIRS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use super::{EXPANSIONS, PAIRS, ReachLimits, reachable};
    use crate::interpret::Machine;
    use crate::model::{HistoryKind, State, Statechart, Transition};
    use crate::resolve::resolve;

    /// A parallel state of `n` regions of two states each, each region
    /// moving between its states, beside a compound state with a deep
    /// history that a row leaves and re-enters: 2^n configurations and their
    /// records.
    fn chart(n: usize) -> crate::resolve::ResolvedChart {
        let regions = (0..n)
            .map(|i| {
                let mut a = State::atomic(format!("r{i}a"));
                a.transitions.push(Transition::new("go", format!("r{i}b")));
                let mut b = State::atomic(format!("r{i}b"));
                b.transitions
                    .push(Transition::new("back", format!("r{i}a")));
                State::compound(format!("r{i}"), format!("r{i}a"), vec![a, b])
            })
            .collect();
        let mut w = State::compound(
            "w",
            "q",
            vec![
                State::history("hw", HistoryKind::Deep),
                State::parallel("q", regions),
            ],
        );
        w.transitions.push(Transition::new("out", "x"));
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("in", "hw"));
        resolve(&Statechart::new("w", vec![w, x])).expect("resolves")
    }

    #[test]
    fn each_pair_is_expanded_once() {
        let ir = chart(3);
        let machine = Machine::try_new(&ir).expect("admitted");
        EXPANSIONS.with(|v| v.set(0));
        PAIRS.with(|v| v.set(0));
        let found = reachable(&machine, &ReachLimits::default());
        let (expanded, visited) = (
            EXPANSIONS.with(std::cell::Cell::get),
            PAIRS.with(std::cell::Cell::get),
        );
        eprintln!("{visited} pairs visited, {expanded} expanded");
        assert!(found.complete);
        assert_eq!(expanded, visited);
        assert!(visited >= 16, "{visited} pairs");
        assert_eq!(found.states.len(), ir.states.len() - 1);
    }
}
