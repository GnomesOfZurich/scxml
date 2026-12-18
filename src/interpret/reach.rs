//! Which states a chart can reach: a search over the interpreter's own
//! microstep, with every guard, event and timer free.

use std::borrow::Borrow;
use std::collections::{BTreeSet, HashSet, VecDeque};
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
/// [`Machine::fire`] takes first: no guard or quorum is asked, and nothing
/// settles after it. Every guard, event and timer is free, and every move
/// optional: an eventless transition need not be taken, and a transition
/// that a guard or an earlier row would hold back may be.
///
/// So the answer over-approximates: it may list a state that a run whose
/// moves are forced never enters, for instance a state entered only from a
/// state that an eventless transition with a guard that is never false
/// leaves first. It never leaves out a state that a run enters, since a run's
/// microstep takes conflict-free transitions, each of which the search
/// takes alone, in some order. A move the interpreter refuses, on a chart
/// the full tier of [`ResolvedChart::check`] would refuse, is not taken.
///
/// Each pair is expanded once; the work is the pairs visited times the
/// transitions of their active states, and the pairs are bounded by
/// [`ReachLimits::max_pairs`]. Each pair found is kept once, shared by the
/// set of pairs seen and the queue of pairs to expand, not copied into
/// both, and every move is made by one run kept for the search, which
/// records no microstep. `validate` keeps its own closure, a coarser
/// rule that needs no interpreter.
pub fn reachable<C: Borrow<ResolvedChart>>(
    machine: &Machine<C>,
    limits: &ReachLimits,
) -> Reachability {
    let ir = machine.ir();
    let unasked = Unasked;
    let env = Env::new(&unasked);
    let Ok(start) = machine.first_pair(&env) else {
        return Reachability {
            states: Vec::new(),
            complete: true,
        };
    };
    let mut mover = machine.mover(&env);
    let mut ever: BTreeSet<usize> = start.0.iter().copied().collect();
    let mut seen: HashSet<Rc<Pair>> = HashSet::new();
    let mut queue: VecDeque<Rc<Pair>> = VecDeque::new();
    note_pair();
    let start = Rc::new(start);
    seen.insert(Rc::clone(&start));
    queue.push_back(start);
    let mut complete = true;
    'search: while let Some(pair) = queue.pop_front() {
        note_expansion();
        if machine.halted_pair(&pair.0) {
            continue;
        }
        for &source in &pair.0 {
            let Some(state) = ir.state(StateId::new(u32::try_from(source).unwrap_or(u32::MAX)))
            else {
                continue;
            };
            for &transition in &state.transitions {
                if ir
                    .transition(transition)
                    .is_none_or(|row| row.targets.is_empty())
                {
                    continue;
                }
                let Ok(next) = mover.move_pair(&pair, transition) else {
                    continue;
                };
                if seen.contains(&next) {
                    continue;
                }
                if seen.len() >= limits.max_pairs() {
                    complete = false;
                    break 'search;
                }
                ever.extend(next.0.iter().copied());
                note_pair();
                let next = Rc::new(next);
                seen.insert(Rc::clone(&next));
                queue.push_back(next);
            }
        }
    }
    Reachability {
        states: ever
            .into_iter()
            .filter(|&s| {
                ir.state(StateId::new(u32::try_from(s).unwrap_or(u32::MAX)))
                    .is_some_and(|state| !matches!(state.kind, StateKind::History(_)))
            })
            .map(|s| StateId::new(u32::try_from(s).unwrap_or(u32::MAX)))
            .collect(),
        complete,
    }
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
