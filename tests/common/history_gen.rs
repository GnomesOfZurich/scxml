//! Small charts full of history states: several on every level, whose
//! defaults name one another and whose rows name mostly history states. What
//! `validate` refuses of the lists is taken out of a chart.

use std::collections::BTreeSet;

use compact_str::CompactString;
use proptest::prelude::*;
use proptest::sample::Index;
use scxml::model::{HistoryKind, State, StateKind, Statechart, Transition, TransitionType};
use scxml::{ScxmlError, validate_all};

/// The targets of a row or a default, each with whether it is drawn among
/// the history states when there are any.
type Names = Vec<(Index, bool)>;

/// A state that is not a history state, with the history states beside its
/// children, each with whether it is deep and its default, and its rows, each
/// with whether it is internal.
#[derive(Debug, Clone)]
struct Node {
    parallel: bool,
    children: Vec<Node>,
    histories: Vec<(bool, Names)>,
    rows: Vec<(Names, bool)>,
}

fn names(most: usize) -> impl Strategy<Value = Names> {
    prop::collection::vec((any::<Index>(), prop::bool::weighted(0.6)), 0..=most)
}

fn node() -> impl Strategy<Value = Node> {
    let rows = || prop::collection::vec((names(3), prop::bool::weighted(0.3)), 0..3);
    let leaf = rows().prop_map(|rows| Node {
        parallel: false,
        children: Vec::new(),
        histories: Vec::new(),
        rows,
    });
    leaf.prop_recursive(4, 16, 3, move |inner| {
        let children = prop::collection::vec(inner, 1..4);
        let histories = prop::collection::vec((any::<bool>(), names(2)), 0..3);
        (any::<bool>(), children, histories, rows()).prop_map(
            |(parallel, children, histories, rows)| Node {
                parallel,
                children,
                histories,
                rows,
            },
        )
    })
}

/// The next id: `letter` and a number.
fn id(letter: char, next: &mut usize) -> String {
    *next += 1;
    format!("{letter}{next}")
}

/// The states of `node`, history states first among the children.
fn state(node: &Node, next: &mut usize) -> State {
    let own = id('s', next);
    let mut children: Vec<State> = Vec::new();
    for (deep, _) in &node.histories {
        let kind = if *deep {
            HistoryKind::Deep
        } else {
            HistoryKind::Shallow
        };
        children.push(State::history(id('h', next), kind));
    }
    children.extend(node.children.iter().map(|c| state(c, next)));
    if node.children.is_empty() {
        State::atomic(own)
    } else if node.parallel {
        State::parallel(own, children)
    } else {
        let first = children[node.histories.len()].id.clone();
        State::compound(own, first, children)
    }
}

pub fn is_history(state: &State) -> bool {
    matches!(state.kind, StateKind::History(_))
}

/// The ids of `states`: those of the history states and those of the others.
#[derive(Clone, Default)]
pub struct Ids {
    pub history: Vec<CompactString>,
    pub other: Vec<CompactString>,
}

impl Ids {
    pub fn of<'s>(states: impl Iterator<Item = &'s State>) -> Self {
        let mut ids = Self::default();
        for s in states {
            let list = if is_history(s) {
                &mut ids.history
            } else {
                &mut ids.other
            };
            list.push(s.id.clone());
        }
        ids
    }

    /// The ids `names` draws.
    fn draw(&self, names: &Names) -> Vec<CompactString> {
        let mut out = Vec::new();
        for (at, history) in names {
            let from = if *history && !self.history.is_empty() {
                &self.history
            } else {
                &self.other
            };
            out.push(at.get(from).clone());
        }
        out
    }
}

/// Write the defaults and rows of `node` into `state`, the rows to states of
/// `all`.
fn fill(node: &Node, state: &mut State, all: &Ids) {
    let inside = Ids::of(state.children.iter().flat_map(State::iter_all));
    let children = Ids::of(state.children.iter());
    let (histories, others) = state.children.split_at_mut(node.histories.len());
    for (h, (deep, default)) in histories.iter_mut().zip(&node.histories) {
        let mut from = if *deep { &inside } else { &children }.clone();
        from.history.retain(|id| *id != h.id);
        if !default.is_empty() {
            let mut row = Transition::eventless("");
            row.targets = from.draw(default);
            h.transitions.push(row);
        }
    }
    for (child, node) in others.iter_mut().zip(&node.children) {
        fill(node, child, all);
    }
    for (targets, internal) in &node.rows {
        let mut row = Transition::new("row", "");
        row.targets = all.draw(targets);
        if *internal {
            row.transition_type = TransitionType::Internal;
        }
        state.transitions.push(row);
    }
}

/// Calls `act` on every state of `states`.
pub fn each(states: &mut [State], act: &mut dyn FnMut(&mut State)) {
    for s in states {
        act(s);
        each(&mut s.children, act);
    }
}

/// The chart of `nodes` and an atomic state `out`, without the rows and the
/// defaults that `validate` refuses.
fn chart(nodes: &[Node]) -> Statechart {
    let mut next = 0;
    let mut states: Vec<State> = nodes.iter().map(|n| state(n, &mut next)).collect();
    states.push(State::atomic("out"));
    let all = Ids::of(states.iter().flat_map(State::iter_all));
    for (state, node) in states.iter_mut().zip(nodes) {
        fill(node, state, &all);
    }
    let mut chart = Statechart::new(states[0].id.clone(), states);
    loop {
        let mut refused: BTreeSet<(String, usize)> = BTreeSet::new();
        for e in validate_all(&chart) {
            match e {
                ScxmlError::IllegalTargetSet {
                    state, transition, ..
                } => refused.insert((state, transition)),
                ScxmlError::HistoryDefaultCycle(history) => refused.insert((history, 0)),
                _ => false,
            };
        }
        if refused.is_empty() {
            return chart;
        }
        each(&mut chart.states, &mut |s| {
            let id = s.id.to_string();
            let mut at = 0..;
            s.transitions
                .retain(|_| !refused.contains(&(id.clone(), at.next().unwrap_or(0))));
        });
    }
}

/// A chart of up to `tops` states and the atomic state `out` beside them.
pub fn arb_history_chart(tops: usize) -> impl Strategy<Value = Statechart> {
    prop::collection::vec(node(), 1..=tops).prop_map(|nodes| chart(&nodes))
}
