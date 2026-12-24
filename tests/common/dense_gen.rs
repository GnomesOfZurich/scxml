//! Small charts dense with history states, for the rules on target lists that name them.
//!
//! The charts `chart_gen` draws seldom hold a list whose legality depends on what a run recorded.
//! These hold little else: up to two history states in a state with children, rows that name
//! history states of the states around them, and defaults and initial lists that name states
//! further down. `history_gen` draws charts as full of history states; these keep the rows
//! `resolve` refuses, for the model to judge, and aim at the rows it accepts and a run may refuse.
//! Those name a history state of a parallel state around their source beside a target near the
//! source: the parallel state stays active, so its history state holds nothing yet, and its
//! default leads, by a history state of a state around the source, above or beside what the other
//! target stands for.

use proptest::prelude::*;
use proptest::sample::Index;
use scxml::model::{HistoryKind, State, StateKind, Statechart, Transition, TransitionType};
use scxml::resolve;

/// Draws below a bound, from a list the test's generator gave, round and round.
struct Draws<'a> {
    picks: &'a [Index],
    at: usize,
}

impl Draws<'_> {
    fn below(&mut self, n: usize) -> usize {
        let pick = self.picks[self.at % self.picks.len()];
        self.at += 1;
        pick.index(n)
    }

    fn one_in(&mut self, n: usize) -> bool {
        self.below(n) == 0
    }

    fn of<'t>(&mut self, ids: &'t [String]) -> &'t str {
        &ids[self.below(ids.len())]
    }
}

/// A chart `resolve` accepts, and rows it refuses in it: the path of the state that would hold
/// the row, and the row.
#[derive(Debug, Clone)]
pub struct Dense {
    pub chart: Statechart,
    pub refused: Vec<(Vec<usize>, Transition)>,
}

/// The state at `path`, by child positions from the top.
pub fn at<'c>(chart: &'c mut Statechart, path: &[usize]) -> &'c mut State {
    let (first, rest) = path.split_first().expect("a path names a state");
    rest.iter()
        .fold(&mut chart.states[*first], |s, i| &mut s.children[*i])
}

fn is_history(state: &State) -> bool {
    matches!(state.kind, StateKind::History(_))
}

/// A state with at most `depth` levels below it, and at least one when it is the chart's first.
/// With `spine`, it has a history state, and its first child that is none has `spine - 1`: the
/// first of three is parallel and the second compound, the nesting the aimed rows need, and a run
/// starts in them unless an initial list leads elsewhere.
fn state(d: &mut Draws<'_>, next: &mut usize, depth: usize, spine: usize) -> State {
    let first = *next == 0;
    let mut id = |prefix: &str| {
        *next += 1;
        format!("{prefix}{}", *next - 1)
    };
    let own = id("s");
    if depth == 0 || !first && spine == 0 && (*next > 10 || d.one_in(3)) {
        return State::atomic(own);
    }
    let mut children = Vec::new();
    for _ in 0..[0, 1, 1, 1, 2][d.below(5)].max(spine.min(1)) {
        *next += 1;
        let kind = if spine == 3 || d.one_in(2) {
            HistoryKind::Deep
        } else {
            HistoryKind::Shallow
        };
        children.push(State::history(format!("h{}", *next - 1), kind));
    }
    children.push(state(d, next, depth - 1, spine.saturating_sub(1)));
    for _ in 0..d.below(3) {
        children.push(state(d, next, depth - 1, 0));
    }
    let parallel = d.one_in(2);
    if spine == 3 || spine != 2 && parallel {
        State::parallel(own, children)
    } else {
        // No initial list: the state enters its first child until `write` gives it one.
        let mut compound = State::compound(own, "", children);
        compound.initial.clear();
        compound
    }
}

/// The ids of a chart: of all its states, of its history states, and of the others.
#[derive(Clone, Copy)]
struct Ids<'a> {
    all: &'a [String],
    history: &'a [String],
    real: &'a [String],
}

/// What lies around a source: the history states of the states it lies in, or is, and each
/// history state of a parallel state around it with each history state its default names.
#[derive(Clone, Default)]
struct Near {
    histories: Vec<String>,
    leads: Vec<(String, String)>,
}

impl Near {
    /// The leads that end near the source.
    fn aimed(&self) -> Vec<&(String, String)> {
        let near = |(_, to): &&(String, String)| self.histories.contains(to);
        self.leads.iter().filter(near).collect()
    }
}

/// Writes initial lists, defaults and rows into `state`. Half the targets of a default are drawn
/// among history states. Where a history state of a parallel state is aimed at the source, half
/// the rows name it, and then the source, a state below it or another history state near it. A
/// third of the other rows name one state that is no history state, so that runs get about, and
/// the targets of the rest are drawn as often from the history states near the source as from all
/// history states and from all states.
fn write(d: &mut Draws<'_>, state: &mut State, around: &Near, ids: Ids<'_>) {
    let below: Vec<String> = state.iter_all().skip(1).map(|s| s.id.to_string()).collect();
    let children: Vec<String> = state.children.iter().map(|c| c.id.to_string()).collect();
    if state.kind == StateKind::Compound && !d.one_in(3) {
        for _ in 0..=d.below(2) {
            state.initial.push(d.of(&below).into());
        }
    }
    let mut near = around.clone();
    let own = state.children.iter().filter(|c| is_history(c));
    near.histories.extend(own.map(|c| c.id.to_string()));
    let parallel = state.kind == StateKind::Parallel;
    for child in &mut state.children {
        match child.kind {
            StateKind::History(kind) if !d.one_in(4) => {
                let pool = match kind {
                    HistoryKind::Deep => &below,
                    _ => &children,
                };
                let chained: Vec<String> = pool
                    .iter()
                    .filter(|id| **id != child.id.as_str() && ids.history.contains(id))
                    .cloned()
                    .collect();
                let mut default = Transition::eventless("");
                default.targets.clear();
                for _ in 0..=d.below(2) {
                    let from = if chained.is_empty() || d.one_in(2) {
                        pool
                    } else {
                        &chained
                    };
                    default.targets.push(d.of(from).into());
                }
                if parallel {
                    let named = default
                        .targets
                        .iter()
                        .filter(|t| chained.iter().any(|c| c == *t));
                    near.leads
                        .extend(named.map(|t| (child.id.to_string(), t.to_string())));
                }
                child.transitions = vec![default];
            }
            StateKind::History(_) => {}
            _ => write(d, child, &near, ids),
        }
    }
    let mut close = near.histories.clone();
    close.push(state.id.to_string());
    close.extend(below);
    let aimed = near.aimed();
    for i in 0..d.below(4) {
        let mut row = Transition::new(format!("e{i}"), "");
        row.targets.clear();
        let mut more = d.below(3) + 1;
        if !aimed.is_empty() && d.one_in(2) {
            let (from, to) = aimed[d.below(aimed.len())];
            let mut beside = close.clone();
            beside.retain(|id| id != from && id != to);
            row.targets = vec![from.into(), d.of(&beside).into()];
            more = 0;
        } else if d.one_in(3) {
            row.targets.push(d.of(ids.real).into());
            more = 0;
        }
        for _ in 0..more {
            let target = match d.below(3) {
                0 if !near.histories.is_empty() => d.of(&near.histories),
                1 => d.of(ids.history),
                _ => d.of(ids.all),
            };
            if !row.targets.iter().any(|t| t == target) {
                row.targets.push(target.into());
            }
        }
        if d.one_in(5) {
            row.transition_type = TransitionType::Internal;
        }
        if d.one_in(4) {
            row.guard = Some(format!("g{}", d.below(2)).into());
        }
        state.transitions.push(row);
    }
}

/// The path of each state, in document order.
fn paths(chart: &Statechart) -> Vec<Vec<usize>> {
    fn walk(state: &State, path: &[usize], out: &mut Vec<Vec<usize>>) {
        out.push(path.to_vec());
        for (i, child) in state.children.iter().enumerate() {
            walk(child, &[path, &[i]].concat(), out);
        }
    }
    let mut out = Vec::new();
    for (i, state) in chart.states.iter().enumerate() {
        walk(state, &[i], &mut out);
    }
    out
}

/// The chart drawn, with each list `resolve` refuses taken out again.
fn dense(picks: &[Index]) -> Option<Dense> {
    let mut d = Draws { picks, at: 0 };
    let mut next = 0;
    let spine = if d.one_in(2) { 3 } else { 0 };
    let mut drawn = Statechart::new(
        "",
        vec![
            state(&mut d, &mut next, 3, spine),
            state(&mut d, &mut next, 1, 0),
        ],
    );
    drawn.initial.clear();
    let all: Vec<String> = drawn.iter_all_states().map(|s| s.id.to_string()).collect();
    let (history, real): (Vec<&State>, Vec<&State>) =
        drawn.iter_all_states().partition(|s| is_history(s));
    let [history, real] = [history, real]
        .map(|states| -> Vec<String> { states.iter().map(|s| s.id.to_string()).collect() });
    if history.is_empty() {
        return None;
    }
    let ids = Ids {
        all: &all,
        history: &history,
        real: &real,
    };
    let mut chart = drawn.clone();
    for state in &mut drawn.states {
        write(&mut d, state, &Near::default(), ids);
    }
    let paths = paths(&drawn);
    for path in &paths {
        let state = at(&mut drawn, path);
        if is_history(state) {
            at(&mut chart, path).transitions = state.transitions.clone();
        }
    }
    resolve(&chart).ok()?;
    let mut refused = Vec::new();
    for path in &paths {
        let from = at(&mut drawn, path).clone();
        if is_history(&from) {
            continue;
        }
        at(&mut chart, path).initial = from.initial.clone();
        if resolve(&chart).is_err() {
            at(&mut chart, path).initial.clear();
        }
    }
    // What a history state of a row stands for depends on the initial lists, so they all come first.
    for path in &paths {
        let from = at(&mut drawn, path).clone();
        if is_history(&from) {
            continue;
        }
        for row in from.transitions.clone() {
            at(&mut chart, path).transitions.push(row.clone());
            if resolve(&chart).is_err() {
                at(&mut chart, path).transitions.pop();
                refused.push((path.clone(), row));
            }
        }
    }
    Some(Dense { chart, refused })
}

/// A chart dense with history states and the rows `resolve` refuses in it.
pub fn arb_dense() -> impl Strategy<Value = Dense> {
    proptest::collection::vec(any::<Index>(), 97)
        .prop_filter_map("a chart with a history state", |picks| dense(&picks))
}
