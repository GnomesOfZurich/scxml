//! Two charts `is_equivalent` calls equal behave the same: the interpreter takes the same
//! transitions, exits and enters the same states and runs the same actions in the same order on
//! both. `diff` matches children by id, so a chart and the same chart with its children written
//! in another order may be equal; where that order decides a run, `diff` must report it. The
//! charts here are such pairs: three written out, one for each way the order decides a run that
//! an explicit initial does not settle, and generated ones whose children are shuffled.
#![cfg(all(feature = "interpret", feature = "validate"))]

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "common/reorder.rs"]
mod reorder;

use std::collections::BTreeSet;

use proptest::prelude::*;
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use reorder::reorder_children;
use scxml::diff::{DiffKind, diff, is_equivalent};
use scxml::interpret::{
    Blocked, Configuration, Env, Event, Limits, Machine, StepError, StepResult, guards_by_text,
};
use scxml::model::{Action, HistoryKind, State, StateKind, Statechart, Transition};
use scxml::{ResolvedChart, StateId, TransitionId, resolve};

/// FNV-1a over `seed` and `text`.
fn fnv(seed: u64, text: &str) -> u64 {
    seed.to_le_bytes()
        .into_iter()
        .chain(text.bytes())
        .fold(0xcbf2_9ce4_8422_2325, |h, byte| {
            (h ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
        })
}

fn id_of(ir: &ResolvedChart, s: StateId) -> String {
    ir.states[s.index()].id.to_string()
}

/// A transition as both charts name it: its source and its place among the source's own.
fn row_of(ir: &ResolvedChart, t: TransitionId) -> String {
    let source = ir.transitions[t.index()].source;
    let nth = ir.states[source.index()]
        .transitions
        .iter()
        .position(|&x| x == t);
    format!("{}#{nth:?}", id_of(ir, source))
}

/// What a step did, written with ids in place of the positions a chart gives.
fn written(ir: &ResolvedChart, result: &Result<StepResult, StepError>) -> String {
    let r = match result {
        Ok(r) => r,
        Err(StepError::Livelock { .. }) => return "livelock".to_owned(),
        Err(StepError::IllegalEntry { .. }) => return "illegal entry".to_owned(),
        Err(e) => return format!("refused: {:?}", std::mem::discriminant(e)),
    };
    let ids = |list: &[StateId]| list.iter().map(|&s| id_of(ir, s)).collect::<Vec<_>>();
    let active: BTreeSet<_> = r.configuration.active.iter().collect();
    let history: Vec<_> = r
        .configuration
        .history
        .iter()
        .map(|(h, held)| (h, held.iter().collect::<BTreeSet<_>>()))
        .collect();
    let actions: Vec<_> = r
        .actions
        .iter()
        .map(|a| (a.phase, &a.state, &ir.actions[a.id.index()]))
        .collect();
    let blocked: Vec<_> = r
        .blocked
        .iter()
        .map(|b| match b {
            Blocked::Guard { transition, .. } => ("guard", row_of(ir, *transition)),
            Blocked::Quorum { transition, .. } => ("quorum", row_of(ir, *transition)),
        })
        .collect();
    let microsteps: Vec<_> = r
        .microsteps
        .iter()
        .map(|m| {
            let taken: Vec<_> = m.transitions.iter().map(|&t| row_of(ir, t)).collect();
            (&m.event, taken, ids(&m.exited), ids(&m.entered))
        })
        .collect();
    let halted = r.halted.map(|s| id_of(ir, s));
    format!(
        "{:?} active {active:?} history {history:?} halted {halted:?}\n  blocked {blocked:?}\n  \
         microsteps {microsteps:?}\n  actions {actions:?}",
        r.outcome
    )
}

/// The run of `events` on the chart, each step as [`written`], up to one the interpreter refuses.
/// A guard holds three times in four, as `seed` and its text draw it.
fn run(chart: &Statechart, events: &[&str], seed: u64) -> Vec<String> {
    let ir = resolve(chart).expect("the chart resolves");
    let machine = Machine::try_new(&ir).expect("the machine takes the chart");
    let guards = guards_by_text(
        |text: &str| !fnv(seed, text).is_multiple_of(4),
        |_: u32| true,
    );
    let env = Env::new(&guards).with_limits(Limits::default().with_max_microsteps(32));
    let mut out = Vec::new();
    let mut at: Option<Configuration> = None;
    for event in std::iter::once(None).chain(events.iter().map(Some)) {
        let result = match (&at, event) {
            (Some(cfg), Some(e)) => machine.step(cfg, &Event::new(*e), &env),
            _ => machine.initial(&env),
        };
        out.push(written(&ir, &result));
        match result {
            Ok(r) => at = Some(r.configuration),
            Err(_) => break,
        }
    }
    out
}

/// The two charts differ in the order of some children alone and run apart, so `diff` must report
/// it, at `path`.
fn assert_reported(a: &Statechart, b: &Statechart, events: &[&str], path: &str) {
    assert_ne!(
        run(a, events, 0),
        run(b, events, 0),
        "the runs are the same"
    );
    for (x, y) in [(a, b), (b, a)] {
        let paths: Vec<String> = diff(x, y).iter().map(|d| d.path.to_string()).collect();
        assert_eq!(paths, [path], "the two charts behave differently");
    }
}

fn with_transitions(mut state: State, transitions: Vec<Transition>) -> State {
    state.transitions = transitions;
    state
}

/// A transition without a target that raises `event`.
fn raising(on: &str, event: &str) -> Transition {
    let mut t = Transition::new(on, "");
    t.targets.clear();
    t.actions = vec![Action::raise(event)];
    t
}

/// A history state without a transition takes its parent's default entry, and where the parent's
/// initial names a history state, that is the parent's first child that is none.
#[test]
fn child_order_shows_where_a_history_state_without_a_default_reads_it() {
    let chart = |children: [&str; 2]| {
        let mut all = vec![State::history("h", HistoryKind::Shallow)];
        all.extend(children.map(State::atomic));
        Statechart::new("p", vec![State::compound("p", "h", all)])
    };
    assert_reported(
        &chart(["c1", "c2"]),
        &chart(["c2", "c1"]),
        &[],
        "states.p.children",
    );
    // Without the history state in the initial list, no default reads the order.
    let explicit = |children| {
        let mut chart = chart(children);
        chart.states[0].initial = vec!["c1".into()];
        chart
    };
    assert!(is_equivalent(
        &explicit(["c1", "c2"]),
        &explicit(["c2", "c1"])
    ));
}

/// A transition of `p` and one of a state below it, taken in one microstep, run their content in
/// document order, so it matters which children `p`'s transition stands after.
#[test]
fn child_order_shows_where_a_transition_stands_between_the_children() {
    let chart = |swap: bool| {
        let regions = State::parallel(
            "q",
            vec![
                with_transitions(State::atomic("r1"), vec![raising("e", "inner")]),
                State::atomic("r2"),
            ],
        );
        let mut children = vec![regions, State::atomic("other")];
        if swap {
            children.reverse();
        }
        let outer = raising("e", "outer").with_children_before(1);
        let p = with_transitions(State::compound("p", "q", children), vec![outer]);
        Statechart::new("p", vec![p])
    };
    assert_reported(
        &chart(false),
        &chart(true),
        &["e"],
        "states.p.transitions[0].children_before",
    );
    assert_eq!(
        diff(&chart(false), &chart(true))[0].kind,
        DiffKind::Changed {
            old: "1, before \"other\"".into(),
            new: "1, after \"other\"".into(),
        }
    );
    // Before or after both children, their order decides nothing.
    let outside = |swap, count| {
        let mut chart = chart(swap);
        chart.states[0].transitions[0].children_before = count;
        chart
    };
    for count in [0, 2] {
        assert!(is_equivalent(&outside(false, count), &outside(true, count)));
    }
}

/// Two history states of one parent, entered at once, run the content of their defaults in
/// document order.
#[test]
fn child_order_shows_between_history_states_whose_defaults_run_actions() {
    let chart = |swap: bool| {
        let history = |id: &str, region: &str| {
            let mut default = Transition::eventless(format!("{region}2"));
            default.actions = vec![Action::raise(format!("from.{id}"))];
            with_transitions(State::history(id, HistoryKind::Deep), vec![default])
        };
        let region = |id: &str| {
            let (one, two) = (format!("{id}1"), format!("{id}2"));
            let children = vec![State::atomic(one.clone()), State::atomic(two)];
            State::compound(id, one, children)
        };
        let mut children = vec![history("h1", "a"), history("h2", "b")];
        if swap {
            children.reverse();
        }
        children.extend([region("a"), region("b")]);
        let mut go = Transition::new("go", "h1");
        go.targets.push("h2".into());
        let start = with_transitions(State::atomic("start"), vec![go]);
        Statechart::new("start", vec![start, State::parallel("p", children)])
    };
    assert_reported(&chart(false), &chart(true), &["go"], "states.p.children");
}

/// `e` replaces `h` by its default, the parallel state `W`, and `hq` by what `Q`, a region of `W`,
/// recorded: a state above another one, which the interpreter refuses. The order of the two lists,
/// which follows the place of `h`, would decide whether `Q` takes its default entry too
/// (`aboveRegion` in lean/ScxmlCore/Examples.lean); the refusal is the same for both.
#[test]
fn child_order_decides_nothing_where_a_default_enters_a_state_above_a_record() {
    let chart = |start: &str, last: bool| {
        let history = |id: &str, default: &str| {
            with_transitions(
                State::history(id, HistoryKind::Deep),
                vec![Transition::eventless(default)],
            )
        };
        let mut q = State::compound(
            "Q",
            "q1",
            vec![
                history("hq", "q1"),
                State::atomic("q1"),
                State::atomic("q2"),
            ],
        );
        q.initial_actions = vec![Action::raise("i")];
        let mut both = Transition::new("e", "h");
        both.targets.push("hq".into());
        let w = with_transitions(
            State::parallel("W", vec![q, State::atomic("v")]),
            vec![both],
        );
        let b1 = with_transitions(State::atomic("b1"), vec![Transition::new("i", "b2")]);
        let mut children = vec![
            State::compound("R", start, vec![history("hr", "W"), w]),
            State::compound("B", "b1", vec![b1, State::atomic("b2")]),
        ];
        children.insert(if last { children.len() } else { 0 }, history("h", "hr"));
        Statechart::new("P", vec![State::parallel("P", children)])
    };
    for start in ["q1", "q2"] {
        let (first, last) = (chart(start, false), chart(start, true));
        assert!(is_equivalent(&first, &last));
        let took = run(&first, &["e"], 0);
        assert_eq!(took, run(&last, &["e"], 0));
        assert_eq!(took[1..], ["illegal entry"]);
    }
}

/// The chart with its transitions placed among the children, as `seed` draws the places.
fn placed(mut chart: Statechart, seed: u64) -> Statechart {
    fn walk(state: &mut State, seed: u64) {
        let slots = u64::try_from(state.children.len()).unwrap_or(0) + 1;
        let mut reach = 0;
        for (index, t) in (0u64..).zip(&mut state.transitions) {
            let drawn = fnv(seed ^ index, &state.id) % slots;
            reach = reach.max(u32::try_from(drawn).unwrap_or(0));
            t.children_before = reach;
        }
        state.children.iter_mut().for_each(|c| walk(c, seed));
    }
    chart.states.iter_mut().for_each(|s| walk(s, seed));
    chart
}

#[test]
fn charts_that_are_equivalent_run_the_same() {
    let config = Config {
        cases: std::env::var("PROPTEST_CASES")
            .ok()
            .and_then(|n| n.parse().ok())
            .unwrap_or(256),
        max_global_rejects: 100_000,
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::from_seed(RngAlgorithm::ChaCha, &[7; 32]));
    let cases = (chart_gen::arb_chart_spec(), any::<u64>())
        .prop_map(|(spec, seed)| (placed(chart_gen::build(&spec), seed), seed))
        .prop_filter("the chart resolves", |(chart, _)| resolve(chart).is_ok());
    let reordered = std::cell::Cell::new(0usize);
    runner
        .run(&cases, |(chart, seed)| {
            let (other, moved) = reorder_children(&chart, seed, |c| is_equivalent(&chart, c));
            if moved == 0 {
                return Ok(());
            }
            reordered.set(reordered.get() + 1);
            let names: BTreeSet<&str> = chart
                .iter_all_states()
                .filter(|s| !matches!(s.kind, StateKind::History(_)))
                .flat_map(|s| &s.transitions)
                .filter_map(|t| t.event.as_deref()?.split_ascii_whitespace().next())
                .map(|e| e.trim_end_matches(".*").trim_end_matches('.'))
                .filter(|e| !e.is_empty())
                .collect();
            let mut events: Vec<&str> = names.into_iter().collect();
            events.sort_by_key(|e| fnv(seed, e));
            events.truncate(12);
            prop_assert_eq!(run(&chart, &events, seed), run(&other, &events, seed));
            Ok(())
        })
        .unwrap_or_else(|e| panic!("{e}"));
    assert!(reordered.get() > 0, "no chart was reordered");
    eprintln!(
        "{} charts ran alike with their children reordered",
        reordered.get()
    );
}
