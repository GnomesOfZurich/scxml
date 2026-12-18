//! The simulator: stepping a chart through events, its refusals, and charts
//! that repeat a state id.

use std::sync::mpsc;
use std::time::{Duration, Instant};

use scxml::ScxmlError;
use scxml::interpret::{GuardError, StepError, TimerRequest, guard_fn, guards_by_text};
use scxml::model::{HistoryKind, State, Statechart, Transition};
#[cfg(feature = "json")]
use scxml::parse_json;
use scxml::simulate::Simulator;

fn simple_chart() -> Statechart {
    Statechart::new(
        "draft",
        vec![
            {
                let mut s = State::atomic("draft");
                s.transitions.push(Transition::new("submit", "review"));
                s
            },
            {
                let mut s = State::atomic("review");
                s.transitions
                    .push(Transition::new("approve", "done").with_guard("manager_ok"));
                s.transitions.push(Transition::new("reject", "draft"));
                s
            },
            State::final_state("done"),
        ],
    )
}

/// A simulator under which every guard holds and every quorum is met.
fn simulator(chart: &Statechart) -> Simulator {
    Simulator::new(chart, guards_by_text(|_| true, |_| true))
}

/// Run `f` on its own thread and wait at most 60 seconds for its answer,
/// with the time the call took. A call that never returns fails the test
/// instead of hanging the suite; the bound asserts nothing about cost.
fn within_a_minute<T: Send + 'static>(
    what: &str,
    f: impl FnOnce() -> T + Send + 'static,
) -> (T, Duration) {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let start = Instant::now();
        let value = f();
        let _ = tx.send((value, start.elapsed()));
    });
    rx.recv_timeout(Duration::from_secs(60))
        .unwrap_or_else(|_| panic!("{what} did not return within 60 seconds"))
}

#[test]
fn the_simulator_starts_on_a_parallel_state_of_five_thousand_regions() {
    let n = 5_000;
    let regions = (0..n)
        .map(|i| {
            State::compound(
                format!("r{i}"),
                format!("r{i}a"),
                vec![
                    State::atomic(format!("r{i}a")),
                    State::atomic(format!("r{i}b")),
                ],
            )
        })
        .collect();
    let mut s = State::atomic("s");
    s.transitions.push(Transition::new("go", "p"));
    let chart = Statechart::new("s", vec![s, State::parallel("p", regions)]);
    let (active, took) = within_a_minute("a simulator on 5,000 regions", move || {
        let mut sim = simulator(&chart);
        sim.send("go").expect("go fires");
        sim.configuration().active.len()
    });
    println!("built, sent and answered in {took:?}");
    assert_eq!(active, 2 * n + 1);
}

/// The chart starts in the compound state `p`, whose initial names its
/// history child `h0`, which writes no transition: the simulator's first
/// configuration is `h0`'s default, the parallel state `a` with every
/// region, and holds no history state.
#[test]
fn the_simulator_starts_in_the_default_of_a_history_state_its_initial_names() {
    let regions = (0..4)
        .map(|i| {
            State::compound(
                format!("r{i}"),
                format!("c{i}"),
                vec![State::atomic(format!("c{i}"))],
            )
        })
        .collect();
    let p = State::compound(
        "p",
        "h0",
        vec![
            State::history("h0", HistoryKind::Shallow),
            State::parallel("a", regions),
        ],
    );
    let sim = simulator(&Statechart::new("p", vec![p]));
    let active: Vec<&str> = sim
        .configuration()
        .active
        .iter()
        .map(|s| s.as_str())
        .collect();
    assert_eq!(
        active,
        ["p", "a", "r0", "c0", "r1", "c1", "r2", "c2", "r3", "c3"]
    );
    assert_eq!(sim.state(), "c0");
}

#[test]
fn basic_simulation() {
    let mut sim = simulator(&simple_chart());
    assert_eq!(sim.state(), "draft");
    assert!(!sim.is_final());
    assert_eq!(sim.send("submit"), Ok("review"));
    assert_eq!(sim.send("approve"), Ok("done"));
    assert!(sim.is_final());
    assert_eq!(sim.step_count(), 2);
}

#[test]
fn reject_loops_back() {
    let mut sim = simulator(&simple_chart());
    sim.send("submit").expect("submit fires");
    assert_eq!(sim.send("reject"), Ok("draft"));
}

#[test]
fn no_transition_error() {
    let mut sim = simulator(&simple_chart());
    assert_eq!(
        sim.send("approve"),
        Err(ScxmlError::SimNoTransition {
            state: "draft".into(),
            event: "approve".into(),
        })
    );
}

#[test]
fn final_state_error() {
    let mut sim = simulator(&simple_chart());
    sim.send("submit").expect("submit fires");
    sim.send("approve").expect("approve fires");
    assert_eq!(
        sim.send("something"),
        Err(ScxmlError::SimFinal {
            state: "done".into()
        })
    );
}

#[test]
fn guard_blocks_transition() {
    let chart = simple_chart();
    let mut sim = Simulator::new(
        &chart,
        guards_by_text(|name| name != "manager_ok", |_| true),
    );
    sim.send("submit").expect("submit fires");
    assert_eq!(
        sim.send("approve"),
        Err(ScxmlError::SimGuardBlocked {
            state: "review".into(),
            event: "approve".into(),
            guard: "manager_ok".into(),
        })
    );
    assert_eq!(sim.state(), "review");
}

#[test]
fn reset_returns_to_initial() {
    let mut sim = simulator(&simple_chart());
    sim.send("submit").expect("submit fires");
    sim.reset();
    assert_eq!(sim.state(), "draft");
    assert_eq!(sim.step_count(), 0);
}

#[test]
fn history_tracks_transitions() {
    let mut sim = simulator(&simple_chart());
    sim.send("submit").expect("submit fires");
    sim.send("approve").expect("approve fires");
    let hist = sim.history();
    assert_eq!(hist.len(), 2);
    assert_eq!(
        (hist[0].0.as_str(), hist[0].1.as_str(), hist[0].2.as_str()),
        ("draft", "submit", "review")
    );
}

#[test]
fn inherited_transition_from_parent() {
    let chart = Statechart::new(
        "wrapper",
        vec![
            {
                let mut wrapper = State::compound("wrapper", "child", vec![State::atomic("child")]);
                wrapper.transitions.push(Transition::new("escape", "done"));
                wrapper
            },
            State::final_state("done"),
        ],
    );
    let mut sim = simulator(&chart);
    // The chart's initial state is the compound "wrapper"; the interpreter
    // enters it by default descendants, so the current leaf is "child".
    assert_eq!(sim.state(), "child");
    assert_eq!(sim.send("escape"), Ok("done"));
}

/// The quorum answer of the evaluator decides; a delayed transition with an
/// event is taken by its event, and an eventless delayed transition waits
/// until the caller fires it.
#[test]
fn the_quorum_answer_decides_and_an_eventless_delay_waits_for_fire() {
    let mut a = State::atomic("a");
    a.transitions
        .push(Transition::new("approve", "b").with_quorum(3));
    let mut b = State::atomic("b");
    b.transitions
        .push(Transition::new("expire", "c").with_delay("PT1H"));
    let mut c = State::atomic("c");
    c.transitions
        .push(Transition::eventless("done").with_delay("PT1H"));
    let chart = Statechart::new("a", vec![a, b, c, State::final_state("done")]);

    let mut unmet = Simulator::new(&chart, guards_by_text(|_| true, |_| false));
    assert_eq!(
        unmet.send("approve"),
        Err(ScxmlError::SimQuorumBlocked {
            state: "a".into(),
            event: "approve".into(),
            quorum: 3,
        })
    );

    let mut met = simulator(&chart);
    assert_eq!(met.send("approve"), Ok("b"));
    assert_eq!(met.send("expire"), Ok("c"));
    let ir = scxml::resolve(&chart).expect("the chart resolves");
    let c = ir.state_id("c").expect("c");
    let timers = met.pending_timers();
    let [
        TimerRequest::Start {
            state, transition, ..
        },
    ] = timers.as_slice()
    else {
        panic!("one pending timer: {timers:?}");
    };
    assert_eq!(*state, c);
    assert_eq!(met.fire(*transition), Ok("done"));
    assert!(met.is_final());
}

#[test]
fn a_resolve_refusal_is_returned_unchanged() {
    let chart = Statechart::new("s", vec![State::atomic("s"), State::atomic("s")]);
    let refused = Simulator::try_new(&chart, guards_by_text(|_| true, |_| true));
    assert!(
        matches!(refused, Err(ScxmlError::DuplicateStateId { .. })),
        "{:?}",
        refused.err()
    );
    let mut sim = simulator(&chart);
    assert!(matches!(
        sim.send("x"),
        Err(ScxmlError::DuplicateStateId { .. })
    ));
}

/// The `if` action of the earlier flat form, with its branches and their
/// action counts, does not read: no simulator can be built from such a chart.
#[cfg(feature = "json")]
#[test]
fn a_flat_if_shape_is_refused_as_json() {
    let json = r#"{"initial": ["a"], "states": [{"id": "a", "kind": "atomic",
        "on_entry": [{"kind": {"type": "if",
            "branches": [{"guard": "x", "action_count": 1}],
            "actions": [{"kind": {"type": "raise", "event": "e"}}]}}]}]}"#;
    assert!(matches!(parse_json(json), Err(ScxmlError::Json(_))));
}

#[test]
fn a_typed_guard_error_surfaces_through_the_simulator() {
    use std::error::Error as _;
    let chart = simple_chart();
    let failing = guard_fn(
        |_, _, _| Err(GuardError::from_error(std::io::Error::other("ledger"))),
        |_, _, _| Ok(true),
    );
    let mut sim = Simulator::new(&chart, failing);
    sim.send("submit").expect("submit has no guard");
    let Err(ScxmlError::SimStep(cause)) = sim.send("approve") else {
        panic!("the guard's failure refuses the step");
    };
    let step = cause
        .downcast_ref::<StepError>()
        .expect("the cause is the interpreter's error");
    assert!(matches!(step, StepError::Guard { .. }), "{step:?}");
    let io = step
        .source()
        .and_then(|guard| guard.source())
        .and_then(|e| e.downcast_ref::<std::io::Error>())
        .expect("the guard error's source is the io error");
    assert_eq!(io.to_string(), "ledger");
}

// ── Pending timers ───────────────────────────────────────────────────────────

/// A compound state `p` with a delayed row on `late` to `out`, whose child
/// `a` leaves for `b` through an eventless delayed row and for `c` on `go`.
fn timed_chart() -> Statechart {
    let mut a = State::atomic("a");
    a.transitions
        .push(Transition::eventless("b").with_delay("PT10M"));
    a.transitions.push(Transition::new("go", "c"));
    let mut p = State::compound("p", "a", vec![a, State::atomic("b"), State::atomic("c")]);
    p.transitions
        .push(Transition::new("late", "out").with_delay("P1D"));
    Statechart::new("p", vec![p, State::final_state("out")])
}

#[test]
fn a_simulator_lists_and_fires_its_pending_timers() {
    let chart = timed_chart();
    let ir = scxml::resolve(&chart).expect("the chart resolves");
    let mut sim = simulator(&chart);
    assert_eq!(sim.state(), "a");
    let listed: Vec<_> = sim
        .pending_timers()
        .into_iter()
        .map(|request| match request {
            TimerRequest::Start {
                state, transition, ..
            } => (state, transition),
            TimerRequest::Cancel { .. } => panic!("a pending timer is a start"),
        })
        .collect();
    let p = ir.state_id("p").expect("p");
    let a = ir.state_id("a").expect("a");
    let own = |s: scxml::StateId| ir.state(s).expect("a state").transitions[0];
    assert_eq!(listed, [(p, own(p)), (a, own(a))]);
    assert_eq!(sim.fire(own(a)), Ok("b"));
    assert_eq!(
        sim.history().last(),
        Some(&("a".into(), String::new(), "b".into()))
    );
    assert_eq!(sim.step_count(), 1);
    let left: Vec<_> = sim.pending_timers();
    assert!(
        matches!(left.as_slice(), [TimerRequest::Start { state, .. }] if *state == p),
        "{left:?}"
    );
}

#[test]
fn firing_a_timer_whose_state_has_left_is_refused_through_the_simulator() {
    let chart = timed_chart();
    let ir = scxml::resolve(&chart).expect("the chart resolves");
    let a = ir.state_id("a").expect("a");
    let row = ir.state(a).expect("a").transitions[0];
    let mut sim = simulator(&chart);
    assert_eq!(sim.send("go"), Ok("c"));
    let Err(ScxmlError::SimStep(cause)) = sim.fire(row) else {
        panic!("a timer of a state that has left is refused");
    };
    let step = cause
        .downcast_ref::<StepError>()
        .expect("the cause is the interpreter's error");
    assert!(
        matches!(step, StepError::NotActive { transition, .. } if *transition == row),
        "{step:?}"
    );
    assert_eq!(sim.state(), "c");
}
