//! The time the XState bridge takes, as its input grows.
//!
//! This test measures elapsed time, which a loaded machine stretches, so it
//! is ignored in the suite: `scripts/xstate-oracle.sh` runs it, or
//! `cargo test --features xstate --test xstate_time -- --ignored`. The
//! growth of the bridge's work is asserted in the suite on counts that are
//! the same on every run (the unit tests of `src/xstate/import.rs` on the
//! counter of trie lookups, path segments and default targets, and the
//! counting allocator of `xstate_cost`).
//!
//! What only this test holds: the states of one object found one by one by
//! a scan of the object's keys. Those keys are plain strings of the JSON
//! tree, whose comparisons no counter of the bridge sees, and the scan
//! allocates nothing; the shapes on sibling states grow with the square of
//! their number when it comes back.
//!
//! Each shape is run at two sizes, and the larger may take only so many
//! times longer as a reading linear in the size takes, with room for a
//! loaded machine. One test runs every shape in turn, so no other test of
//! this binary takes time while a shape is measured.

#![cfg(feature = "xstate")]

use std::time::Instant;

use scxml::model::state::{HistoryKind, State};
use scxml::model::statechart::Statechart;
use scxml::model::transition::Transition;
use scxml::parse::sanitize::InputLimits;
use scxml::xstate::{parse_xstate, parse_xstate_untrusted, to_xstate};

/// The shortest of three runs of `run`, in seconds.
fn seconds(run: &dyn Fn()) -> f64 {
    (0..3)
        .map(|_| {
            let start = Instant::now();
            run();
            start.elapsed().as_secs_f64()
        })
        .fold(f64::INFINITY, f64::min)
}

/// Sibling states `k0` to `k<n-1>`, each with the body `each(i, n)`.
fn sibling_states(n: usize, each: impl Fn(usize, usize) -> String) -> String {
    let mut json = String::from(r#"{"id":"m","initial":"k0","states":{"#);
    for i in 0..n {
        if i > 0 {
            json.push(',');
        }
        json.push_str(&format!(r#""k{i}":{}"#, each(i, n)));
    }
    json.push_str("}}");
    json
}

/// `n` transitions of a compound state into a deep history state above it
/// whose default has `n` targets.
fn into_a_deep_history_state(n: usize) -> String {
    let into = vec![r#""h""#; n].join(",");
    let default = vec![r#""S.c""#; n].join(",");
    format!(
        r#"{{"id":"m","initial":"C","states":{{"C":{{"initial":"S","states":{{"S":{{"initial":"c","on":{{"e":[{into}]}},"states":{{"c":{{"type":"final"}}}}}},"h":{{"type":"history","history":"deep","target":[{default}]}}}}}}}}}}"#
    )
}

/// The chart of [`into_a_deep_history_state`], built in code: the default
/// names the child of the source `n` times.
fn chart_into_a_deep_history_state(n: usize) -> Statechart {
    let default = Transition {
        targets: vec!["c".into(); n],
        ..Transition::eventless("c")
    };
    let into = Transition::new("e", "h").internal();
    Statechart::new(
        "C",
        vec![State::compound(
            "C",
            "S",
            vec![
                {
                    let mut s = State::history("h", HistoryKind::Deep);
                    s.transitions = vec![default];
                    s
                },
                {
                    let mut s = State::compound("S", "c", vec![State::final_state("c")]);
                    s.transitions = vec![into; n];
                    s
                },
            ],
        )],
    )
}

/// One state with two transitions on descriptors of `n` tokens that part at
/// the last one: each token prefix of the second is on the path of the
/// first, and neither is a prefix of the other.
fn chart_with_long_descriptors(n: usize) -> Statechart {
    let shared = vec!["t"; n - 1].join(".");
    Statechart::new(
        "s",
        vec![
            {
                let mut s = State::atomic("s");
                s.transitions = vec![
                    Transition::new(format!("{shared}.a"), "x"),
                    Transition::new(format!("{shared}.b"), "x"),
                ];
                s
            },
            State::final_state("x"),
        ],
    )
}

/// Leaves with completion keys below `depth` parallel states, one in the
/// other: every key of a leaf lies below each of them. The machine has the
/// same leaves whatever the depth.
fn completion_keys_below_parallel_states(depth: usize) -> String {
    let on = (0..30)
        .map(|j| format!(r#""xstate.done.state.A{j}":"""#))
        .collect::<Vec<_>>()
        .join(",");
    let done = (0..30)
        .map(|j| {
            format!(
                r#""n{j}{}":{{"id":"A{j}","initial":"c{j}","states":{{"c{j}":{{}}}}}}"#,
                ".a".repeat(120)
            )
        })
        .collect::<Vec<_>>()
        .join(",");
    let mut nest = (0..75)
        .map(|i| format!(r#""s{i}":{{"on":{{{on}}}}}"#))
        .collect::<Vec<_>>()
        .join(",");
    for k in (0..depth).rev() {
        nest = format!(r#""p{k}":{{"type":"parallel","states":{{"d{k}":{{}},{nest}}}}}"#);
    }
    format!(r#"{{"id":"m","initial":"Z","states":{{"Z":{{"on":{{{on}}}}},{nest},{done}}}}}"#)
}

type Run = Box<dyn Fn()>;

/// The lenient entry on two machines; a refusal fails the run, so that the
/// time never measures a reading that stopped early.
fn lenient(small: String, large: String) -> (Run, Run) {
    let read = |json: String| -> Run {
        Box::new(move || {
            parse_xstate(&json).unwrap_or_else(|e| panic!("{e}"));
        })
    };
    (read(small), read(large))
}

/// The strict entry on two machines, with the outcome each must have:
/// `accepted`, or a part of the refusal the chart's check makes at the end.
fn strict(small: String, large: String, outcome: &'static str) -> (Run, Run) {
    let read = |json: String| -> Run {
        Box::new(move || {
            let text = match parse_xstate_untrusted(&json, &InputLimits::default()) {
                Ok(_) => "accepted".to_string(),
                Err(e) => e.to_string(),
            };
            assert!(text.contains(outcome), "{text}");
        })
    };
    (read(small), read(large))
}

/// The exporter on two charts.
fn written(small: Statechart, large: Statechart) -> (Run, Run) {
    let write = |chart: Statechart| -> Run {
        Box::new(move || {
            to_xstate(&chart).unwrap_or_else(|e| panic!("{e}"));
        })
    };
    (write(small), write(large))
}

#[test]
#[ignore = "measures elapsed time; run by scripts/xstate-oracle.sh"]
fn the_bridge_takes_time_linear_in_what_it_reads_and_writes() {
    let empty = |n: usize| sibling_states(n, |_, _| "{}".to_string());
    let to_the_last =
        |n: usize| sibling_states(n, |_, n| format!(r#"{{"on":{{"GO":"k{}"}}}}"#, n - 1));
    let ring =
        |n: usize| sibling_states(n, |i, n| format!(r#"{{"on":{{"n":"k{}"}}}}"#, (i + 1) % n));
    // The name, the runs at the two sizes, and how many times the first the
    // second may take: three times the factor by which the size grows, where
    // work that grows with its square takes that factor squared. The last
    // shape has one size at two depths: a pass that compares a state once
    // for each parallel state above it takes about four times as long there.
    let shapes: Vec<(&str, (Run, Run), f64)> = vec![
        (
            "the lenient entry on sibling states",
            lenient(empty(5_000), empty(40_000)),
            24.0,
        ),
        (
            "the lenient entry on siblings that all target the last",
            lenient(to_the_last(5_000), to_the_last(40_000)),
            24.0,
        ),
        (
            "the lenient entry on transitions into a deep history state with a long default",
            lenient(
                into_a_deep_history_state(500),
                into_a_deep_history_state(4_000),
            ),
            24.0,
        ),
        (
            "the strict entry on a ring of sibling states",
            strict(ring(1_000), ring(8_000), "accepted"),
            24.0,
        ),
        (
            "to_xstate on two descriptors of many tokens",
            written(
                chart_with_long_descriptors(2_000),
                chart_with_long_descriptors(16_000),
            ),
            24.0,
        ),
        (
            "to_xstate on internal transitions into a deep history state with a long default",
            written(
                chart_into_a_deep_history_state(2_000),
                chart_into_a_deep_history_state(16_000),
            ),
            24.0,
        ),
        (
            "the strict entry on keys below one and below twenty parallel states",
            strict(
                completion_keys_below_parallel_states(1),
                completion_keys_below_parallel_states(20),
                "unreachable",
            ),
            2.5,
        ),
    ];
    let mut over: Vec<String> = Vec::new();
    for (name, (small, large), factor) in &shapes {
        // A measurement disturbed by other work is taken again; work that
        // grows too fast is over the bound every time.
        let mut seen = Vec::new();
        let within = (0..3).any(|_| {
            let (a, b) = (seconds(small), seconds(large));
            seen.push(format!("{a:.4} s and {b:.4} s"));
            b <= factor * a.max(0.002)
        });
        eprintln!("{name}: {}", seen.join("; "));
        if !within {
            over.push(format!(
                "{name}: more than {factor} times the time: {}",
                seen.join("; ")
            ));
        }
    }
    assert!(over.is_empty(), "{over:#?}");
}
