//! Benchmarks of the code generator, and of a generated step against the
//! interpreter's.
//!
//! `generate` runs on every example chart, listed from `examples/` when the
//! benchmarks run, so that a new example is measured with no edit here. The
//! generated modules of three examples, the golden files under
//! `tests/golden/codegen/`, are compiled in and replay one event sequence each
//! from the first configuration, beside the interpreter on the same chart and
//! sequence; `transition()` is measured over every state and event of the
//! chart that emits it. Every guard holds.

use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};
use scxml::codegen::{CodegenOptions, generate};
use scxml::interpret::{Env, Event, Machine, guards_by_text};

#[path = "../tests/common/examples.rs"]
pub mod examples;

// ── Fixtures ────────────────────────────────────────────────────────────────

/// The event sequences replayed on both engines, each from the chart's first
/// configuration. Each reaches the chart's history, parallel or guarded rows.
const SEQUENCES: &[(&str, &[&str])] = &[
    (
        "document_lifecycle",
        &[
            "submit",
            "start_review",
            "request_changes",
            "submit",
            "start_review",
            "approve",
            "archive",
        ],
    ),
    (
        "history_modes",
        &[
            "assign",
            "evidence_complete",
            "interrupt",
            "resume_deep",
            "interrupt",
            "resume_shallow",
            "conclude",
            "archive",
        ],
    ),
    (
        "parallel_checks",
        &[
            "sanctions_hit",
            "risk_high",
            "false_positive",
            "analyst_clear",
            "checks_complete",
            "release",
        ],
    ),
];

fn sequence(name: &str) -> &'static [&'static str] {
    SEQUENCES
        .iter()
        .find(|(n, _)| *n == name)
        .map(|(_, events)| *events)
        .unwrap_or_else(|| panic!("no sequence for {name}"))
}

mod document_lifecycle {
    include!("../tests/golden/codegen/document_lifecycle.rs");
}
mod history_modes {
    include!("../tests/golden/codegen/history_modes.rs");
}
mod parallel_checks {
    include!("../tests/golden/codegen/parallel_checks.rs");
}

/// Guards of a generated module that always hold.
macro_rules! holding {
    ($m:ident) => {{
        struct Holding;
        impl $m::Guards for Holding {
            type Error = std::convert::Infallible;

            fn holds(&self, _guard: $m::Guard, _cx: &$m::Context<'_>) -> Result<bool, Self::Error> {
                Ok(true)
            }

            fn quorum_met(
                &self,
                _transition: $m::Transition,
                _required: u32,
                _cx: &$m::Context<'_>,
            ) -> Result<bool, Self::Error> {
                Ok(true)
            }
        }
        Holding
    }};
}

/// Replay the sequence of `$m` from its first configuration; the number of
/// steps that moved.
macro_rules! replay {
    ($m:ident, $events:expr, $guards:expr) => {{
        let mut config = $m::Config::initial($guards)
            .unwrap_or_else(|_| panic!("{} starts", stringify!($m)))
            .config;
        let mut moved = 0usize;
        for &event in $events {
            let next = config
                .step(event, $guards)
                .unwrap_or_else(|_| panic!("{} steps", stringify!($m)))
                .config;
            moved += usize::from(next != config);
            config = next;
        }
        moved
    }};
}

// ── Benchmarks ──────────────────────────────────────────────────────────────

fn bench_generate(c: &mut Criterion) {
    let mut group = c.benchmark_group("generate");
    for (name, ir) in examples::all_resolved() {
        let options = CodegenOptions::default().with_source(format!("{name}.scxml"));
        group.bench_with_input(BenchmarkId::from_parameter(&name), &ir, |b, ir| {
            b.iter(|| generate(black_box(ir), &options).map(|s| s.len()))
        });
    }
    group.finish();
}

/// One sequence on the generated module and on the interpreter.
macro_rules! bench_sequence {
    ($group:expr, $env:expr, $m:ident) => {{
        let name = stringify!($m);
        let names = sequence(name);
        let events: Vec<$m::Event> = names
            .iter()
            .map(|n| $m::Event::from_name(n).unwrap_or_else(|| panic!("{name}: no event {n}")))
            .collect();
        let guards = holding!($m);
        $group.bench_function(BenchmarkId::new("generated", name), |b| {
            b.iter(|| replay!($m, black_box(&events), &guards))
        });
        let ir = examples::resolved(name);
        let machine = Machine::try_new(&ir).unwrap_or_else(|e| panic!("{name}: {e}"));
        let events: Vec<Event> = names.iter().map(|n| Event::new(*n)).collect();
        $group.bench_function(BenchmarkId::new("interpreter", name), |b| {
            b.iter(|| {
                let mut config = machine
                    .initial($env)
                    .unwrap_or_else(|e| panic!("{name} starts: {e}"))
                    .configuration;
                let mut moved = 0usize;
                for event in black_box(&events) {
                    let next = machine
                        .step(&config, event, $env)
                        .unwrap_or_else(|e| panic!("{name} steps: {e}"))
                        .configuration;
                    moved += usize::from(next != config);
                    config = next;
                }
                moved
            })
        });
    }};
}

fn bench_step(c: &mut Criterion) {
    let interpreter_guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&interpreter_guards);
    let mut group = c.benchmark_group("sequence");
    bench_sequence!(group, &env, document_lifecycle);
    bench_sequence!(group, &env, history_modes);
    bench_sequence!(group, &env, parallel_checks);
    group.finish();
}

fn bench_transition(c: &mut Criterion) {
    use document_lifecycle::{Event, State, transition};
    let guards = holding!(document_lifecycle);
    let mut group = c.benchmark_group("transition");
    group.bench_function("document_lifecycle_every_pair", |b| {
        b.iter(|| {
            let mut taken = 0usize;
            for &state in State::ALL {
                for &event in Event::ALL {
                    taken += usize::from(matches!(
                        transition(black_box(state), event, &guards),
                        Ok(Some(_))
                    ));
                }
            }
            taken
        })
    });
    group.finish();
}

criterion_group!(benches, bench_generate, bench_step, bench_transition);
criterion_main!(benches);
