//! Benchmarks of the interpreter's step and build on the example charts, on
//! chains and on a parallel chart.

use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};
use scxml::interpret::{Configuration, Env, Event, Machine, guards_by_text, step};
use scxml::model::{State, Statechart, Transition};
use scxml::{ResolvedChart, parse_xml, resolve};

// ── Fixtures ────────────────────────────────────────────────────────────────

/// Checked-in document lifecycle example (5 states).
const DOCUMENT_XML: &str = include_str!("../examples/document_lifecycle.scxml");

/// Checked-in history example (10 states, shallow and deep history).
const HISTORY_XML: &str = include_str!("../examples/history_modes.scxml");

fn lowered(xml: &str) -> ResolvedChart {
    resolve(&parse_xml(xml).expect("the example parses")).expect("the example resolves")
}

/// A ring of `n` states, each moving to the next on `next`, the last back to
/// the first.
fn chain(n: usize) -> ResolvedChart {
    let states = (0..n)
        .map(|i| {
            let mut s = State::atomic(format!("s{i}"));
            s.transitions
                .push(Transition::new("next", format!("s{}", (i + 1) % n)));
            s
        })
        .collect();
    resolve(&Statechart::new("s0", states)).expect("the chain resolves")
}

/// A parallel state of `regions` regions of `depth` states each, every state
/// moving to the next of its region on `next`, so that one event moves every
/// region.
fn parallel(regions: usize, depth: usize) -> ResolvedChart {
    let regions = (0..regions)
        .map(|r| {
            let children = (0..depth)
                .map(|d| {
                    let mut s = State::atomic(format!("r{r}_s{d}"));
                    s.transitions.push(Transition::new(
                        "next",
                        format!("r{r}_s{}", (d + 1) % depth),
                    ));
                    s
                })
                .collect();
            State::compound(format!("region{r}"), format!("r{r}_s0"), children)
        })
        .collect();
    resolve(&Statechart::new(
        "par",
        vec![State::parallel("par", regions)],
    ))
    .expect("the parallel chart resolves")
}

/// The charts of the benchmark, each with a configuration and the event
/// stepped from it.
fn cases(env: &Env<'_>) -> Vec<(String, ResolvedChart, Configuration, Event)> {
    let mut cases = Vec::new();
    let start = |ir: &ResolvedChart| {
        Machine::try_new(ir)
            .expect("the chart passes the check")
            .initial(env)
            .expect("the chart starts")
            .configuration
    };
    let document = lowered(DOCUMENT_XML);
    let at = start(&document);
    cases.push((
        "document_lifecycle".to_string(),
        document,
        at,
        Event::new("submit"),
    ));
    for n in [10, 50, 500] {
        let ir = chain(n);
        let at = start(&ir);
        cases.push((format!("chain_{n}"), ir, at, Event::new("next")));
    }
    let ir = parallel(4, 10);
    let at = start(&ir);
    cases.push(("parallel_4x10".to_string(), ir, at, Event::new("next")));
    // From the paused case, so that the step restores the deep history.
    let history = lowered(HISTORY_XML);
    let machine = Machine::try_new(&history).expect("the chart passes the check");
    let mut at = start(&history);
    for event in ["assign", "evidence_complete", "interrupt"] {
        at = machine
            .step(&at, &Event::new(event), env)
            .expect("the step runs")
            .configuration;
    }
    cases.push((
        "history_modes".to_string(),
        history,
        at,
        Event::new("resume_deep"),
    ));
    cases
}

// ── Benchmarks ──────────────────────────────────────────────────────────────

fn bench_step(c: &mut Criterion) {
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let mut group = c.benchmark_group("step");
    for (name, ir, at, event) in cases(&env) {
        let machine = Machine::try_new(&ir).expect("the chart passes the check");
        group.bench_with_input(
            BenchmarkId::new("reused_machine", &name),
            &(&at, &event),
            |b, (at, event)| b.iter(|| machine.step(black_box(at), event, &env)),
        );
        group.bench_with_input(
            BenchmarkId::new("free_function", &name),
            &(&at, &event),
            |b, (at, event)| b.iter(|| step(black_box(&ir), at, event, &env)),
        );
    }
    group.finish();
}

fn bench_try_new(c: &mut Criterion) {
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let mut group = c.benchmark_group("try_new");
    for (name, ir, _, _) in cases(&env) {
        group.bench_with_input(BenchmarkId::from_parameter(&name), &ir, |b, ir| {
            b.iter(|| Machine::try_new(black_box(ir)).is_ok())
        });
    }
    group.finish();
}

criterion_group!(benches, bench_step, bench_try_new);
criterion_main!(benches);
