//! Benchmarks of resolve, the fingerprint, and the IR JSON in both directions.
//!
//! The sizes are those of the other benchmarks: the document lifecycle
//! example (5 states) and linear chains of 10, 50 and 500 states.

use std::hint::black_box;

use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};
use scxml::model::{State, Statechart, Transition};
use scxml::{ResolvedChart, parse_xml, resolve};

/// Checked-in document lifecycle example (5 states).
const DOCUMENT_XML: &str = include_str!("../examples/document_lifecycle.scxml");

/// A linear chain of `n` states, each but the last with a transition to the
/// next, built as benches/statechart.rs builds it.
fn chain(n: usize) -> Statechart {
    let mut states = Vec::with_capacity(n);
    for i in 0..n - 1 {
        let mut s = State::atomic(format!("s{i}"));
        s.transitions
            .push(Transition::new("next", format!("s{}", i + 1)));
        states.push(s);
    }
    states.push(State::final_state(format!("s{}", n - 1)));
    Statechart::new("s0", states)
}

/// The charts of the size matrix, by name and size.
fn charts() -> Vec<(&'static str, usize, Statechart)> {
    let document = parse_xml(DOCUMENT_XML).expect("the example parses");
    let mut charts = vec![("document", 5, document)];
    for n in [10, 50, 500] {
        charts.push(("chain", n, chain(n)));
    }
    charts
}

/// The charts of the size matrix, resolved.
fn resolved() -> Vec<(&'static str, usize, ResolvedChart)> {
    charts()
        .into_iter()
        .map(|(name, n, chart)| (name, n, resolve(&chart).expect("the chart resolves")))
        .collect()
}

fn bench_resolve(c: &mut Criterion) {
    let mut group = c.benchmark_group("resolve");
    for (name, n, chart) in charts() {
        group.bench_with_input(BenchmarkId::new(name, n), &chart, |b, chart| {
            b.iter(|| resolve(black_box(chart)).expect("the chart resolves"));
        });
    }
    group.finish();
}

fn bench_fingerprint(c: &mut Criterion) {
    let mut group = c.benchmark_group("fingerprint");
    for (name, n, ir) in resolved() {
        group.bench_with_input(BenchmarkId::new(name, n), &ir, |b, ir| {
            b.iter(|| black_box(ir).fingerprint());
        });
    }
    group.finish();
}

fn bench_to_json_string(c: &mut Criterion) {
    let mut group = c.benchmark_group("to_json_string");
    for (name, n, ir) in resolved() {
        group.bench_with_input(BenchmarkId::new(name, n), &ir, |b, ir| {
            b.iter(|| black_box(ir).to_json_string().expect("the IR is written"));
        });
    }
    group.finish();
}

fn bench_from_json(c: &mut Criterion) {
    let mut group = c.benchmark_group("from_json");
    for (name, n, ir) in resolved() {
        let text = ir.to_json_string().expect("the IR is written");
        group.bench_with_input(BenchmarkId::new(name, n), &text, |b, text| {
            b.iter(|| ResolvedChart::from_json(black_box(text)).expect("the IR reads back"));
        });
    }
    group.finish();
}

criterion_group!(
    benches,
    bench_resolve,
    bench_fingerprint,
    bench_to_json_string,
    bench_from_json
);
criterion_main!(benches);
