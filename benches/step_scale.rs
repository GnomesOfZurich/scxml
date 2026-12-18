//! Benchmarks of a step at scale, for the interpreter and for the module
//! the code generator writes, on the same charts, configurations and
//! events: the step at 5 to 5,000 states, hot and from configurations far
//! apart; wide parallel steps; guarded settles and quiet internal queues;
//! done events of long ids; raised names on either side of an inline
//! string; depth and deep history; event matching; the call surface; the
//! generated module's lookups at thousands of arms; reachability; the
//! entry rebuild of a row naming one state per region; a pool of machines;
//! and the example charts.
//!
//! Ids read `<group>/<engine>_<case>/<size>`, the engine `interpreter` or
//! `generated`. The generated module runs in a driver program of its own,
//! compiled with the bench profile's settings when the benchmarks run and
//! timed by the driver around its own loop; the interpreter's cases are
//! timed the same way here. The interpreter's work counters are compiled
//! into its unit tests only, so no case reads its work: the allocation
//! counts and the generated module's work are in the `step_allocations`
//! target.
//!
//! Before anything is measured, each case runs once in each engine and its
//! facts are checked: both engines leave the same active states with the
//! same actions and outcome, and each case gives the facts its chart
//! states. Each case that times the full check of a resolved chart is also
//! shown to refuse the chart with one stored entry set cut short, which
//! the structural tier alone admits. Run without `--bench` (as `cargo test
//! --benches` does) or with `--test`, every case runs at its small sizes,
//! is checked, and nothing is measured. Nothing here asserts a time.

use std::collections::BTreeMap;
use std::hint::black_box;
use std::time::{Duration, Instant};

use criterion::{BenchmarkId, Criterion};
use scxml::interpret::{Env, guards_by_text};

#[path = "scale/cases.rs"]
pub mod cases;
#[path = "scale/charts.rs"]
pub mod charts;
#[path = "scale/driver.rs"]
pub mod driver;
#[path = "scale/mode.rs"]
pub mod mode;

use cases::{Interpreted, Plan, Spec};
use driver::{Driver, Variant};
use mode::Mode;

fn main() {
    let mode = Mode::current();
    let specs = cases::specs(mode);
    if mode == Mode::List {
        list(&specs);
        return;
    }
    mode::check_sizes(&specs);
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let plan = Plan::build(specs, &env);
    let mut drivers = driver::start_all("step_scale", &plan, Variant::Timing, mode);
    mode::check_facts(&plan, &mut drivers, &env);
    cases::check_full_tier(&plan);
    if mode == Mode::Full {
        measure(&plan, &mut drivers, &env);
    }
}

/// The criterion of this target: one second of warm-up, three of
/// measurement and 50 samples per case unless the command line says
/// otherwise.
fn criterion() -> Criterion {
    Criterion::default()
        .warm_up_time(Duration::from_secs(1))
        .measurement_time(Duration::from_secs(3))
        .sample_size(50)
        .configure_from_args()
}

/// The full-size ids, listed through criterion; nothing is built.
fn list(specs: &[Spec]) {
    let mut c = criterion();
    for (group, cases) in groups(specs) {
        let mut g = c.benchmark_group(group);
        for spec in cases {
            for engine in engines(spec) {
                g.bench_function(
                    BenchmarkId::new(format!("{engine}_{}", spec.name), spec.size),
                    |b| {
                        b.iter(|| ());
                    },
                );
            }
        }
        g.finish();
    }
    c.final_summary();
}

/// The cases of `specs` by group, in their order.
fn groups(specs: &[Spec]) -> Vec<(&'static str, Vec<&Spec>)> {
    let mut out: Vec<(&'static str, Vec<&Spec>)> = Vec::new();
    for spec in specs {
        match out.last_mut() {
            Some((group, cases)) if *group == spec.group => cases.push(spec),
            _ => out.push((spec.group, vec![spec])),
        }
    }
    out
}

/// The engines that run `spec`, interpreter first.
fn engines(spec: &Spec) -> Vec<&'static str> {
    let mut out = Vec::new();
    if spec.engines.interpreter() {
        out.push("interpreter");
    }
    if spec.engines.generated() {
        out.push("generated");
    }
    out
}

/// Measure every case through criterion, each timed around its own loop:
/// the interpreter's here, the generated module's in its driver.
fn measure(plan: &Plan, drivers: &mut BTreeMap<String, Driver>, env: &Env<'_>) {
    let specs: Vec<Spec> = plan.cases.iter().map(|c| c.spec.clone()).collect();
    let mut c = criterion();
    for (group, cases) in groups(&specs) {
        let mut g = c.benchmark_group(group);
        for spec in cases {
            let key = spec.key();
            let case = plan
                .cases
                .iter()
                .find(|c| c.spec.key() == key)
                .expect("a case of the plan");
            if spec.engines.interpreter() {
                let interpreted = Interpreted::new(case, &plan.charts);
                g.bench_function(
                    BenchmarkId::new(format!("interpreter_{}", spec.name), spec.size),
                    |b| {
                        b.iter_custom(|iters| {
                            let started = Instant::now();
                            for i in 0..iters {
                                let i = usize::try_from(i).unwrap_or(usize::MAX);
                                black_box(black_box(&interpreted).run(i, env));
                            }
                            started.elapsed()
                        });
                    },
                );
            }
            if spec.engines.generated() {
                let label = &plan.charts[case.chart].label;
                let driver = drivers
                    .get_mut(label)
                    .unwrap_or_else(|| panic!("{key}: no driver of {label}"));
                g.bench_function(
                    BenchmarkId::new(format!("generated_{}", spec.name), spec.size),
                    |b| {
                        b.iter_custom(|iters| driver.run(&key, iters));
                    },
                );
            }
        }
        g.finish();
    }
    c.final_summary();
}
