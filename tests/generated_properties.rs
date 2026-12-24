//! Property tests of generated code: charts built through the model API,
//! generated, and compared with the interpreter.
//!
//! The charts are drawn from the generator of `tests/common/chart_gen.rs` on a
//! fixed ChaCha seed, or on `PROPTEST_RNG_SEED` when it is set, so that every
//! run draws the same ones: `PROPTEST_CASES` of them, [`DEFAULT_CASES`] when
//! it is not set. Each is resolved and
//! generated twice, as a module with its own engine and as a module of the
//! shared mode with the one engine module they all name. The modules are
//! compiled with one driver, [`CHUNK`] charts to a `rustc` run, and each
//! module replays the seeded event scripts of `tests/codegen_differential.rs`
//! with its scripted guards, quorums, timers and the content a caller runs;
//! every line it prints must be the line the interpreter prints for the same
//! script. Each script replays its events twice, once step by step and once
//! microstep by microstep with the guards asked.
//!
//! The generator names the variants of a module after the chart's texts and
//! refuses a text that gives no Rust identifier, or two texts that give one;
//! the drawn charts hold such texts, so the test names each text it refuses
//! through `with_state_name`, `with_event_name` and `with_guard_name`, the
//! overrides a caller writes, and generates again.
//!
//! A difference names the case, the engine mode and the first line that
//! differs, and prints the chart drawn: the case number and the seed
//! reproduce it.
#![cfg(all(feature = "codegen", feature = "interpret", feature = "xml"))]

// Public, so that the items a test here does not use are not dead code.
#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "common/examples.rs"]
pub mod examples;
#[path = "common/codegen_harness.rs"]
pub mod harness;

use std::path::Path;
use std::process::Command;

use harness::interpreter::lines as interpreter_lines;
use harness::{
    COMPILE_DEADLINE, Has, gen_engine, micro_script_for, multi_driver_source, output_within,
    output_within_for, rustc, script_for, shared_multi_driver_source, shared_opts, work_dir,
    write_into,
};
use proptest::strategy::{Strategy, ValueTree};
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use scxml::codegen::{CodegenError, CodegenOptions, Namespace, generate};
use scxml::{ResolvedChart, Statechart};

/// The charts drawn when `PROPTEST_CASES` is not set.
const DEFAULT_CASES: usize = 64;

/// The most charts compiled in one `rustc` run.
const CHUNK: usize = 64;

/// The seed of the event scripts of the chart drawn as case `case`.
fn seed_of(case: usize) -> u64 {
    0x6e00_0000 + case as u64 * 1000
}

/// The number of charts to draw.
fn cases() -> usize {
    std::env::var("PROPTEST_CASES")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(DEFAULT_CASES)
}

/// The module of `ir` under `options`, each text the generator refuses
/// named `Zq<n>` through the override of its namespace.
fn generated(ir: &ResolvedChart, options: CodegenOptions) -> String {
    let mut options = options;
    for n in 0..10_000 {
        let (namespace, text) = match generate(ir, &options) {
            Ok(source) => return source,
            Err(CodegenError::NoIdentifier { namespace, text }) => (namespace, text),
            Err(CodegenError::NameCollision {
                namespace, second, ..
            }) => (namespace, second),
            Err(e) => panic!("{:?}: {e}", ir.name),
        };
        let ident = format!("Zq{n}");
        options = match namespace {
            Namespace::State | Namespace::EntryConstant | Namespace::ExitConstant => {
                options.with_state_name(text, ident)
            }
            Namespace::Event => options.with_event_name(text, ident),
            Namespace::Guard => options.with_guard_name(text, ident),
            other => panic!("{:?}: a refusal in {other:?}", ir.name),
        };
    }
    panic!("{:?}: no naming within 10,000 overrides", ir.name)
}

/// The module of the chart drawn as case `case`, with its own engine.
fn embedded_source(d: &Drawn) -> String {
    generated(
        &d.ir,
        CodegenOptions::default().with_source(format!("drawn_{}.scxml", d.case)),
    )
}

/// The module of the chart drawn as case `case`, in shared mode.
fn shared_source(d: &Drawn) -> String {
    generated(&d.ir, shared_opts(&format!("drawn_{}", d.case)))
}

/// A chart drawn, resolved, with the scripts both engines replay.
struct Drawn {
    case: usize,
    chart: Statechart,
    ir: ResolvedChart,
    script: String,
}

/// The generator of the charts: on `PROPTEST_RNG_SEED`, or on the fixed seed.
fn rng() -> TestRng {
    match std::env::var("PROPTEST_RNG_SEED") {
        Ok(seed) => {
            let mut bytes = [0; 32];
            let seed: u64 = seed.parse().expect("PROPTEST_RNG_SEED is a number");
            bytes[..8].copy_from_slice(&seed.to_le_bytes());
            TestRng::from_seed(RngAlgorithm::ChaCha, &bytes)
        }
        Err(_) => TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    }
}

/// `count` charts drawn on [`rng`], each resolved. A chart that
/// `resolve` refuses is counted and drawn past; the count is bounded.
fn drawn(count: usize) -> Vec<Drawn> {
    let mut runner = TestRunner::new_with_rng(Config::default(), rng());
    let strategy = chart_gen::arb_chart();
    let mut out = Vec::new();
    let mut refused = 0;
    let mut case = 0;
    while out.len() < count {
        let chart = strategy
            .new_tree(&mut runner)
            .expect("the generator draws a chart")
            .current();
        match scxml::resolve(&chart) {
            Ok(ir) => {
                // A bound of 50 microsteps keeps each refused step of a chart
                // that cycles short on both sides.
                let seed = seed_of(case);
                let script = format!(
                    "LIMITS 50 10000 1000\n{}{}",
                    script_for(&ir, seed),
                    micro_script_for(&ir, seed)
                );
                out.push(Drawn {
                    case,
                    chart,
                    ir,
                    script,
                });
            }
            Err(e) => {
                refused += 1;
                println!("case {case}: resolve refuses the chart: {e}");
            }
        }
        case += 1;
        assert!(
            refused <= count / 10 + 1,
            "{refused} of {case} charts drawn are refused by resolve"
        );
    }
    out
}

/// A module of one chart in the driver: its file, its source and the items
/// the driver gives it.
struct Module {
    file: String,
    source: String,
    block: String,
}

/// The driver's items of one chart module, `mod c0 { .. }` of the harness's
/// driver of one chart, renamed to the module `name`.
fn block(name: &str, shared: bool, has: Has) -> String {
    let one = if shared {
        shared_multi_driver_source(&[false], has)
    } else {
        multi_driver_source(1, has)
    };
    let start = one.find("mod c0 {").expect("the module's block");
    let end = one.find("fn main()").expect("the driver's main");
    one[start..end]
        .replacen("mod c0 {", &format!("mod {name} {{"), 1)
        .replacen(
            "include!(\"c0.rs\")",
            &format!("include!(\"{name}.rs\")"),
            1,
        )
}

/// The modules of `charts`, embedded and shared, in that order for each.
fn modules(charts: &[Drawn], embedded_source: &dyn Fn(&Drawn) -> String) -> Vec<Module> {
    let mut out = Vec::new();
    for d in charts {
        let embedded = embedded_source(d);
        let file = format!("e{}", d.case);
        out.push(Module {
            block: block(&file, false, Has::of(&embedded)),
            file,
            source: embedded,
        });
        let shared = shared_source(d);
        let file = format!("s{}", d.case);
        out.push(Module {
            block: block(&file, true, Has::of(&shared)),
            file,
            source: shared,
        });
    }
    out
}

/// Build the modules into one driver in `dir`, with `engine` as the engine
/// module the shared modules name, and return the executable.
fn build(dir: &Path, label: &str, modules: &[Module], engine: &str) -> std::path::PathBuf {
    let mut driver = format!(
        "mod script {{\n{}\n}}\n\nmod engine {{\n    include!(\"engine.rs\");\n}}\n\n",
        include_str!("common/script.rs")
    );
    write_into(dir, "engine.rs", engine);
    for m in modules {
        write_into(dir, &format!("{}.rs", m.file), &m.source);
        driver.push_str(&m.block);
    }
    driver.push_str(
        "fn main() {\n    let mut args = std::env::args().skip(1);\n    \
         let which: usize = args.next().expect(\"module\").parse().expect(\"module\");\n    \
         let path = args.next().expect(\"script path\");\n    \
         let text = std::fs::read_to_string(path).expect(\"script readable\");\n    \
         match which {\n",
    );
    for (n, m) in modules.iter().enumerate() {
        driver.push_str(&format!("        {n} => {}::drive::run(&text),\n", m.file));
    }
    driver.push_str("        _ => panic!(\"no module {which}\"),\n    }\n}\n");
    let path = write_into(dir, &format!("{label}.rs"), &driver);
    let exe = dir.join(format!("{label}{}", std::env::consts::EXE_SUFFIX));
    let started = std::time::Instant::now();
    let built = output_within_for(
        rustc()
            .args(["--edition=2024", "-D", "warnings", "-o"])
            .arg(&exe)
            .arg(&path),
        &format!("{label}: rustc of the driver"),
        COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "{label}: the driver does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    println!(
        "{label}: {} modules built by one rustc in {:?}",
        modules.len(),
        started.elapsed()
    );
    exe
}

/// The first difference between the interpreter and each module of the
/// chunk `charts`, by case and engine mode, empty when every line agrees,
/// and the interpreter's steps and the steps that moved the configuration,
/// summed over the chunk. The shared modules name `engine`.
fn differences(
    test: &str,
    label: &str,
    charts: &[Drawn],
    embedded_source: &dyn Fn(&Drawn) -> String,
    engine: &str,
) -> (Vec<String>, usize, usize) {
    let dir = work_dir(test, label);
    let modules = modules(charts, embedded_source);
    let exe = build(&dir, label, &modules, engine);
    let lines: Vec<_> = charts
        .iter()
        .map(|d| {
            // A guard or an event may hold a line break, which splits its
            // line here as it does in the driver's output.
            let (lines, counts) = interpreter_lines(&d.ir, &d.script);
            let lines: Vec<String> = lines.join("\n").lines().map(String::from).collect();
            (lines, counts)
        })
        .collect();
    let steps = lines.iter().map(|(_, c)| c.steps).sum();
    let moved = lines.iter().map(|(_, c)| c.moved).sum();
    let mut found = Vec::new();
    for (n, m) in modules.iter().enumerate() {
        let d = &charts[n / 2];
        let expected = &lines[n / 2].0;
        let path = write_into(&dir, &format!("script{}.txt", d.case), &d.script);
        let run = output_within(
            Command::new(&exe).arg(n.to_string()).arg(&path),
            &format!("{}: the driver", m.file),
        )
        .unwrap_or_else(|e| panic!("{e}"));
        assert!(
            run.status.success(),
            "{}: the driver failed:\n{}",
            m.file,
            String::from_utf8_lossy(&run.stderr)
        );
        let actual: Vec<String> = String::from_utf8(run.stdout)
            .expect("utf-8")
            .lines()
            .map(String::from)
            .collect();
        let mode = if n % 2 == 0 { "embedded" } else { "shared" };
        let at = (0..expected.len().max(actual.len())).find(|&i| expected.get(i) != actual.get(i));
        if let Some(at) = at {
            found.push(format!(
                "case {} ({mode}): first difference at output line {at}\n  interpreter: {}\n  generated:   {}\n  chart: {:?}",
                d.case,
                expected.get(at).map_or("(none)", String::as_str),
                actual.get(at).map_or("(none)", String::as_str),
                d.chart
            ));
        }
    }
    (found, steps, moved)
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_modules_agree_with_the_interpreter_on_generated_charts() {
    const TEST: &str = "generated_modules_agree_with_the_interpreter_on_generated_charts";
    let count = cases();
    let charts = drawn(count);
    let started = std::time::Instant::now();
    let mut found = Vec::new();
    let mut steps = 0;
    let mut moved = 0;
    let engine = gen_engine();
    for (n, chunk) in charts.chunks(CHUNK).enumerate() {
        let (differ, chunk_steps, chunk_moved) =
            differences(TEST, &format!("chunk{n}"), chunk, &embedded_source, &engine);
        found.extend(differ);
        steps += chunk_steps;
        moved += chunk_moved;
    }
    let parallel = charts
        .iter()
        .filter(|d| {
            d.ir.states
                .iter()
                .any(|s| s.kind == scxml::StateKind::Parallel)
        })
        .count();
    let delayed = charts
        .iter()
        .filter(|d| d.ir.transitions.iter().any(|t| t.delay.is_some()))
        .count();
    let marked = charts.iter().filter(|d| harness::marked(&d.ir)).count();
    println!(
        "generated properties: {} charts in two engine modes, {steps} steps, {moved} moved, \
         {parallel} with a parallel state, {delayed} with a delayed row, {marked} with content \
         the caller runs, in {:?}",
        charts.len(),
        started.elapsed()
    );
    assert!(found.is_empty(), "{}", found.join("\n"));
    // The population the agreement is about.
    assert_eq!(charts.len(), count);
    assert!(moved > 0 && parallel > 0 && delayed > 0 && marked > 0);
}

/// An engine that takes the exit set in document order, not in reverse,
/// must be told apart within the charts drawn, in both engine modes: the
/// rule is broken in the shared engine module and in the modules with their
/// own engine of the even cases. The modules with their own engine of the
/// odd cases keep the rule and must agree, so that each mode is shown to run
/// its own engine and nothing else.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_property_notices_a_generated_module_that_differs() {
    const TEST: &str = "the_property_notices_a_generated_module_that_differs";
    const RULE: &str = "exit.iter().rev().copied().collect()";
    const BROKEN: &str = "exit.iter().copied().collect()";
    let charts = drawn(CHUNK.min(cases()));
    let broken = |d: &Drawn| {
        let source = embedded_source(d);
        assert_eq!(source.matches(RULE).count(), 1, "the rule to break");
        if d.case.is_multiple_of(2) {
            source.replacen(RULE, BROKEN, 1)
        } else {
            source
        }
    };
    let engine = gen_engine();
    assert_eq!(
        engine.matches(RULE).count(),
        1,
        "the shared engine's rule to break"
    );
    let engine = engine.replacen(RULE, BROKEN, 1);
    let (found, _, _) = differences(TEST, "broken", &charts, &broken, &engine);
    let in_mode = |mode: &str| -> Vec<usize> {
        charts
            .iter()
            .map(|d| d.case)
            .filter(|case| {
                found
                    .iter()
                    .any(|f| f.starts_with(&format!("case {case} ({mode})")))
            })
            .collect()
    };
    let embedded = in_mode("embedded");
    let shared = in_mode("shared");
    println!(
        "the broken exit order differs on {} of {} charts with their own engine, \
         the even cases broken, and on {} of {} shared modules",
        embedded.len(),
        charts.len(),
        shared.len(),
        charts.len()
    );
    assert!(
        !embedded.is_empty(),
        "a broken engine of a module went unnoticed"
    );
    assert!(!shared.is_empty(), "a broken shared engine went unnoticed");
    let odd: Vec<usize> = embedded
        .iter()
        .copied()
        .filter(|c| !c.is_multiple_of(2))
        .collect();
    assert!(
        odd.is_empty(),
        "modules whose own engine was not broken differ, cases {odd:?}:\n{}",
        found.join("\n")
    );
}
