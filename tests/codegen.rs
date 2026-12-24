//! Code generation: golden output, determinism, formatting, compilation, the
//! refusals of `generate`, and generated modules driven on small charts.
//!
//! These tests need the features `codegen` and `xml` alone. The differential
//! test of the generated code against the reference interpreter is in
//! `tests/codegen_differential.rs` and needs the feature `interpret` as well.
//!
//! The golden files are frozen, and a bless refuses to change them; the rule
//! is in `tests/common/golden.rs`. After an intended change to the generator,
//! put the marker file `<name>.rs.unfrozen` back beside each golden that
//! moves, regenerate them with
//! `SCXML_BLESS=1 cargo test --features codegen --test codegen`, review their
//! diff like any other change, and remove the markers again before a release,
//! which refuses an unfrozen golden. The fingerprint constant in each file
//! says which IR it came from.
//!
//! The compile and driven tests need `rustc`, and the formatting test needs
//! `rustfmt`, on the path (or `RUSTC`); a missing tool fails the test rather
//! than skipping it.
#![cfg(all(feature = "codegen", feature = "xml"))]

// Public, so that the items a test here does not use are not dead code.
#[path = "common/examples.rs"]
pub mod examples;
#[path = "common/golden.rs"]
pub mod golden;
#[path = "common/codegen_harness.rs"]
pub mod harness;
#[path = "common/hostile_ir.rs"]
pub mod hostile_ir;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use golden::{MARKER, Marker, beside, compare};
use harness::{
    COMPILE_DEADLINE, LIVELOCK, charts, from_xml, gen_engine, gen_shared_source, gen_source,
    output_within, output_within_for, run_generated, run_source, rustc, shared_opts, work_dir,
    write_into,
};
use scxml::codegen::{
    CodegenError, CodegenOptions, EngineMode, GENERATED_CODE_MIN_RUST, Namespace, generate,
    generate_engine,
};
use scxml::resolve::{IrError, IrTable};
use scxml::{ActionKind, GuardId, State, StateId, StateKind, Statechart, TransitionId, resolve};

/// The names the tests that write files give `work_dir`: their own.
const FORMAT_TEST: &str = "generated_source_is_rustfmt_clean_as_emitted";
const COMPILE_TEST: &str = "generated_source_compiles_without_warnings_as_a_library";
const EVENTS_TEST: &str = "event_variants_are_the_names_of_the_descriptors_and_each_fires_its_row";
const BARE_DEFAULT_TEST: &str =
    "a_history_state_without_a_default_enters_its_parents_default_entry";
const DEFAULT_TEST: &str = "a_history_default_enters_its_targets_and_runs_its_content_once";
const INITIAL_TEST: &str = "every_initial_target_is_entered";
const HISTORY_START_TEST: &str =
    "a_chart_that_starts_in_a_history_state_generates_and_enters_its_default";
const DEADLINE_TEST: &str = "a_driver_that_never_returns_is_killed_at_its_deadline_and_named";
const OVERRIDE_TEST: &str = "an_override_keeps_a_variant_bound_to_its_text_when_rows_swap";
const ESCAPE_TEST: &str = "chart_text_in_comments_and_literals_is_escaped_and_compiles";
const GRID_TEST: &str = "generated_source_is_rustfmt_clean_over_a_grid_of_charts";
const WRAPPED_TEST: &str = "a_module_wrapped_by_the_option_compiles_under_deny_warnings";
const EDITIONS_TEST: &str = "generated_source_compiles_under_deny_warnings_in_both_editions";
const CITE_TEST: &str = "a_transition_cites_the_line_it_was_read_from";
const DESCRIPTOR_TEST: &str = "each_action_carries_the_descriptor_of_its_ir_action";
const CUSTOM_TEST: &str =
    "a_custom_action_keeps_its_descriptor_when_an_action_is_inserted_before_it";
const IF_GUARD_TEST: &str = "an_if_descriptor_carries_the_guard_of_its_condition";
const RAISED_TEST: &str = "every_raised_name_has_an_event_variant";
const TRANSITION_TEST: &str =
    "every_row_has_one_transition_value_documented_with_its_source_event_and_targets";
const STD_ERROR_TEST: &str = "the_generated_step_error_is_a_std_error";
const FROM_ID_TEST: &str = "every_state_reads_back_from_its_id";
const ILLEGAL_TEST: &str = "each_illegal_configuration_is_refused_by_name";
const NO_TYPED_TEST: &str = "an_illegal_region_combination_has_no_typed_value";
const EXHAUSTIVE_TEST: &str =
    "a_consumer_matches_the_typed_configuration_of_parallel_checks_exhaustively";
const NO_QUORUM_TEST: &str = "a_type_without_quorum_met_does_not_implement_the_generated_guards";
const QUORUM_OF_TEST: &str = "the_module_of_new_product_approval_exposes_quorum_three_for_its_row";
const SHARED_FORMAT_TEST: &str = "shared_mode_output_is_rustfmt_clean_as_emitted";
const SHARED_COMPILE_TEST: &str = "shared_mode_output_compiles_without_warnings_as_a_library";
const SHARED_FLOOR_TEST: &str =
    "the_shared_engine_and_its_modules_compile_at_the_floor_in_both_editions";
const SHARED_MISMATCH_TEST: &str =
    "a_chart_module_and_an_engine_of_different_snapshot_forms_do_not_compile_together";
const SHARED_STEP_TEST: &str =
    "two_charts_generated_in_shared_mode_step_through_one_generic_function";
const CHILD_ENGINE_TEST: &str = "a_chart_module_whose_engine_is_its_own_child_compiles";

/// The charts the harness adds to the examples in `charts()`, counted here so
/// that a chart dropped from it turns the compile tests red.
const HARNESS_CHARTS: usize = 23;

/// The folder of the code generator's goldens.
fn golden_folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden/codegen")
}

/// The name of the golden of the chart of every form, which
/// `tests/generated_modules.rs` drives beside the interpreter.
const EVERY_FORM: &str = "every_form";

/// The examples whose golden is also generated with serde, as `serde_<name>`,
/// which `tests/generated_modules.rs` round-trips through JSON and between
/// the engines: one with parallel regions, one with history records.
const SERDE_EXAMPLES: [&str; 2] = ["parallel_checks", "history_modes"];

/// The module of the serde golden of the example `name`.
fn serde_source(name: &str) -> String {
    let opts = CodegenOptions::default()
        .with_source(format!("{name}.scxml"))
        .with_derive_serde(true);
    generate(&examples::resolved(name), &opts).expect("generated")
}

/// The charts that have a golden module: every example, by its name, then
/// the chart of every form.
fn golden_charts() -> Vec<(String, scxml::ResolvedChart)> {
    let mut charts = examples::all_resolved();
    let every_form = resolve(&examples::every_form()).expect("the chart of every form resolves");
    charts.push((EVERY_FORM.to_string(), every_form));
    charts
}

#[test]
fn golden_output_matches_for_every_example() {
    let bless = std::env::var_os("SCXML_BLESS").is_some();
    let charts = golden_charts();
    let refused: Vec<String> = charts
        .iter()
        .filter_map(|(name, ir)| {
            let path = golden_folder().join(format!("{name}.rs"));
            compare(&path, &gen_source(name, ir), Marker::Beside, bless).err()
        })
        .chain(SERDE_EXAMPLES.iter().filter_map(|name| {
            compare(
                &golden_folder().join(format!("serde_{name}.rs")),
                &serde_source(name),
                Marker::Beside,
                bless,
            )
            .err()
        }))
        .collect();
    assert!(refused.is_empty(), "{}", refused.join("\n"));
    assert_eq!(charts.len(), examples::names().len() + 1);
}

#[test]
fn every_example_has_a_codegen_golden_and_no_golden_is_orphaned() {
    // The goldens of the charts, and the one of an option.
    let expected: BTreeSet<String> = examples::names()
        .into_iter()
        .chain([EVERY_FORM.to_string()])
        .chain(SERDE_EXAMPLES.map(|name| format!("serde_{name}")))
        .collect();
    // The goldens of shared mode, in a folder of their own.
    let shared: BTreeSet<String> = shared_goldens().into_iter().map(|(name, _)| name).collect();
    let (goldens, markers, folders) = listed(&golden_folder());
    assert_eq!(
        folders,
        BTreeSet::from(["shared".to_string()]),
        "folders of goldens"
    );
    for (expected, (goldens, markers), folder) in [
        (&expected, (goldens, markers), golden_folder()),
        (&shared, shared_listed(), shared_folder()),
    ] {
        let missing: Vec<&String> = expected.difference(&goldens).collect();
        assert!(
            missing.is_empty(),
            "no golden for {missing:?} in {}; SCXML_BLESS=1 creates it unfrozen",
            folder.display()
        );
        let orphaned: Vec<&String> = goldens.difference(expected).collect();
        assert!(orphaned.is_empty(), "goldens of no chart: {orphaned:?}");
        let stray: Vec<&String> = markers.difference(&goldens).collect();
        assert!(stray.is_empty(), "markers beside no golden: {stray:?}");
    }
}

/// The goldens and markers of the shared folder, which holds no folder.
fn shared_listed() -> (BTreeSet<String>, BTreeSet<String>) {
    let (goldens, markers, folders) = listed(&shared_folder());
    assert!(
        folders.is_empty(),
        "folders in the shared goldens: {folders:?}"
    );
    (goldens, markers)
}

/// The goldens, the markers and the folders of `folder`, by stem; any other entry fails
/// the test.
fn listed(folder: &Path) -> (BTreeSet<String>, BTreeSet<String>, BTreeSet<String>) {
    let mut goldens = BTreeSet::new();
    let mut markers = BTreeSet::new();
    let mut folders = BTreeSet::new();
    let entries = std::fs::read_dir(folder)
        .unwrap_or_else(|e| panic!("{} cannot be listed: {e}", folder.display()));
    for entry in entries {
        let entry = entry.expect("an entry of the goldens' folder");
        let name = entry.file_name().to_string_lossy().into_owned();
        if entry.file_type().is_ok_and(|t| t.is_dir()) {
            folders.insert(name);
        } else if let Some(stem) = name.strip_suffix(".rs.unfrozen") {
            markers.insert(stem.to_string());
        } else if let Some(stem) = name.strip_suffix(".rs") {
            goldens.insert(stem.to_string());
        } else {
            panic!(
                "{name} in {} is neither a golden nor a marker",
                folder.display()
            );
        }
    }
    (goldens, markers, folders)
}

#[test]
fn only_a_module_with_the_snapshot_form_has_the_snapshot_mismatch_variant() {
    // `Config::restore` is the one constructor of the variant, and only the
    // snapshot form writes it.
    for name in SERDE_EXAMPLES {
        let plain = gen_source(name, &examples::resolved(name));
        assert!(
            !plain.contains("fn restore("),
            "{name}: restore without serde"
        );
        assert!(
            !plain.contains("SnapshotMismatch"),
            "{name}: the variant without serde"
        );
        let serde = serde_source(name);
        assert!(
            serde.contains("pub fn restore("),
            "{name}: no restore with serde"
        );
        assert_eq!(
            serde.matches("SnapshotMismatch {").count(),
            3,
            "{name}: variant, arm, restore"
        );
    }
}

#[test]
fn a_bless_refuses_a_frozen_codegen_golden() {
    let folder = std::env::temp_dir().join(format!(
        "a_bless_refuses_a_frozen_codegen_golden-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&folder).expect("a temporary folder");
    let frozen = folder.join("frozen.rs");
    let unfrozen = folder.join("unfrozen.rs");
    std::fs::write(&frozen, "// as blessed\n").expect("written");
    std::fs::write(&unfrozen, "// as blessed\n").expect("written");
    std::fs::write(beside(&unfrozen), format!("{MARKER}\n")).expect("written");

    let refused = compare(&frozen, "// generated now\n", Marker::Beside, true);
    assert!(
        refused.as_ref().is_err_and(|e| e.contains("is frozen")),
        "{refused:?}"
    );
    let left = std::fs::read_to_string(&frozen).expect("readable");
    let blessed = compare(&unfrozen, "// generated now\n", Marker::Beside, true);
    let rewritten = std::fs::read_to_string(&unfrozen).expect("readable");

    for file in [frozen.clone(), unfrozen.clone(), beside(&unfrozen)] {
        std::fs::remove_file(&file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    }
    std::fs::remove_dir(&folder).expect("the temporary folder is empty");

    assert_eq!(left, "// as blessed\n", "a frozen golden was changed");
    assert_eq!(blessed, Ok(()));
    assert_eq!(rewritten, "// generated now\n");
}

#[test]
fn generate_refuses_each_hostile_ir_by_name() {
    let rows = hostile_ir::hostile();
    assert!(rows.len() >= 20, "population: {} rows", rows.len());
    for row in rows {
        let (what, refusal) = (row.what, row.refusal.clone());
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::spawn(move || {
            let started = std::time::Instant::now();
            let answer = generate(&row.chart, &CodegenOptions::default());
            let _ = tx.send((answer, started.elapsed()));
        });
        let (answer, took) = rx
            .recv_timeout(std::time::Duration::from_secs(60))
            .unwrap_or_else(|e| panic!("{what}: no answer within 60 seconds ({e})"));
        assert_eq!(answer, Err(CodegenError::Ir(refusal)), "{what}");
        println!("{what}: refused in {took:?}");
    }
}

/// A document whose row on `go` names `y` beside `P`, a parallel state above
/// it, which no legal state specification holds.
const BESIDE_ITS_ANCESTOR: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s"><state id="s"><transition event="go" target="y P"/></state><parallel id="P"><state id="r1" initial="a"><state id="a"/><state id="b"/></state><state id="r2" initial="x"><state id="x"/><state id="y"/></state></parallel></scxml>"#;

#[test]
fn code_is_not_generated_for_a_target_beside_its_parallel_ancestor() {
    // `resolve` refuses the document, so no resolved chart of it reaches
    // the generator.
    let chart = scxml::parse_xml(BESIDE_ITS_ANCESTOR).expect("the document parses");
    assert_eq!(
        resolve(&chart).map(drop),
        Err(scxml::ScxmlError::IllegalTargetSet {
            state: "s".into(),
            transition: 0,
            first: "y".into(),
            second: "P".into(),
        })
    );
    // The resolved chart that holds the list, built from the row to `P`
    // with `y` added to its targets and to its entry set, which then enters
    // `x` and `y`, two children of `r2`: the generator refuses it by the
    // check's rule.
    let mut to_p = chart.clone();
    to_p.states[0].transitions[0].targets = vec!["P".into()];
    let mut ir = resolve(&to_p).expect("the row to the parallel state resolves");
    let (p, y) = (
        ir.state_id("P").expect("a state"),
        ir.state_id("y").expect("a state"),
    );
    let row = &mut ir.transitions[0];
    row.targets.push(y);
    row.exit_entry.entry.push(y);
    assert_eq!(
        generate(&ir, &CodegenOptions::default()).map(drop),
        Err(CodegenError::Ir(IrError::IllegalSet {
            state: None,
            transition: Some(TransitionId::new(0)),
            first: p,
            second: y,
        }))
    );
}

/// The livelock chart with the bound on its microsteps taken out of the
/// generated text: its driver never returns, and the harness kills it at its
/// deadline and names the chart.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_driver_that_never_returns_is_killed_at_its_deadline_and_named() {
    let ir = from_xml("livelock", LIVELOCK);
    let bounded = gen_source("livelock", &ir);
    let unbounded = bounded.replace(
        "pub const MAX_MICROSTEPS: usize = 1000;",
        "pub const MAX_MICROSTEPS: usize = usize::MAX;",
    );
    assert_ne!(unbounded, bounded, "the bound was not taken out");
    let started = std::time::Instant::now();
    let caught = std::panic::catch_unwind(|| {
        run_source(DEADLINE_TEST, "livelock_unbounded", &unbounded, "RUN 0\n")
    });
    let message = match caught {
        Ok(lines) => panic!("the driver returned: {lines:?}"),
        Err(payload) => payload.downcast::<String>().map(|m| *m).unwrap_or_default(),
    };
    assert!(
        message.contains("livelock_unbounded: the driver was killed at its deadline of 180 s"),
        "{message}"
    );
    println!("killed and named after {:?}", started.elapsed());
}

#[test]
fn generation_is_deterministic_and_ignores_source_formatting() {
    for (name, ir) in charts() {
        assert_eq!(gen_source(&name, &ir), gen_source(&name, &ir), "{name}");
    }
    let a = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
        <state id="s"><transition event="go" target="t" cond=" ok "/></state><final id="t"/></scxml>"#;
    let b = r#"<scxml initial="s" version="1.0" xmlns="http://www.w3.org/2005/07/scxml">
        <state id="s">
          <transition cond="ok" target="t" event="go"/>
        </state>
        <final id="t"/>
      </scxml>"#;
    assert_eq!(
        gen_source("x", &from_xml("a", a)),
        gen_source("x", &from_xml("b", b))
    );
}

#[test]
fn generated_source_is_rustfmt_clean_as_emitted() {
    let mut checked = 0;
    for (name, ir) in charts() {
        let serde_opts = CodegenOptions::default()
            .with_source(format!("{name}.scxml"))
            .with_derive_serde(true);
        let serde = generate(&ir, &serde_opts).unwrap_or_else(|e| panic!("serde_{name}: {e}"));
        for (label, source) in [
            (name.clone(), gen_source(&name, &ir)),
            (format!("serde_{name}"), serde),
        ] {
            let dir = work_dir(FORMAT_TEST, &label);
            let file = write_into(&dir, "fmt_check.rs", &source);
            let out = output_within(
                Command::new("rustfmt")
                    .args(["--edition", "2024", "--check"])
                    .arg(&file),
                &format!("{label}: rustfmt"),
            )
            .unwrap_or_else(|e| panic!("{e}"));
            assert!(
                out.status.success(),
                "{label}: rustfmt would change the output:\n{}",
                String::from_utf8_lossy(&out.stdout)
            );
            checked += 1;
        }
    }
    // Every chart of the harness, without serde and with it.
    assert_eq!(checked, 2 * charts().len());
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_source_compiles_without_warnings_as_a_library() {
    let mut compiled = 0;
    let every_form = golden_charts().pop().expect("the chart of every form");
    for (name, ir) in charts().into_iter().chain([every_form]) {
        let dir = work_dir(COMPILE_TEST, &name);
        let file = write_into(&dir, "chart.rs", &gen_source(&name, &ir));
        let out = output_within(
            rustc()
                .args([
                    "--crate-type=lib",
                    "--edition=2024",
                    "-D",
                    "warnings",
                    "--emit=metadata",
                ])
                .arg("--out-dir")
                .arg(&dir)
                .arg(&file),
            &format!("{name}: rustc"),
        )
        .unwrap_or_else(|e| panic!("{e}"));
        assert!(
            out.status.success(),
            "{name} does not compile:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        compiled += 1;
    }
    // The examples, the charts of the harness and the chart of every form.
    assert_eq!(compiled, examples::names().len() + HARNESS_CHARTS + 1);
}

/// A position as the `u32` of an id.
fn position(i: usize) -> u32 {
    u32::try_from(i).expect("a small chart")
}

#[test]
fn a_chart_that_cannot_be_generated_is_refused_by_name() {
    let refused =
        |ir: &scxml::ResolvedChart| generate(ir, &CodegenOptions::default()).expect_err("refused");
    let chart = from_xml("livelock", LIVELOCK);

    // The chart's initial list names a position past the states.
    let mut ir = chart.clone();
    ir.initial = vec![StateId::new(position(ir.states.len()))];
    assert_eq!(
        refused(&ir),
        CodegenError::Ir(IrError::Initial { state: None })
    );

    // A row names a guard past the guard table.
    let mut ir = chart.clone();
    let past = position(ir.guards.len());
    ir.transitions[0].guard_id = Some(GuardId::new(past));
    let err = refused(&ir);
    assert_eq!(
        err,
        CodegenError::Ir(IrError::OutOfRange {
            table: IrTable::Guards,
            index: past,
            state: None,
            transition: Some(TransitionId::new(0)),
        })
    );
    assert!(
        err.to_string().starts_with("invalid resolved chart"),
        "{err}"
    );

    // A state is its own parent.
    let mut ir = chart.clone();
    ir.states[1].parent = Some(StateId::new(1));
    assert_eq!(
        refused(&ir),
        CodegenError::Ir(IrError::ParentOrder {
            state: StateId::new(1)
        })
    );

    // An atomic state turned compound, with no child.
    let mut ir = chart;
    ir.states[0].kind = StateKind::Compound;
    assert_eq!(
        refused(&ir),
        CodegenError::Ir(IrError::Kind {
            state: StateId::new(0)
        })
    );
}

/// The chart's initial names the history state `h`, which writes no
/// transition: the generated module starts in `h`'s parent and its default
/// entry, as Appendix D's addDescendantStatesToEnter replaces `h`.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_chart_that_starts_in_a_history_state_generates_and_enters_its_default() {
    let ir = from_xml(
        "history_start",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="h">
             <state id="p" initial="a"><history id="h"/><state id="a"/></state>
           </scxml>"#,
    );
    let lines = run_generated(HISTORY_START_TEST, "history_start", &ir, "RUN 0\n");
    assert_eq!(lines, ["OK active=p,a history= actions="]);
}

#[test]
fn the_sequential_charts_get_an_exhaustive_transition_and_the_others_do_not() {
    let emitted: Vec<(String, bool)> = charts()
        .into_iter()
        .map(|(n, ir)| {
            let has = gen_source(&n, &ir).contains("pub fn transition<G: Guards>");
            (n, has)
        })
        .collect();
    let expect = |name: &str| emitted.iter().find(|e| e.0 == name).expect("chart").1;
    for sequential in [
        "document_lifecycle",
        "new_product_approval",
        "settlement",
        "one_row",
        "no_rows",
    ] {
        assert!(expect(sequential), "{sequential}");
    }
    for other in [
        "history_modes",
        "parallel_checks",
        "onboarding_approval",
        "synthetic",
        "bare_history",
        "initial_history",
        "region_default",
        "region_default_wide",
        "default_path",
    ] {
        assert!(!expect(other), "{other}");
    }
}

#[test]
fn every_transition_is_written_once() {
    for (name, ir) in charts() {
        let source = gen_source(&name, &ir);
        let written = source.matches("Row {").count() - source.matches("struct Row {").count();
        assert_eq!(written, ir.transitions.len(), "{name}");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn event_variants_are_the_names_of_the_descriptors_and_each_fires_its_row() {
    let ir = from_xml(
        "events",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
             <state id="s">
               <transition event="stop other.event" target="t"/>
               <transition event="error.*" target="e"/>
               <transition event="*" target="w"/>
             </state>
             <state id="t"/>
             <state id="e"><transition event="error" target="s"/></state>
             <final id="w"/>
           </scxml>"#,
    );
    let source = gen_source("events", &ir);
    assert!(
        source.contains(r#"    const BY_NAME: &[&str] = &["error", "other.event", "stop"];"#),
        "{source}"
    );
    let names: Vec<&str> = source
        .lines()
        .find_map(|l| l.trim().strip_prefix("const NAME_OF: &[&str] = &["))
        .and_then(|l| l.strip_suffix("];"))
        .expect("the names of the events")
        .split(", ")
        .collect();
    assert_eq!(names.len(), 3, "{names:?}");
    for name in names {
        assert!(
            !name.contains(char::is_whitespace) && !name.contains('*'),
            "{name}"
        );
    }

    // From `s`: each event, in a run of its own, then `transition` for each
    // variant.
    let steps = [
        ("stop", "t"),
        ("other.event", "t"),
        ("error.send", "e"),
        ("no_such_event", "w"),
        ("error", "e"),
    ];
    let mut script = String::new();
    for (event, _) in steps {
        script.push_str(&format!("RUN 0\n{event}\n"));
    }
    let asks = [("stop", "t"), ("error", "e"), ("other.event", "t")];
    for (event, _) in asks {
        script.push_str(&format!("T 0 s {event}\n"));
    }
    let lines = run_generated(EVENTS_TEST, "events", &ir, &script);
    assert_eq!(lines.len(), 2 * steps.len() + asks.len(), "{lines:?}");
    for (n, (event, reached)) in steps.iter().enumerate() {
        assert_eq!(lines[2 * n], "OK active=s history= actions=", "{event}");
        assert_eq!(
            lines[2 * n + 1],
            format!("OK active={reached} history= actions="),
            "{event}"
        );
    }
    for (n, (event, reached)) in asks.iter().enumerate() {
        assert_eq!(
            lines[2 * steps.len() + n],
            *reached,
            "transition for {event}"
        );
    }
}

/// A chart that starts in `paused`, whose `resume` enters the history state
/// `hist` of `main`; `history` is the history element.
fn paused_chart(name: &str, history: &str) -> scxml::ResolvedChart {
    from_xml(
        name,
        &format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="paused">
                 <state id="main" initial="a">
                   {history}
                   <state id="a"/>
                   <state id="b"/>
                   <transition event="pause" target="paused"/>
                 </state>
                 <state id="paused"><transition event="resume" target="hist"/></state>
               </scxml>"#
        ),
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_history_state_without_a_default_enters_its_parents_default_entry() {
    for (name, history) in [
        ("shallow", r#"<history id="hist"/>"#),
        ("deep", r#"<history id="hist" type="deep"/>"#),
    ] {
        let ir = paused_chart(name, history);
        let lines = run_generated(BARE_DEFAULT_TEST, name, &ir, "RUN 0\nresume\n");
        assert_eq!(
            lines,
            [
                "OK active=paused history= actions=",
                "OK active=main,a history= actions=",
            ],
            "{name}"
        );
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_history_default_enters_its_targets_and_runs_its_content_once() {
    let ir = paused_chart(
        "defaulted",
        r#"<history id="hist"><transition target="b"><raise event="restored"/></transition></history>"#,
    );
    let raise = ir
        .actions
        .iter()
        .position(|a| matches!(a.kind, ActionKind::Raise { .. }))
        .expect("the raise is in the action table");
    let lines = run_generated(
        DEFAULT_TEST,
        "defaulted",
        &ir,
        "RUN 0\nresume\npause\nresume\n",
    );
    assert_eq!(
        lines,
        [
            "OK active=paused history= actions=".to_string(),
            format!("OK active=main,b history= actions=transition:{raise}:hist"),
            "OK active=paused history=hist:b actions=".to_string(),
            "OK active=main,b history=hist:b actions=".to_string(),
        ]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn every_initial_target_is_entered() {
    let region = |id: &str, first: &str, second: &str| {
        State::compound(id, first, vec![State::atomic(first), State::atomic(second)])
    };
    let parallel = State::parallel(
        "p",
        vec![region("r1", "a1", "b1"), region("r2", "a2", "b2")],
    );

    let chart = Statechart::new("p", vec![parallel.clone()]).with_initial(["b1", "b2"]);
    let ir = resolve(&chart).expect("the chart resolves");
    let lines = run_generated(INITIAL_TEST, "chart_list", &ir, "RUN 0\n");
    assert_eq!(lines, ["OK active=p,r1,b1,r2,b2 history= actions="]);

    let compound = State::compound("c", "b1", vec![parallel]).with_initial(["b1", "b2"]);
    let chart = Statechart::new("c", vec![compound]);
    let ir = resolve(&chart).expect("the chart resolves");
    let lines = run_generated(INITIAL_TEST, "state_list", &ir, "RUN 0\n");
    assert_eq!(lines, ["OK active=c,p,r1,b1,r2,b2 history= actions="]);
}

#[test]
fn each_test_writes_into_a_directory_of_its_own() {
    let compiled = work_dir(COMPILE_TEST, "settlement");
    for driven in [
        EVENTS_TEST,
        BARE_DEFAULT_TEST,
        DEFAULT_TEST,
        INITIAL_TEST,
        HISTORY_START_TEST,
        DEADLINE_TEST,
        OVERRIDE_TEST,
        ESCAPE_TEST,
        GRID_TEST,
        WRAPPED_TEST,
        EDITIONS_TEST,
        CITE_TEST,
        DESCRIPTOR_TEST,
        CUSTOM_TEST,
        IF_GUARD_TEST,
        RAISED_TEST,
        TRANSITION_TEST,
        STD_ERROR_TEST,
        NO_QUORUM_TEST,
        QUORUM_OF_TEST,
        FROM_ID_TEST,
        ILLEGAL_TEST,
        NO_TYPED_TEST,
        EXHAUSTIVE_TEST,
        SHARED_FORMAT_TEST,
        SHARED_COMPILE_TEST,
        SHARED_FLOOR_TEST,
        SHARED_MISMATCH_TEST,
        SHARED_STEP_TEST,
    ] {
        assert_ne!(compiled, work_dir(driven, "settlement"), "{driven}");
    }
    assert_ne!(compiled, work_dir(FORMAT_TEST, "settlement"));
}

// ── Identifiers ──────────────────────────────────────────────────────────────

/// The refusal of `second`, which gives `ident` as `first` does.
fn collision(namespace: Namespace, ident: &str, first: &str, second: &str) -> CodegenError {
    CodegenError::NameCollision {
        namespace,
        ident: ident.into(),
        first: first.into(),
        second: second.into(),
    }
}

/// A chart of the atomic states `ids`, in that order, the first initial.
fn of_states(ids: &[&str]) -> scxml::ResolvedChart {
    let states = ids.iter().map(|id| State::atomic(*id)).collect();
    resolve(&Statechart::new(ids[0], states)).expect("the chart resolves")
}

/// A chart of the compound states `ids`, each holding one atomic state and
/// running an entry action when `entry`, an exit action otherwise.
fn of_compounds(ids: &[&str], entry: bool) -> scxml::ResolvedChart {
    let states = ids
        .iter()
        .enumerate()
        .map(|(n, id)| {
            let leaf = format!("leaf{n}");
            let mut s = State::compound(*id, leaf.as_str(), vec![State::atomic(leaf.as_str())]);
            let action = scxml::Action::raise("noted");
            if entry {
                s.on_entry.push(action);
            } else {
                s.on_exit.push(action);
            }
            s
        })
        .collect();
    resolve(&Statechart::new(ids[0], states)).expect("the chart resolves")
}

#[test]
fn two_texts_that_give_one_identifier_are_refused_by_name() {
    let plain = CodegenOptions::default();
    // Two guards, then two events, that give one identifier.
    let guards = from_xml(
        "guards",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
             <state id="s">
               <transition event="go" cond="ready" target="t"/>
               <transition event="go" cond="!ready" target="u"/>
             </state>
             <state id="t"/><state id="u"/>
           </scxml>"#,
    );
    assert_eq!(
        generate(&guards, &plain),
        Err(collision(Namespace::Guard, "Ready", "ready", "!ready"))
    );
    let events = from_xml(
        "events",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
             <state id="s">
               <transition event="order_cancel" target="t"/>
               <transition event="order.cancel" target="t"/>
             </state>
             <state id="t"/>
           </scxml>"#,
    );
    let refused = generate(&events, &plain).expect_err("refused");
    assert_eq!(
        refused,
        collision(
            Namespace::Event,
            "OrderCancel",
            "order.cancel",
            "order_cancel"
        )
    );
    let message = refused.to_string();
    assert!(
        message.contains(r#""order.cancel""#)
            && message.contains(r#""order_cancel""#)
            && message.contains("CodegenOptions::with_event_name"),
        "{message}"
    );

    // Texts that differ only in the case of a word in capitals, as states,
    // in either order.
    for (first, second, ident) in [
        ("IDLE", "Idle", "Idle"),
        ("Idle", "IDLE", "Idle"),
        ("ORDER_PLACED", "OrderPlaced", "OrderPlaced"),
        ("OrderPlaced", "ORDER_PLACED", "OrderPlaced"),
    ] {
        assert_eq!(
            generate(&of_states(&[first, second]), &plain),
            Err(collision(Namespace::State, ident, first, second)),
            "{first} {second}"
        );
        let named = plain.clone().with_state_name(second, "Other");
        let source = generate(&of_states(&[first, second]), &named).expect("named apart");
        assert!(
            source.contains(&format!("    {ident},")) && source.contains("    Other,"),
            "{first} {second}"
        );
    }
    // ... and as compound states, which name only their entry or exit
    // constants.
    for (entry, namespace, prefix) in [
        (true, Namespace::EntryConstant, "ENTRY"),
        (false, Namespace::ExitConstant, "EXIT"),
    ] {
        for (first, second, constant) in [
            ("IDLE", "Idle", "IDLE"),
            ("ORDER_PLACED", "OrderPlaced", "ORDER_PLACED"),
        ] {
            let ir = of_compounds(&[first, second], entry);
            let ident = format!("{prefix}_{constant}");
            assert_eq!(
                generate(&ir, &plain),
                Err(collision(namespace, &ident, first, second)),
                "{first} {second}"
            );
            let named = plain.clone().with_state_name(second, "Other");
            let source = generate(&ir, &named).expect("named apart");
            assert!(
                source.contains(&format!("pub const {ident}: &[usize]"))
                    && source.contains(&format!("pub const {prefix}_OTHER: &[usize]")),
                "{first} {second}"
            );
        }
    }
}

/// Two guarded rows of `s` on `go`, `ready` first unless `swapped`.
fn guarded_rows(swapped: bool) -> scxml::ResolvedChart {
    let rows = [
        r#"<transition event="go" cond="ready" target="t"/>"#,
        r#"<transition event="go" cond="!ready" target="u"/>"#,
    ];
    let (a, b) = if swapped {
        (rows[1], rows[0])
    } else {
        (rows[0], rows[1])
    };
    from_xml(
        "guarded_rows",
        &format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
                 <state id="s">{a}{b}</state><state id="t"/><state id="u"/>
               </scxml>"#
        ),
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn an_override_keeps_a_variant_bound_to_its_text_when_rows_swap() {
    let named = CodegenOptions::default()
        .with_guard_name("ready", "Ready")
        .with_guard_name("!ready", "NotReady");
    for swapped in [false, true] {
        let ir = guarded_rows(swapped);
        // The guard table follows the rows, so the swap moves the texts.
        let first = if swapped { "!ready" } else { "ready" };
        assert_eq!(ir.guards[0].as_str(), first);
        let source = generate(&ir, &named).expect("named apart");
        let (all, texts) = if swapped {
            ("Guard::NotReady, Guard::Ready", r#""!ready", "ready""#)
        } else {
            ("Guard::Ready, Guard::NotReady", r#""ready", "!ready""#)
        };
        assert!(
            source.contains(&format!("pub const ALL: &[Guard] = &[{all}];")),
            "{swapped}"
        );
        assert!(
            source.contains(&format!("const TEXT_OF: &[&str] = &[{texts}];")),
            "{swapped}"
        );
        let name = if swapped { "swapped" } else { "in_order" };
        let dir = work_dir(OVERRIDE_TEST, name);
        let file = write_into(&dir, "chart.rs", &source);
        let out = output_within(
            rustc()
                .args(["--crate-type=lib", "--edition=2024", "-D", "warnings"])
                .args(["--emit=metadata", "--out-dir"])
                .arg(&dir)
                .arg(&file),
            &format!("{name}: rustc"),
        )
        .unwrap_or_else(|e| panic!("{e}"));
        assert!(
            out.status.success(),
            "{name} does not compile:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn a_text_without_an_ascii_identifier_is_refused_unless_an_override_names_it() {
    // A letter beyond ASCII, punctuation only, and texts that give `ALL` and
    // `Self`, each beside an ordinary state.
    for text in ["\u{e9}tat", "--", "A_L_L", "SELF"] {
        let ir = of_states(&["first", text]);
        let refused = generate(&ir, &CodegenOptions::default()).expect_err("refused");
        assert_eq!(
            refused,
            CodegenError::NoIdentifier {
                namespace: Namespace::State,
                text: text.into()
            },
            "{text:?}"
        );
        assert!(
            refused
                .to_string()
                .contains("CodegenOptions::with_state_name"),
            "{refused}"
        );
        let named = CodegenOptions::default().with_state_name(text, "Named");
        let source = generate(&ir, &named).expect("named by the override");
        assert!(source.contains("    Named,"), "{text:?}");
    }
    // `ALL` itself is a word in capitals and gives `All`.
    let source =
        generate(&of_states(&["first", "ALL"]), &CodegenOptions::default()).expect("ALL gives All");
    assert!(source.contains("    All,"));
    // The same rule for an event and a guard.
    let ir = from_xml(
        "odd_texts",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
             <state id="s"><transition event="--" cond="&#xe9;t&#xe9;" target="t"/></state>
             <state id="t"/>
           </scxml>"#,
    );
    assert_eq!(
        generate(&ir, &CodegenOptions::default()),
        Err(CodegenError::NoIdentifier {
            namespace: Namespace::Event,
            text: "--".into()
        })
    );
    let events_named = CodegenOptions::default().with_event_name("--", "Dashes");
    assert_eq!(
        generate(&ir, &events_named),
        Err(CodegenError::NoIdentifier {
            namespace: Namespace::Guard,
            text: "\u{e9}t\u{e9}".into()
        })
    );
    let both = events_named.with_guard_name("\u{e9}t\u{e9}", "Summer");
    let source = generate(&ir, &both).expect("named by the overrides");
    assert!(source.contains("    Dashes,") && source.contains("    Summer,"));
}

#[test]
fn an_override_that_is_not_an_identifier_is_refused() {
    let ir = of_states(&["first", "second"]);
    for ident in [
        "",
        "second",
        "9th",
        "Has_Underscore",
        "Self",
        "ALL",
        "\u{c9}tat",
    ] {
        assert_eq!(
            generate(
                &ir,
                &CodegenOptions::default().with_state_name("second", ident)
            ),
            Err(CodegenError::InvalidOverride {
                namespace: Namespace::State,
                ident: ident.into()
            }),
            "{ident:?}"
        );
    }
    // The refusal says what an override must be, in one sentence.
    let message = generate(
        &ir,
        &CodegenOptions::default().with_state_name("second", "Self"),
    )
    .expect_err("refused")
    .to_string();
    assert!(
        message.ends_with("letters and digits, other than `Self` and `ALL`"),
        "{message}"
    );
    // An override that gives a name another text gives collides.
    assert_eq!(
        generate(
            &ir,
            &CodegenOptions::default().with_state_name("second", "First")
        ),
        Err(collision(Namespace::State, "First", "first", "second"))
    );
}

#[test]
fn eighteen_thousand_punctuation_names_are_refused_at_the_first() {
    // 18,000 distinct ids of ten separators each, within the most states the
    // generator serves.
    let marks = ['-', '.', '_'];
    let ids: Vec<String> = (0..18_000usize)
        .map(|n| {
            (0..10)
                .map(|digit| marks[(n / 3usize.pow(digit)) % 3])
                .collect()
        })
        .collect();
    let first = ids[0].clone();
    let states = ids.iter().map(|id| State::atomic(id.as_str())).collect();
    let ir = resolve(&Statechart::new(first.as_str(), states)).expect("the chart resolves");
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let started = std::time::Instant::now();
        let answer = generate(&ir, &CodegenOptions::default());
        let _ = tx.send((answer, started.elapsed()));
    });
    let (answer, took) = rx
        .recv_timeout(std::time::Duration::from_secs(60))
        .unwrap_or_else(|e| panic!("no answer within 60 seconds ({e})"));
    assert_eq!(
        answer.map(|source| source.len()),
        Err(CodegenError::NoIdentifier {
            namespace: Namespace::State,
            text: first.as_str().into()
        })
    );
    println!("refused in {took:?}");
}

// ── Escaping ─────────────────────────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn chart_text_in_comments_and_literals_is_escaped_and_compiles() {
    // A backtick, the end of a block comment, a quote, a backslash, CR, LF,
    // the line separator and the right-to-left override, in the chart's
    // name, the source label and a guard text; the state id, which `resolve`
    // refuses with XML white space, holds all but CR and LF, and the event
    // name, which white space would split, all but the three breaks.
    let odd = "a`b*/\"c\\d\re\nf\u{2028}g\u{202e}h";
    let odd_id = "a`b*/\"c\\d\u{2028}g\u{202e}h";
    let odd_event = "a`b*/\"c\\d\u{202e}h";
    let state = format!("s{odd_id}");
    let guard = format!("g{odd}");
    let event = format!("e{odd_event}");
    let mut first = State::atomic(state.as_str());
    first
        .transitions
        .push(scxml::Transition::new(event.as_str(), "t").with_guard(guard.as_str()));
    let chart = Statechart::new(state.as_str(), vec![first, State::atomic("t")])
        .with_name(format!("chart {odd}"));
    let ir = resolve(&chart).expect("the chart resolves");
    let opts = CodegenOptions::default()
        .with_source(format!("source {odd}.scxml"))
        .with_state_name(state.as_str(), "Odd")
        .with_event_name(event.as_str(), "OddEvent")
        .with_guard_name(guard.as_str(), "OddGuard");
    let source = generate(&ir, &opts).expect("named by the overrides");

    // No character beyond ASCII anywhere, and no chart backtick in a
    // comment: each comment's backticks are the generator's own, in pairs.
    assert!(source.is_ascii(), "a character beyond ASCII was written");
    for line in source.lines().filter(|l| l.trim_start().starts_with("//")) {
        assert_eq!(line.matches('`').count() % 2, 0, "{line}");
        assert!(!line.contains('\r'), "{line}");
    }
    assert!(source.contains(r#"/// The state `sa\u{60}b*/\"c\\d\u{2028}g\u{202e}h`."#));
    assert!(source.contains(r#""sa\u{60}b*/\"c\\d\u{2028}g\u{202e}h""#));

    let dir = work_dir(ESCAPE_TEST, "odd");
    let file = write_into(&dir, "chart.rs", &source);
    let compiled = output_within(
        rustc()
            .args(["--crate-type=lib", "--edition=2024", "-D", "warnings"])
            .args(["--emit=metadata", "--out-dir"])
            .arg(&dir)
            .arg(&file),
        "odd: rustc",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        compiled.status.success(),
        "odd does not compile:\n{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let rustdoc = std::env::var_os("RUSTDOC").unwrap_or_else(|| "rustdoc".into());
    let documented = output_within(
        Command::new(rustdoc)
            .args(["--crate-type=lib", "--edition=2024", "-D", "warnings", "-o"])
            .arg(dir.join("doc"))
            .arg(&file),
        "odd: rustdoc",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        documented.status.success(),
        "odd does not document:\n{}",
        String::from_utf8_lossy(&documented.stderr)
    );
}

// ── Layout ───────────────────────────────────────────────────────────────────

/// A text of `len` characters, or of as few as its tag takes: `prefix`,
/// then `n` in letters but for the first of one character, then `x` up to
/// `len`, so that each `n` gives its own identifier.
fn grid_text(prefix: char, n: usize, len: usize) -> String {
    let mut text = prefix.to_string();
    if n == 0 && len == 1 {
        return text;
    }
    let mut k = n;
    loop {
        text.push(char::from(b'a' + u8::try_from(k % 26).expect("a letter")));
        k /= 26;
        if k == 0 {
            break;
        }
    }
    while text.len() < len {
        text.push('x');
    }
    text
}

/// `n` states in a ring, each with the names, events and guards of `len`
/// characters: a row to the next state, a guarded row back to itself and a
/// guarded row without a target, and a raise on entry and on exit.
fn grid_ring(len: usize, n: usize, name: &str) -> scxml::ResolvedChart {
    let id = |k: usize| grid_text('s', k % n, len);
    let event = |k: usize| grid_text('e', k % n, len);
    let guard = |k: usize| grid_text('g', k % n, len);
    let states = (0..n)
        .map(|k| {
            let mut s = State::atomic(id(k).as_str());
            s.transitions.push(scxml::Transition::new(
                event(k).as_str(),
                id(k + 1).as_str(),
            ));
            s.transitions.push(
                scxml::Transition::new(event(k + 1).as_str(), id(k).as_str())
                    .with_guard(guard(k).as_str()),
            );
            let mut stay = scxml::Transition::new(event(k).as_str(), id(k).as_str())
                .with_guard(guard(k + 1).as_str());
            stay.targets.clear();
            s.transitions.push(stay);
            s.on_entry.push(scxml::Action::raise(event(k + 1).as_str()));
            s.on_exit.push(scxml::Action::raise(event(k).as_str()));
            s
        })
        .collect();
    let chart = Statechart::new(id(0).as_str(), states).with_name(name);
    resolve(&chart).expect("the ring resolves")
}

/// A parallel state of `n` regions, one at least, each of two states with
/// names of `len` characters, beside a state that enters the parallel
/// state's history child, whose default names every region.
fn grid_regions(len: usize, n: usize) -> scxml::ResolvedChart {
    let first = |k: usize| grid_text('a', k, len);
    let second = |k: usize| grid_text('b', k, len);
    let mut regions: Vec<State> = (0..n)
        .map(|k| {
            let mut a = State::atomic(first(k).as_str());
            a.transitions.push(
                scxml::Transition::new(grid_text('e', k, len).as_str(), second(k).as_str())
                    .with_guard(grid_text('g', k, len).as_str()),
            );
            State::compound(
                grid_text('r', k, len).as_str(),
                first(k).as_str(),
                vec![a, State::atomic(second(k).as_str())],
            )
        })
        .collect();
    let mut history = State::history(grid_text('h', 0, len).as_str(), scxml::HistoryKind::Shallow);
    let mut default = scxml::Transition::eventless(grid_text('r', 0, len).as_str());
    default.targets = (0..n).map(|k| grid_text('r', k, len).into()).collect();
    default
        .actions
        .push(scxml::Action::raise(grid_text('d', 0, len).as_str()));
    history.transitions.push(default);
    regions.push(history);
    regions.push(State::history(
        grid_text('h', 1, len).as_str(),
        scxml::HistoryKind::Deep,
    ));
    let mut parallel = State::parallel(grid_text('q', 0, len).as_str(), regions);
    parallel
        .on_entry
        .push(scxml::Action::raise(grid_text('i', 0, len).as_str()));
    parallel.transitions.push(scxml::Transition::new(
        "out",
        grid_text('o', 0, len).as_str(),
    ));
    let mut outside = State::atomic(grid_text('o', 0, len).as_str());
    outside.transitions.push(scxml::Transition::new(
        "back",
        grid_text('h', 0, len).as_str(),
    ));
    outside.transitions.push(scxml::Transition::new(
        "deep",
        grid_text('h', 1, len).as_str(),
    ));
    let chart = Statechart::new(grid_text('o', 0, len).as_str(), vec![outside, parallel]);
    resolve(&chart).expect("the regions resolve")
}

#[test]
fn generated_source_is_rustfmt_clean_over_a_grid_of_charts() {
    let dir = work_dir(GRID_TEST, "grid");
    let mut files = Vec::new();
    let mut write = |label: String, ir: &scxml::ResolvedChart, opts: CodegenOptions| {
        let source = generate(ir, &opts).unwrap_or_else(|e| panic!("{label}: {e}"));
        files.push(write_into(&dir, &format!("{label}.rs"), &source));
    };
    // Names of 1 to 80 characters, around the widths where a line breaks;
    // 1 to 40 states, events and guards; 1 to 40 regions, whose history
    // default names a state in each.
    let lengths = [
        1, 2, 8, 9, 10, 11, 40, 63, 64, 66, 68, 70, 72, 74, 76, 78, 80,
    ];
    for len in lengths {
        for n in [1, 2, 9, 40] {
            let label = format!("ring_{len}_{n}");
            write(
                label.clone(),
                &grid_ring(len, n, &label),
                CodegenOptions::default(),
            );
            write(
                format!("regions_{len}_{n}"),
                &grid_regions(len, n),
                CodegenOptions::default(),
            );
        }
    }
    // An empty name, odd names and a long source label.
    for (k, name) in ["", " ", "\"quoted\" \\ back", "a`b", &"long ".repeat(40)]
        .into_iter()
        .enumerate()
    {
        let opts = CodegenOptions::default().with_source(format!("{name}.scxml"));
        write(format!("named_{k}"), &grid_ring(8, 2, name), opts);
    }
    let started = std::time::Instant::now();
    let out = output_within(
        Command::new("rustfmt")
            .args(["--edition", "2024", "--check"])
            .args(&files),
        "the grid: rustfmt",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let diff = String::from_utf8_lossy(&out.stdout);
    // rustfmt writes `Diff in <path>:<line>:` before each hunk it would
    // change, so the files are the distinct paths of those lines.
    let changed: BTreeSet<&str> = diff
        .lines()
        .filter_map(|l| l.strip_prefix("Diff in "))
        .map(|l| {
            let l = l.trim_end_matches(':');
            l.rsplit_once(':').map_or(l, |(path, _)| path)
        })
        .collect();
    assert!(
        out.status.success(),
        "rustfmt would change {} of {} files, in {} hunks:\n{}",
        changed.len(),
        files.len(),
        diff.matches("Diff in ").count(),
        diff.chars().take(6000).collect::<String>()
    );
    println!(
        "{} files rustfmt-clean in {:?}",
        files.len(),
        started.elapsed()
    );
}

// ── Lint-clean output ────────────────────────────────────────────────────────

/// The charts of the harness and the chart of every form.
fn every_chart() -> Vec<(String, scxml::ResolvedChart)> {
    let mut charts = charts();
    charts.push(golden_charts().pop().expect("the chart of every form"));
    charts
}

/// Run `command`, a compiler or rustfmt on the chart `name`, and fail the
/// test with its output unless it succeeds.
fn succeeds(command: &mut Command, what: &str) {
    let out = output_within(command, what).unwrap_or_else(|e| panic!("{e}"));
    assert!(
        out.status.success(),
        "{what} fails:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_module_wrapped_by_the_option_compiles_under_deny_warnings() {
    for (name, ir) in every_chart() {
        let opts = CodegenOptions::default()
            .with_source(format!("{name}.scxml"))
            .with_module("chart_tables");
        let source = generate(&ir, &opts).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert!(source.contains("\npub mod chart_tables {\n"), "{name}");
        assert!(source.ends_with("\n}\n"), "{name}");
        let dir = work_dir(WRAPPED_TEST, &name);
        let file = write_into(&dir, "chart.rs", &source);
        // A binary that denies warnings and uses none of the module's items:
        // each item a caller may leave unused says so.
        let holder = write_into(
            &dir,
            "holder.rs",
            "#![deny(warnings)]\nmod holder {\n    include!(\"chart.rs\");\n}\nfn main() {}\n",
        );
        succeeds(
            rustc()
                .args([
                    "--edition=2024",
                    "--crate-type=bin",
                    "--emit=metadata",
                    "--out-dir",
                ])
                .arg(&dir)
                .arg(&holder),
            &format!("{name}: rustc of the holder"),
        );
        succeeds(
            Command::new("rustfmt")
                .args(["--edition", "2024", "--check"])
                .arg(&file),
            &format!("{name}: rustfmt of the wrapped module"),
        );
    }
    let ir = from_xml("livelock", LIVELOCK);
    for refused in ["", "Tables", "9tables", "chart-tables", "match", "self"] {
        assert_eq!(
            generate(&ir, &CodegenOptions::default().with_module(refused)),
            Err(CodegenError::InvalidOverride {
                namespace: Namespace::Module,
                ident: refused.into()
            }),
            "{refused:?}"
        );
    }
}

#[test]
fn the_header_names_the_floor_the_crate_exports() {
    let line = format!(
        "// rust:        {GENERATED_CODE_MIN_RUST} or later, edition 2021 or 2024; the standard \
         library only"
    );
    for (name, ir) in every_chart() {
        let source = gen_source(&name, &ir);
        let header: Vec<&str> = source.lines().take_while(|l| l.starts_with("//")).collect();
        assert!(header.contains(&line.as_str()), "{name}: {header:?}");
    }
    let parts: Vec<&str> = GENERATED_CODE_MIN_RUST.split('.').collect();
    assert_eq!(parts.len(), 3, "{GENERATED_CODE_MIN_RUST}");
    assert!(parts.iter().all(|p| p.parse::<u32>().is_ok()));
}

#[test]
fn the_header_of_a_module_deriving_serde_names_serde() {
    let line = format!(
        "// rust:        {GENERATED_CODE_MIN_RUST} or later, edition 2021 or 2024; the standard \
         library and serde with its derive feature"
    );
    for name in SERDE_EXAMPLES {
        let source = serde_source(name);
        let header: Vec<&str> = source.lines().take_while(|l| l.starts_with("//")).collect();
        assert!(header.contains(&line.as_str()), "{name}: {header:?}");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_source_compiles_under_deny_warnings_in_both_editions() {
    let mut compiled = 0;
    for (name, ir) in every_chart() {
        let dir = work_dir(EDITIONS_TEST, &name);
        let file = write_into(&dir, "chart.rs", &gen_source(&name, &ir));
        for edition in ["2021", "2024"] {
            succeeds(
                rustc()
                    .arg(format!("--edition={edition}"))
                    .args(["--crate-type=lib", "--emit=metadata", "-D", "warnings"])
                    .arg("--out-dir")
                    .arg(&dir)
                    .arg(&file),
                &format!("{name}: rustc, edition {edition}"),
            );
            compiled += 1;
        }
    }
    assert_eq!(compiled, 2 * (examples::names().len() + HARNESS_CHARTS + 1));
}

// ── The size of the output, follow-ups and citations ─────────────────────────

/// A chain of `n` states, each taking its own event to the next, the last
/// back to the first, inside a compound state whose wildcard row every
/// state inherits.
fn chain_under_a_wildcard(n: usize) -> scxml::ResolvedChart {
    let states = (0..n)
        .map(|k| {
            let mut s = State::atomic(format!("s{k}").as_str());
            s.transitions.push(scxml::Transition::new(
                format!("e{k}").as_str(),
                format!("s{}", (k + 1) % n).as_str(),
            ));
            s
        })
        .collect();
    let mut top = State::compound("top", "s0", states);
    top.transitions.push(scxml::Transition::new("*", "s0"));
    resolve(&Statechart::new("top", vec![top])).expect("the chain resolves")
}

#[test]
fn a_chain_under_a_root_wildcard_generates_output_linear_in_its_states() {
    let mut per_state = Vec::new();
    for n in [500, 2_000] {
        let ir = chain_under_a_wildcard(n);
        assert_eq!(ir.events.len(), n);
        let source = generate(&ir, &CodegenOptions::default()).expect("generated");
        assert!(source.contains("pub fn transition_with_actions"), "{n}");
        per_state.push(source.len() / n);
        println!(
            "{n} states: {} bytes, {} a state",
            source.len(),
            source.len() / n
        );
    }
    // Bounded by one constant at both sizes: an arm for each state and
    // event would give some 30 bytes a state for each event.
    for bytes in &per_state {
        assert!(*bytes <= 2_000, "{per_state:?} bytes a state");
    }
    // Longer names at the larger size, the engine spread over more states.
    assert!(per_state[1] * 10 <= per_state[0] * 11, "{per_state:?}");
}

#[test]
fn output_past_the_bound_is_refused_as_too_large() {
    let ir = from_xml("livelock", LIVELOCK);
    let size = generate(&ir, &CodegenOptions::default())
        .expect("generated")
        .len();
    let at = CodegenOptions::default().with_max_output_bytes(size);
    assert_eq!(generate(&ir, &at).map(|s| s.len()), Ok(size));
    let under = CodegenOptions::default().with_max_output_bytes(size - 1);
    let refused = generate(&ir, &under).expect_err("refused");
    assert_eq!(
        refused,
        CodegenError::TooLarge {
            bytes: size,
            limit: size - 1
        }
    );
    assert!(
        refused
            .to_string()
            .contains("CodegenOptions::with_max_output_bytes"),
        "{refused}"
    );
}

#[test]
fn the_follow_up_constant_says_whether_transition_equals_the_step() {
    let holds = |ir: &scxml::ResolvedChart| {
        let source = gen_source("follow_ups", ir);
        if source.contains("pub const FOLLOW_UPS: bool = true;") {
            true
        } else {
            assert!(source.contains("pub const FOLLOW_UPS: bool = false;"));
            false
        }
    };
    // An eventless row.
    assert!(holds(&from_xml("livelock", LIVELOCK)));
    assert!(!holds(&examples::resolved("document_lifecycle")));
    // A raise that a row takes, and one that no row takes.
    let raising = |row: &str| {
        from_xml(
            "raising",
            &format!(
                r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
                     <state id="a"><transition event="go" target="b"><raise event="noted"/></transition></state>
                     <state id="b">{row}</state>
                   </scxml>"#
            ),
        )
    };
    assert!(holds(&raising(r#"<transition event="noted" target="a"/>"#)));
    assert!(!holds(&raising(
        r#"<transition event="other" target="a"/>"#
    )));
    // A final state whose `done.state` event a wildcard row takes.
    let done = from_xml(
        "done",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
             <state id="p"><state id="a"><transition event="go" target="f"/></state><final id="f"/>
               <transition event="*" target="q"/></state>
             <state id="q"/>
           </scxml>"#,
    );
    assert!(holds(&done));
}

/// A chart whose rows stand on lines 3 and 7 of its source, its state `b`
/// on line 6.
const CITED: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
  <state id="a">
    <transition event="go" target="b"/>
  </state>

  <state id="b">
    <transition event="back" target="a"/>
  </state>
</scxml>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_transition_cites_the_line_it_was_read_from() {
    use scxml::parse::xml::{XmlOptions, parse_xml_with};

    let parsed = parse_xml_with(CITED, &XmlOptions::default()).expect("the chart parses");
    let ir = resolve(&parsed.chart).expect("the chart resolves");
    let opts = CodegenOptions::default().with_source("cited.scxml");
    let plain = generate(&ir, &opts).expect("generated");
    assert!(
        !plain.contains("cited.scxml:"),
        "a line cited without spans"
    );
    let source = generate(&ir, &opts.with_spans(parsed.spans)).expect("generated");
    for cited in [
        "/// `TransitionId(0)`: from `a`, on `go`, to `b`, read from cited.scxml:3.",
        "/// `TransitionId(1)`: from `b`, on `back`, to `a`, read from cited.scxml:7.",
        "/// The state `b`, read from cited.scxml:6.",
    ] {
        assert!(source.contains(cited), "{cited}");
    }
    let dir = work_dir(CITE_TEST, "cited");
    let file = write_into(&dir, "chart.rs", &source);
    succeeds(
        rustc()
            .args(["--crate-type=lib", "--edition=2024", "-D", "warnings"])
            .args(["--emit=metadata", "--out-dir"])
            .arg(&dir)
            .arg(&file),
        "cited: rustc",
    );
    succeeds(
        Command::new("rustfmt")
            .args(["--edition", "2024", "--check"])
            .arg(&file),
        "cited: rustfmt",
    );
    // A chart of one row, cited.
    let one = "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\" initial=\"a\">\n\
               <state id=\"a\"><transition event=\"go\" target=\"b\"/></state><state id=\"b\"/></scxml>";
    let parsed = parse_xml_with(one, &XmlOptions::default()).expect("the chart parses");
    let ir = resolve(&parsed.chart).expect("the chart resolves");
    let source = generate(
        &ir,
        &CodegenOptions::default()
            .with_source("one.scxml")
            .with_spans(parsed.spans),
    )
    .expect("generated");
    assert!(
        source.contains("`TransitionId(0)`: from `a`, on `go`, to `b`, read from one.scxml:2.")
    );
    let file = write_into(&dir, "one.rs", &source);
    succeeds(
        Command::new("rustfmt")
            .args(["--edition", "2024", "--check"])
            .arg(&file),
        "one: rustfmt",
    );
}

// ── Action descriptors ───────────────────────────────────────────────────────

/// Build the module `source` with `main`, a program that uses its items, in
/// the working directory of `test` and `name`, run it and return what it
/// printed, one entry for each line.
fn run_main(test: &str, name: &str, source: &str, main: &str) -> Vec<String> {
    let dir = work_dir(test, name);
    write_into(&dir, "chart.rs", source);
    let program = write_into(
        &dir,
        "main.rs",
        &format!("#![deny(warnings)]\nmod chart;\nuse chart::*;\n\n{main}"),
    );
    let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    succeeds(
        rustc()
            .args(["--edition=2024", "-o"])
            .arg(&exe)
            .arg(&program),
        &format!("{name}: rustc of the program"),
    );
    let run = output_within(&mut Command::new(&exe), &format!("{name}: the program"))
        .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        run.status.success(),
        "{name}: the program failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    String::from_utf8(run.stdout)
        .expect("utf-8")
        .lines()
        .map(String::from)
        .collect()
}

/// What the generated `Debug` of the descriptor of `kind` prints: the
/// crate's action kinds with the chart's texts, each `<if>` and `<elseif>`
/// with the guard its condition names, by the identifier `guard` gives.
fn descriptor_of(kind: &ActionKind, guard: &dyn Fn(&str) -> Option<String>) -> String {
    use scxml::{Content, ParamValue, SendMessage, ValueOrExpr};
    let text = |t: &str| format!("{t:?}");
    let opt = |t: Option<&str>| t.map_or("None".to_string(), |t| format!("Some({t:?})"));
    let voe = |v: &ValueOrExpr| match v {
        ValueOrExpr::Value(t) => format!("Value({t:?})"),
        ValueOrExpr::Expr(t) => format!("Expr({t:?})"),
    };
    let opt_voe = |v: &Option<ValueOrExpr>| {
        v.as_ref()
            .map_or("None".to_string(), |v| format!("Some({})", voe(v)))
    };
    let content = |c: &Content| match c {
        Content::Expr(t) => format!("Expr({t:?})"),
        Content::Inline(t) => format!("Inline({t:?})"),
    };
    let list = |actions: &[scxml::Action]| {
        let items: Vec<String> = actions
            .iter()
            .map(|a| descriptor_of(&a.kind, guard))
            .collect();
        format!("[{}]", items.join(", "))
    };
    let guard_of = |cond: &str| guard(cond).map_or("None".to_string(), |g| format!("Some({g})"));
    match kind {
        ActionKind::Raise { event } => format!("Raise {{ event: {} }}", text(event)),
        ActionKind::Send {
            message,
            target,
            send_type,
            id,
            delay,
        } => {
            let message = match message {
                SendMessage::Event {
                    event,
                    namelist,
                    params,
                } => {
                    let names: Vec<String> = namelist.iter().map(|n| text(n)).collect();
                    let params: Vec<String> = params
                        .iter()
                        .map(|p| {
                            let value = match &p.value {
                                ParamValue::Expr(t) => format!("Expr({t:?})"),
                                ParamValue::Location(t) => format!("Location({t:?})"),
                            };
                            format!("Param {{ name: {}, value: {value} }}", text(&p.name))
                        })
                        .collect();
                    format!(
                        "Event {{ event: {}, namelist: [{}], params: [{}] }}",
                        voe(event),
                        names.join(", "),
                        params.join(", ")
                    )
                }
                SendMessage::Content(c) => format!("Content({})", content(c)),
            };
            format!(
                "Send {{ message: {message}, target: {}, send_type: {}, id: {}, delay: {} }}",
                opt_voe(target),
                opt_voe(send_type),
                opt_voe(id),
                opt_voe(delay)
            )
        }
        ActionKind::Assign { location, value } => format!(
            "Assign {{ location: {}, value: {} }}",
            text(location),
            content(value)
        ),
        ActionKind::Log { label, expr } => format!(
            "Log {{ label: {}, expr: {} }}",
            opt(label.as_deref()),
            opt(expr.as_deref())
        ),
        ActionKind::Cancel { sendid } => format!("Cancel {{ sendid: {} }}", voe(sendid)),
        ActionKind::If {
            cond,
            actions,
            else_ifs,
            else_actions,
        } => {
            let branches: Vec<String> = else_ifs
                .iter()
                .map(|b| {
                    format!(
                        "ElseIf {{ cond: {}, guard: {}, actions: {} }}",
                        text(&b.cond),
                        guard_of(&b.cond),
                        list(&b.actions)
                    )
                })
                .collect();
            format!(
                "If {{ cond: {}, guard: {}, actions: {}, else_ifs: [{}], else_actions: {} }}",
                text(cond),
                guard_of(cond),
                list(actions),
                branches.join(", "),
                else_actions
                    .as_ref()
                    .map_or("None".to_string(), |a| format!("Some({})", list(a)))
            )
        }
        ActionKind::Foreach {
            array,
            item,
            index,
            actions,
        } => format!(
            "Foreach {{ array: {}, item: {}, index: {}, actions: {} }}",
            text(array),
            text(item),
            opt(index.as_deref()),
            list(actions)
        ),
        ActionKind::Script { content } => format!("Script {{ content: {} }}", text(content)),
        ActionKind::Custom { name, params } => {
            let params: Vec<String> = params
                .iter()
                .map(|(k, v)| format!("({}, {})", text(k), text(v)))
                .collect();
            format!(
                "Custom {{ name: {}, params: [{}] }}",
                text(name),
                params.join(", ")
            )
        }
    }
}

/// A chart whose entry actions hold two `<assign>`s to one location, a
/// `<send>` with a target and a delay, a `<send>` with parameters, an `<if>`
/// with an `<elseif>` and an `<else>` that holds a `<foreach>`, a
/// `<cancel>`, a `<script>` and a custom action.
const DESCRIBED: &str = r##"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:ext="http://example.org/ext" version="1.0" name="described" initial="a">
  <state id="a">
    <onentry>
      <assign location="x" expr="1"/>
      <assign location="x" expr="2"/>
      <send event="ping" target="#_parent" delay="1s"/>
      <send eventexpr="kind" namelist="x y"><param name="p" expr="x + 1"/><param name="q" location="y"/></send>
      <if cond="ready">
        <log label="yes" expr="x"/>
        <elseif cond="later"/>
        <raise event="maybe"/>
        <else/>
        <foreach array="items" item="i" index="n"><log expr="i"/></foreach>
      </if>
      <cancel sendid="s1"/>
      <script>x = 3;</script>
      <ext:notify level="high"/>
    </onentry>
    <transition event="go" target="b" cond="ready"/>
  </state>
  <state id="b"/>
</scxml>"##;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn each_action_carries_the_descriptor_of_its_ir_action() {
    let ir = from_xml("described", DESCRIBED);
    assert!(ir.actions.len() >= 8, "{} actions", ir.actions.len());
    let names = [("ready", "Ready"), ("later", "Later")];
    let guard = |cond: &str| {
        names
            .iter()
            .find(|(t, _)| *t == cond)
            .map(|(_, g)| g.to_string())
    };
    let expected: Vec<String> = ir
        .actions
        .iter()
        .map(|a| descriptor_of(&a.kind, &guard))
        .collect();
    let source = gen_source("described", &ir);
    let printed = run_main(
        DESCRIPTOR_TEST,
        "described",
        &source,
        "fn main() {\n    for action in ACTIONS {\n        println!(\"{action:?}\");\n    }\n}\n",
    );
    assert_eq!(printed, expected);
    // Every kind the chart writes is among them.
    for kind in [
        "Assign {", "Send {", "If {", "Cancel {", "Script {", "Custom {",
    ] {
        assert!(expected.iter().any(|e| e.starts_with(kind)), "{kind}");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_custom_action_keeps_its_descriptor_when_an_action_is_inserted_before_it() {
    let chart = |before: bool| {
        let mut a = State::atomic("a");
        if before {
            a.on_entry.push(scxml::Action::raise("inserted"));
        }
        a.on_entry.push(scxml::Action::custom("notify"));
        a.on_entry.push(scxml::Action::custom("audit"));
        resolve(&Statechart::new("a", vec![a])).expect("the chart resolves")
    };
    // One consumer, matched on the descriptor and not on the index.
    let main = "fn main() {\n    for (i, action) in ACTIONS.iter().enumerate() {\n        \
                if let ActionKind::Custom { name: \"notify\", .. } = action {\n            \
                println!(\"{i} {}\", action_name(i).unwrap_or(\"\"));\n        }\n    }\n}\n";
    let mut found = Vec::new();
    for (before, name) in [(false, "custom_first"), (true, "custom_after_a_raise")] {
        let source = gen_source(name, &chart(before));
        found.push(run_main(CUSTOM_TEST, name, &source, main));
    }
    assert_eq!(found, [vec!["0 notify"], vec!["1 notify"]]);
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn an_if_descriptor_carries_the_guard_of_its_condition() {
    let ir = from_xml("described", DESCRIBED);
    let source = gen_source("described", &ir);
    // `later` is no transition's guard: its variant says so.
    assert!(
        source.contains("`later`. Only an `<if>` or `<elseif>` condition names it."),
        "the guard of a condition alone is not marked"
    );
    assert!(!source.contains("`ready`. Only"));
    let main = "fn main() {\n    for action in ACTIONS {\n        \
                if let ActionKind::If { cond, guard, else_ifs, .. } = action {\n            \
                println!(\"{cond} {guard:?} {:?}\", Guard::from_text(cond));\n            \
                for branch in *else_ifs {\n                \
                println!(\"{} {:?} {:?}\", branch.cond, branch.guard, Guard::from_text(branch.cond));\n            \
                }\n        }\n    }\n    println!(\"{:?}\", Guard::from_text(\"no such guard\"));\n}\n";
    assert_eq!(
        run_main(IF_GUARD_TEST, "described", &source, main),
        [
            "ready Some(Ready) Some(Ready)",
            "later Some(Later) Some(Later)",
            "None"
        ]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn every_raised_name_has_an_event_variant() {
    // `noted` is raised and no row takes it; `p` completes when `f` is
    // entered, which queues `done.state.p`, and no row names that either.
    let ir = from_xml(
        "raised",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
             <state id="p">
               <state id="a">
                 <onentry><raise event="noted"/></onentry>
                 <transition event="go" target="f"/>
               </state>
               <final id="f"/>
             </state>
           </scxml>"#,
    );
    assert!(
        !ir.events
            .iter()
            .any(|e| e == "noted" || e == "done.state.p")
    );
    let source = gen_source("raised", &ir);
    let main = "fn main() {\n    for name in [\"noted\", \"done.state.p\", \"go\"] {\n        \
                println!(\"{name} {:?}\", Event::from_name(name).map(Event::name));\n    }\n}\n";
    assert_eq!(
        run_main(RAISED_TEST, "raised", &source, main),
        [
            "noted Some(\"noted\")",
            "done.state.p Some(\"done.state.p\")",
            "go Some(\"go\")"
        ]
    );
}

// ── Transitions ──────────────────────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn every_row_has_one_transition_value_documented_with_its_source_event_and_targets() {
    let mut rows = 0;
    for (name, ir) in charts() {
        let source = gen_source(&name, &ir);
        // The lines inside the enum's braces, none for an enum of no
        // variant.
        let block: Vec<&str> = source
            .lines()
            .skip_while(|l| !l.starts_with("pub enum Transition {"))
            .take_while(|l| *l != "pub enum Transition {}")
            .skip(1)
            .take_while(|l| *l != "}")
            .collect();
        let variants: Vec<&str> = block
            .iter()
            .filter(|l| !l.trim_start().starts_with("///"))
            .map(|l| l.trim().trim_end_matches(','))
            .collect();
        let expected: Vec<String> = (0..ir.transitions.len()).map(|n| format!("T{n}")).collect();
        assert_eq!(variants, expected, "{name}");
        for (n, t) in ir.transitions.iter().enumerate() {
            let id = |s: StateId| ir.states[s.index()].id.to_string();
            let events = if t.descriptors.is_empty() {
                "eventless".to_string()
            } else {
                let names: Vec<String> = t.descriptors.iter().map(ToString::to_string).collect();
                format!("on `{}`", names.join(" "))
            };
            let targets = if t.targets.is_empty() {
                "with no target".to_string()
            } else {
                let ids: Vec<String> = t.targets.iter().map(|&s| id(s)).collect();
                format!("to `{}`", ids.join(" "))
            };
            let line = format!(
                "    /// `TransitionId({n})`: from `{}`, {events}, {targets}.",
                id(t.source)
            );
            assert!(block.contains(&line.as_str()), "{name}: {line}");
            rows += 1;
        }
    }
    assert!(rows > 50, "{rows} rows");
    let ir = from_xml("synthetic", harness::SYNTHETIC);
    let main = "fn main() {\n    for t in Transition::ALL {\n        \
                println!(\"{} {} {t:?}\", t.id(), t.source_id());\n    }\n}\n";
    let expected: Vec<String> = ir
        .transitions
        .iter()
        .enumerate()
        .map(|(n, t)| format!("{n} {} T{n}", ir.states[t.source.index()].id))
        .collect();
    assert_eq!(
        run_main(
            TRANSITION_TEST,
            "synthetic",
            &gen_source("synthetic", &ir),
            main
        ),
        expected
    );
}

// ── The step's error ─────────────────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_step_error_is_a_std_error() {
    let ir = from_xml("one_row", harness::ONE_ROW);
    let main = "fn is_error<E: std::error::Error>(_: &E) {}\n\n\
                fn main() {\n    \
                let bound: StepError<std::fmt::Error> = StepError::TooManyActions { bound: 3 };\n    \
                is_error(&bound);\n    \
                println!(\"{bound}\");\n    \
                let guard: StepError<std::fmt::Error> = StepError::Guard {\n        \
                transition: Transition::ALL[0],\n        \
                guard: None,\n        \
                error: std::fmt::Error,\n    \
                };\n    \
                println!(\"{guard} {}\", std::error::Error::source(&guard).is_some());\n    \
                let never: StepError<std::convert::Infallible> = StepError::TooManyQueuedEvents { bound: 2 };\n    \
                is_error(&never);\n    \
                println!(\"{never}\");\n}\n";
    assert_eq!(
        run_main(STD_ERROR_TEST, "one_row", &gen_source("one_row", &ir), main),
        [
            "the actions of one step passed the bound of 3",
            "the guard of transition 0 failed: an error occurred when formatting an argument true",
            "the internal events queued in one step passed the bound of 2",
        ]
    );
}

// ── Quorums ──────────────────────────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_type_without_quorum_met_does_not_implement_the_generated_guards() {
    let ir = from_xml("one_row", harness::ONE_ROW);
    let dir = work_dir(NO_QUORUM_TEST, "one_row");
    write_into(&dir, "chart.rs", &gen_source("one_row", &ir));
    let program = write_into(
        &dir,
        "main.rs",
        "mod chart;\nuse chart::*;\n\nstruct OnlyGuards;\n\n\
         impl Guards for OnlyGuards {\n    type Error = std::convert::Infallible;\n\n    \
         fn holds(&self, _: Guard, _: &Context<'_>) -> Result<bool, Self::Error> {\n        \
         Ok(true)\n    }\n}\n\nfn main() {\n    let _ = Config::initial(&OnlyGuards);\n}\n",
    );
    let out = output_within(
        rustc()
            .args(["--edition=2024", "--emit=metadata", "--out-dir"])
            .arg(&dir)
            .arg(&program),
        "one_row: rustc of the program",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "a type without quorum_met compiled");
    assert!(
        stderr.contains("E0046") && stderr.contains("quorum_met"),
        "{stderr}"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_module_of_new_product_approval_exposes_quorum_three_for_its_row() {
    let ir = examples::resolved("new_product_approval");
    let rows: Vec<usize> = ir
        .transitions
        .iter()
        .enumerate()
        .filter(|(_, t)| t.quorum.is_some())
        .map(|(n, _)| n)
        .collect();
    assert_eq!(rows.len(), 1, "one row with a quorum");
    let main = "fn main() {\n    for t in Transition::ALL {\n        \
                if let Some(q) = quorum_of(*t) {\n            \
                println!(\"{} {q}\", t.id());\n        }\n    }\n}\n";
    assert_eq!(
        run_main(
            QUORUM_OF_TEST,
            "new_product_approval",
            &gen_source("new_product_approval", &ir),
            main
        ),
        [format!("{} 3", rows[0])]
    );
}

// ── Restore and the typed view ───────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn every_state_reads_back_from_its_id() {
    let main = "fn main() {\n    for s in State::ALL {\n        \
                assert_eq!(State::from_id(s.id()), Some(*s));\n    }\n    \
                println!(\"{} {:?}\", State::ALL.len(), State::from_id(\"no such state\"));\n}\n";
    for (name, ir) in [
        ("synthetic", from_xml("synthetic", harness::SYNTHETIC)),
        ("parallel_checks", examples::resolved("parallel_checks")),
    ] {
        let leaves = ir
            .states
            .iter()
            .filter(|s| matches!(s.kind, StateKind::Atomic | StateKind::Final))
            .count();
        assert_eq!(
            run_main(FROM_ID_TEST, name, &gen_source(name, &ir), main),
            [format!("{leaves} None")]
        );
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn each_illegal_configuration_is_refused_by_name() {
    let ir = from_xml("synthetic", harness::SYNTHETIC);
    let main = r#"fn main() {
    let cases: [(&[&str], &[(&str, &[&str])]); 10] = [
        (&["boot"], &[]),
        (&["work", "split", "left", "l1", "l2", "right", "r1"], &[]),
        (&["work", "split", "left", "l1"], &[]),
        (&["nope"], &[]),
        (&["boot"], &[("work", &["split"])]),
        (&["boot"], &[("h_shallow", &["paused"])]),
        (&["boot", "paused"], &[]),
        (&["boot"], &[("h_shallow", &["split"])]),
        (&["boot"], &[("h_deep", &["l1", "r1"]), ("h_shallow", &["joined"])]),
        (&["boot"], &[("h_deep", &["l1", "l2", "r1"]), ("h_shallow", &["split"])]),
    ];
    for (active, history) in cases {
        println!("{:?}", Config::from_ids(active, history).map(|c| c.active_ids()));
    }
    let leaves = Config::from_leaves(&[State::L1, State::R1]).map(|c| c.active_ids());
    println!("{leaves:?}");
    println!("{:?}", Config::from_leaves(&[State::L1]).map(|c| c.active_ids()));
}
"#;
    assert_eq!(
        run_main(
            ILLEGAL_TEST,
            "synthetic",
            &gen_source("synthetic", &ir),
            main
        ),
        [
            r#"Ok(["boot"])"#,
            r#"Err(TwoActiveChildren { state: "left", first: "l1", second: "l2" })"#,
            r#"Err(MissingRegion { state: "split", region: "right" })"#,
            r#"Err(UnknownState { id: "nope" })"#,
            r#"Err(NotHistory { state: "work" })"#,
            r#"Err(RecordOutside { history: "h_shallow", state: "paused" })"#,
            r#"Err(TwoActiveChildren { state: "", first: "boot", second: "paused" })"#,
            r#"Err(RecordsDisagree { history: "h_deep", other: "h_shallow" })"#,
            r#"Err(RecordsDisagree { history: "h_shallow", other: "h_deep" })"#,
            r#"Err(RecordsDisagree { history: "h_deep", other: "h_deep" })"#,
            r#"Ok(["work", "split", "left", "l1", "right", "r1"])"#,
            r#"Err(MissingRegion { state: "split", region: "right" })"#,
        ]
    );
}

#[test]
fn the_generated_config_has_no_public_default_and_a_parallel_chart_no_of_leaf() {
    for (name, ir) in charts() {
        let source = gen_source(&name, &ir);
        let config = source
            .split("pub struct Config {")
            .next()
            .and_then(|before| before.lines().rev().find(|l| l.starts_with("#[derive(")))
            .expect("the derive of Config");
        assert!(!config.contains("Default"), "{name}: {config}");
        let sequential = source.contains("pub fn transition<G: Guards>");
        assert_eq!(source.contains("pub fn of_leaf"), sequential, "{name}");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn an_illegal_region_combination_has_no_typed_value() {
    let ir = from_xml("synthetic", harness::SYNTHETIC);
    let at = |id: &str| ir.state_id(id).expect("a state").index();
    // `left` with two active children, which no legal configuration holds.
    let illegal: Vec<String> = ["work", "split", "left", "l1", "l2", "right", "r1"]
        .iter()
        .map(|id| at(id).to_string())
        .collect();
    let source = format!(
        "{}\n/// A configuration no step reaches.\npub fn illegal() -> Config {{\n    Config {{\n        \
         active: [{}].into_iter().collect(),\n        history: BTreeMap::new(),\n    }}\n}}\n",
        gen_source("synthetic", &ir),
        illegal.join(", ")
    );
    let main = "fn main() {\n    println!(\"{:?}\", Typed::try_from(&illegal()));\n    \
                let guards = guard_fn(|_, _| true, |_, _, _| true);\n    \
                let start = Config::initial(&guards).expect(\"initial\").config;\n    \
                let typed = Typed::try_from(&start).expect(\"a legal configuration\");\n    \
                println!(\"{}\", Config::from(typed) == start);\n}\n";
    assert_eq!(
        run_main(NO_TYPED_TEST, "synthetic", &source, main),
        [
            r#"Err(TwoActiveChildren { state: "left", first: "l1", second: "l2" })"#,
            "true"
        ]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_consumer_matches_the_typed_configuration_of_parallel_checks_exhaustively() {
    let ir = examples::resolved("parallel_checks");
    let main = r#"fn describe(typed: &Typed) -> String {
    match typed.state {
        TypedState::Screening(InScreening(sanctions, fraud)) => {
            let sanctions = match sanctions {
                InSanctionsScreening::SanctionsPending => "pending",
                InSanctionsScreening::SanctionsEscalated => "escalated",
                InSanctionsScreening::SanctionsPassed => "passed",
                InSanctionsScreening::SanctionsBlocked => "blocked",
            };
            let fraud = match fraud {
                InFraudScreening::FraudPending => "pending",
                InFraudScreening::FraudManualReview => "review",
                InFraudScreening::FraudPassed => "passed",
                InFraudScreening::FraudBlocked => "blocked",
            };
            format!("{sanctions} {fraud}")
        }
        TypedState::ReadyToRelease => "ready".to_string(),
        TypedState::Released => "released".to_string(),
        TypedState::Blocked => "blocked".to_string(),
    }
}

fn main() {
    let guards = guard_fn(|_, _| true, |_, _, _| true);
    let start = Config::initial(&guards).expect("initial").config;
    let typed = Typed::try_from(&start).expect("typed");
    println!("{}", describe(&typed));
    let next = typed.step(Event::SanctionsHit, &guards).expect("step").config;
    println!("{}", describe(&Typed::try_from(&next).expect("typed")));
}
"#;
    assert_eq!(
        run_main(
            EXHAUSTIVE_TEST,
            "parallel_checks",
            &gen_source("parallel_checks", &ir),
            main
        ),
        ["pending pending", "escalated pending"]
    );
}

// ── Shared mode ──────────────────────────────────────────────────────────────

/// The folder of the shared-mode goldens: the engine and the chart modules that reach it
/// at `ENGINE_PATH`, its sibling.
fn shared_folder() -> PathBuf {
    golden_folder().join("shared")
}

/// The examples whose chart module is a shared-mode golden beside the engine.
const SHARED_EXAMPLES: [&str; 2] = ["settlement", "parallel_checks"];

/// The example whose chart module is a shared-mode golden with the snapshot form, beside
/// the engine with it.
const SHARED_SERDE_EXAMPLE: &str = "history_modes";

/// Every shared-mode golden, by its name in `shared/`, with what generates it.
fn shared_goldens() -> Vec<(String, String)> {
    let serde = CodegenOptions::default().with_derive_serde(true);
    let mut all = vec![("engine".to_string(), gen_engine())];
    for name in SHARED_EXAMPLES {
        all.push((
            name.to_string(),
            gen_shared_source(name, &examples::resolved(name)),
        ));
    }
    all.push((
        "serde_engine".to_string(),
        generate_engine(&serde).expect("the engine with the snapshot form"),
    ));
    let opts = shared_opts(SHARED_SERDE_EXAMPLE).with_derive_serde(true);
    let module = generate(&examples::resolved(SHARED_SERDE_EXAMPLE), &opts).expect("generated");
    all.push((format!("serde_{SHARED_SERDE_EXAMPLE}"), module));
    all
}

#[test]
fn the_shared_goldens_match_for_the_engine_and_two_examples() {
    let bless = std::env::var_os("SCXML_BLESS").is_some();
    let goldens = shared_goldens();
    let refused: Vec<String> = goldens
        .iter()
        .filter_map(|(name, source)| {
            let path = shared_folder().join(format!("{name}.rs"));
            compare(&path, source, Marker::Beside, bless).err()
        })
        .collect();
    assert!(refused.is_empty(), "{}", refused.join("\n"));
    assert_eq!(goldens.len(), SHARED_EXAMPLES.len() + 3);
}

#[test]
fn shared_mode_generation_is_deterministic() {
    for serde in [false, true] {
        let opts = CodegenOptions::default().with_derive_serde(serde);
        assert_eq!(generate_engine(&opts), generate_engine(&opts), "the engine");
        for (name, ir) in charts() {
            let opts = shared_opts(&name).with_derive_serde(serde);
            assert_eq!(generate(&ir, &opts), generate(&ir, &opts), "{name}");
        }
    }
}

#[test]
fn an_engine_path_that_is_not_a_rust_path_is_refused_by_name() {
    let ir = from_xml("livelock", LIVELOCK);
    let with = |path: &str| {
        let opts = CodegenOptions::default().with_engine(EngineMode::Shared(path.into()));
        generate(&ir, &opts)
    };
    for refused in [
        "", "a::", "fn", "a b", "::a", "super", "self", "a::super", "a::crate", "_",
    ] {
        let err = with(refused).expect_err(refused);
        assert_eq!(
            err,
            CodegenError::InvalidEnginePath {
                path: refused.into()
            }
        );
        assert!(err.to_string().contains(&format!("{refused:?}")), "{err}");
    }
    for accepted in [
        "super::engine",
        "crate::charts::engine",
        "crate",
        "self::engine",
        "super::super::shared",
        "engine",
    ] {
        let source = with(accepted).unwrap_or_else(|e| panic!("{accepted}: {e}"));
        assert!(source.contains(&format!("// engine:      shared, at {accepted}\n")));
    }
    // The module names its engine `engine` whatever the path.
    assert!(
        with("super::engine")
            .expect("generated")
            .contains("\nuse super::engine;\n")
    );
    let other = with("crate::charts::machine").expect("generated");
    assert!(other.contains("\nuse crate::charts::machine as engine;\n"));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_chart_module_whose_engine_is_its_own_child_compiles() {
    // The engine module inside each chart module, reached as `self::engine` and as
    // `engine`: the chart module names it without a `use`, which would import the name
    // `engine` a second time.
    let ir = examples::resolved("settlement");
    let dir = work_dir(CHILD_ENGINE_TEST, "settlement");
    write_into(&dir, "engine.rs", &gen_engine());
    let mut lib = String::new();
    for (n, path) in ["self::engine", "engine"].into_iter().enumerate() {
        let opts = CodegenOptions::default()
            .with_source("settlement.scxml")
            .with_engine(EngineMode::Shared(path.into()));
        let module = generate(&ir, &opts).unwrap_or_else(|e| panic!("{path}: {e}"));
        write_into(&dir, &format!("c{n}.rs"), &module);
        lib.push_str(&format!(
            "mod c{n} {{\n    include!(\"c{n}.rs\");\n\n    pub mod engine {{\n        \
             include!(\"engine.rs\");\n    }}\n}}\n"
        ));
    }
    let lib = write_into(&dir, "lib.rs", &lib);
    succeeds(
        rustc()
            .args([
                "--crate-type=lib",
                "--edition=2024",
                "-D",
                "warnings",
                "--emit=metadata",
            ])
            .arg("--out-dir")
            .arg(&dir)
            .arg(&lib),
        "rustc of chart modules whose engine is their own child",
    );
}

#[test]
fn an_embedded_module_is_the_same_whatever_engine_path_the_options_held_before() {
    for (name, ir) in every_chart() {
        let opts = CodegenOptions::default().with_source(format!("{name}.scxml"));
        let shared = opts
            .clone()
            .with_engine(EngineMode::Shared("super::engine".into()));
        let back = shared.with_engine(EngineMode::Embedded);
        assert_eq!(back, opts, "{name}");
        assert_eq!(generate(&ir, &back), generate(&ir, &opts), "{name}");
    }
}

/// Write the files of a crate into `dir`: `lib.rs` declaring each module, then each
/// module's file.
fn write_crate(dir: &Path, modules: &[(String, String)]) -> PathBuf {
    let mut lib = String::new();
    for (name, source) in modules {
        write_into(dir, &format!("{name}.rs"), source);
        lib.push_str(&format!("mod {name};\n"));
    }
    write_into(dir, "lib.rs", &lib)
}

#[test]
fn shared_mode_output_is_rustfmt_clean_as_emitted() {
    let mut checked = 0;
    for serde in [false, true] {
        for module in [None, Some("chart_tables")] {
            let mut opts = CodegenOptions::default().with_derive_serde(serde);
            if let Some(m) = module {
                opts = opts.with_module(m);
            }
            let variant = format!("serde-{serde}-wrapped-{}", module.is_some());
            let dir = work_dir(SHARED_FORMAT_TEST, &variant);
            let mut files = vec![write_into(
                &dir,
                "engine.rs",
                &generate_engine(&opts).expect("the engine"),
            )];
            for (name, ir) in charts() {
                let chart = shared_opts(&name).with_derive_serde(serde);
                let chart = match module {
                    Some(m) => chart.with_module(m),
                    None => chart,
                };
                let source = generate(&ir, &chart).unwrap_or_else(|e| panic!("{name}: {e}"));
                files.push(write_into(&dir, &format!("{name}.rs"), &source));
            }
            checked += files.len();
            succeeds(
                Command::new("rustfmt")
                    .args(["--edition", "2024", "--check"])
                    .args(&files),
                &format!("rustfmt of the shared output, {variant}"),
            );
        }
    }
    assert_eq!(checked, 4 * (1 + examples::names().len() + HARNESS_CHARTS));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn shared_mode_output_compiles_without_warnings_as_a_library() {
    let dir = work_dir(SHARED_COMPILE_TEST, "all");
    let mut modules = vec![("engine".to_string(), gen_engine())];
    for (n, (name, ir)) in every_chart().into_iter().enumerate() {
        modules.push((format!("c{n}"), gen_shared_source(&name, &ir)));
    }
    let lib = write_crate(&dir, &modules);
    let started = std::time::Instant::now();
    let out = output_within_for(
        rustc()
            .args([
                "--crate-type=lib",
                "--edition=2024",
                "-D",
                "warnings",
                "--emit=metadata",
            ])
            .arg("--out-dir")
            .arg(&dir)
            .arg(&lib),
        "rustc of the shared crate",
        COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        out.status.success(),
        "the shared crate does not compile:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    println!(
        "{} chart modules and their engine checked by one rustc in {:?}",
        modules.len() - 1,
        started.elapsed()
    );
    // The examples, the charts of the harness and the chart of every form.
    assert_eq!(
        modules.len() - 1,
        examples::names().len() + HARNESS_CHARTS + 1
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_shared_engine_and_its_modules_compile_at_the_floor_in_both_editions() {
    // The goldens without the snapshot form, as one crate; the gate compiles the same
    // crate with the floor's own compiler.
    let mut modules = vec![("engine".to_string(), gen_engine())];
    for name in SHARED_EXAMPLES {
        modules.push((
            name.to_string(),
            gen_shared_source(name, &examples::resolved(name)),
        ));
    }
    let dir = work_dir(SHARED_FLOOR_TEST, "goldens");
    let lib = write_crate(&dir, &modules);
    let source = std::fs::read_to_string(shared_folder().join("engine.rs")).unwrap_or_default();
    assert!(source.contains(&format!(
        "// rust:        {GENERATED_CODE_MIN_RUST} or later"
    )));
    for edition in ["2021", "2024"] {
        succeeds(
            rustc()
                .arg(format!("--edition={edition}"))
                .args(["--crate-type=lib", "--emit=metadata", "-D", "warnings"])
                .arg("--out-dir")
                .arg(&dir)
                .arg(&lib),
            &format!("rustc of the shared goldens, edition {edition}"),
        );
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_chart_module_and_an_engine_of_different_snapshot_forms_do_not_compile_together() {
    let ir = examples::resolved(SHARED_SERDE_EXAMPLE);
    for module_serde in [true, false] {
        let engine = generate_engine(&CodegenOptions::default().with_derive_serde(!module_serde))
            .expect("the engine");
        let opts = shared_opts(SHARED_SERDE_EXAMPLE).with_derive_serde(module_serde);
        let module = generate(&ir, &opts).expect("generated");
        let dir = work_dir(
            SHARED_MISMATCH_TEST,
            &format!("module-serde-{module_serde}"),
        );
        let lib = write_crate(
            &dir,
            &[
                ("engine".to_string(), engine),
                ("chart".to_string(), module),
            ],
        );
        let out = output_within(
            rustc()
                .args(["--crate-type=lib", "--edition=2024", "--emit=metadata"])
                .arg("--out-dir")
                .arg(&dir)
                .arg(&lib),
            "rustc of a module and an engine of different forms",
        )
        .unwrap_or_else(|e| panic!("{e}"));
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "module serde {module_serde}: it compiled"
        );
        let named = if module_serde {
            "this module was generated with derive_serde and its engine without"
        } else {
            "this module was generated without derive_serde and its engine with it"
        };
        assert!(
            stderr.contains(named),
            "module serde {module_serde}:\n{stderr}"
        );
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn two_charts_generated_in_shared_mode_step_through_one_generic_function() {
    let mut modules = vec![("engine".to_string(), gen_engine())];
    let mut scripts = Vec::new();
    for name in SHARED_EXAMPLES {
        let ir = examples::resolved(name);
        modules.push((name.to_string(), gen_shared_source(name, &ir)));
        // The module of the same chart with its engine in it, for the same steps.
        modules.push((format!("embedded_{name}"), gen_source(name, &ir)));
        let events: Vec<String> = ir.events.iter().map(|e| format!("{e:?}")).collect();
        scripts.push(format!("&[{}]", events.join(", ")));
    }
    let main = format!(
        r#"#![deny(warnings)]
mod engine;
mod embedded_parallel_checks;
mod embedded_settlement;
mod parallel_checks;
mod settlement;

use engine::{{Config, Context, Guards, Tables}};

/// Guards of any chart: every guard holds and every quorum is met.
struct Yes;

impl<C: Tables> Guards<C> for Yes {{
    type Error = std::convert::Infallible;

    fn holds(&self, _: C::Guard, _: &Context<'_, C>) -> Result<bool, Self::Error> {{
        Ok(true)
    }}

    fn quorum_met(&self, _: C::Transition, _: u32, _: &Context<'_, C>) -> Result<bool, Self::Error> {{
        Ok(true)
    }}
}}

/// One function for every chart of the engine: from `Config::initial`, each event in
/// turn, the active states after each step.
fn run<C: Tables>(events: &[&str]) -> Vec<String> {{
    let Ok(first) = Config::<C>::initial(&Yes) else {{
        return vec!["refused".to_string()];
    }};
    let mut config = first.config;
    let mut out = vec![config.active_ids().join(",")];
    for _ in 0..3 {{
        for event in events {{
            let Ok(next) = config.step_named(event, &Yes) else {{
                out.push("refused".to_string());
                continue;
            }};
            config = next.config;
            out.push(config.active_ids().join(","));
        }}
    }}
    out
}}

macro_rules! embedded {{
    ($m:ident, $events:expr) => {{{{
        let guards = $m::guard_fn(|_, _| true, |_, _, _| true);
        let mut config = $m::Config::initial(&guards).expect("initial").config;
        let mut out = vec![config.active_ids().join(",")];
        for _ in 0..3 {{
            for event in $events {{
                match config.step_named(event, &guards) {{
                    Ok(next) => {{
                        config = next.config;
                        out.push(config.active_ids().join(","));
                    }}
                    Err(_) => out.push("refused".to_string()),
                }}
            }}
        }}
        out
    }}}};
}}

fn main() {{
    let settlement: &[&str] = {settlement};
    let parallel: &[&str] = {parallel};
    let shared = (run::<settlement::Chart>(settlement), run::<parallel_checks::Chart>(parallel));
    let alone = (
        embedded!(embedded_settlement, settlement),
        embedded!(embedded_parallel_checks, parallel),
    );
    assert_eq!(shared, alone, "the shared engine and the embedded ones differ");
    println!("{{}} {{}}", shared.0.len(), shared.1.len());
    let moved = |runs: &[String]| runs.windows(2).filter(|w| w[0] != w[1]).count();
    println!("{{}} {{}}", moved(&shared.0), moved(&shared.1));
}}
"#,
        settlement = scripts[0],
        parallel = scripts[1],
    );
    let dir = work_dir(SHARED_STEP_TEST, "two");
    for (name, source) in &modules {
        write_into(&dir, &format!("{name}.rs"), source);
    }
    let program = write_into(&dir, "main.rs", &main);
    let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    let started = std::time::Instant::now();
    succeeds(
        rustc()
            .args(["--edition=2024", "-o"])
            .arg(&exe)
            .arg(&program),
        "rustc of the program over two shared chart modules",
    );
    println!(
        "the program over two shared chart modules built in {:?}",
        started.elapsed()
    );
    let run = output_within(
        &mut Command::new(&exe),
        "the program over two shared chart modules",
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        run.status.success(),
        "the program failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    let stdout = String::from_utf8(run.stdout).expect("utf-8");
    let lines: Vec<&str> = stdout.lines().collect();
    let counts: Vec<usize> = lines
        .iter()
        .flat_map(|l| l.split(' ').map(|n| n.parse().expect("a count")))
        .collect();
    // Each run steps every event three times from the first configuration, and both move.
    assert_eq!(counts.len(), 4, "{stdout}");
    assert!(
        counts[0] > 1 && counts[1] > 1 && counts[2] > 0 && counts[3] > 0,
        "{stdout}"
    );
}

/// The time of generating is held to fifty times that of the same chart whose
/// actions share one text: a search of the texts so far for each action
/// takes far longer, so a slow machine does not decide it.
#[test]
fn a_chart_of_many_action_texts_is_generated_in_linear_time() {
    let chart = |text: fn(usize) -> String| {
        let mut s = State::atomic("s");
        s.on_entry = (0..40_000)
            .map(|i| scxml::Action::log(Some(text(i).into()), None))
            .collect();
        resolve(&Statechart::new("s", vec![s])).expect("the chart resolves")
    };
    let time = |ir: &scxml::ResolvedChart| {
        let one = |_| {
            let started = std::time::Instant::now();
            generate(ir, &CodegenOptions::default()).expect("the chart generates");
            started.elapsed()
        };
        (0..3).map(one).min().unwrap_or_default()
    };
    let base = time(&chart(|_| "a text of the length of one".into()));
    let took = time(&chart(|i| format!("a text of many, number {i:05}")));
    println!("{took:?} against {base:?}");
    assert!(took <= base * 50, "{took:?} against {base:?}");
}
