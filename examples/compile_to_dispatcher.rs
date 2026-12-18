//! Compile an SCXML statechart into a Rust event dispatcher, by a walk of
//! its resolved form.
//!
//! This shows how a code generator for a target other than the crate's own
//! engine consumes `ResolvedChart`: parse, validate, resolve, then read the
//! IR's tables. For real use, `scxml::codegen` (feature `codegen`) generates
//! a complete engine.
//!
//! The dispatcher works on configurations: the generated `State` enum has
//! one variant per leaf (each atomic and final state; a compound, parallel
//! or history state has none), and a configuration is the list of its
//! active leaves. `START` is the leaves of the chart's initial entry.
//! `dispatch` takes a configuration and an event (or none, for an eventless
//! step), picks for each active leaf the first enabled transition in the
//! order of `ResolvedChart::effective_transitions`, drops a transition whose
//! exit set meets that of one picked before (unless its source lies below
//! that one's, which it then replaces), and returns the configuration the
//! picked transitions give: each exits the active leaves below its domain
//! and enters the leaves of its stored entry set. A guard is asked by its
//! `GuardId`, with its text. The fingerprint of the IR is written as a
//! constant.
//!
//! The dispatcher keeps no history record, so a transition whose entry set
//! names a history state is refused by name, and so is a chart that starts
//! in one. Actions are not run.
//!
//! Chart text never reaches the output unescaped: events and guards are
//! written as escaped string literals, and identifiers are built from the
//! ASCII letters and digits of a state id only. The generator stops with a
//! message when a leaf's id gives an empty identifier, one that starts with
//! a digit, the keyword `Self`, or the same identifier as another leaf.
//!
//! Run: `cargo run --example compile_to_dispatcher [chart.scxml]`; without
//! a path it compiles the chart written below.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::process::ExitCode;

use scxml::{Domain, ResolvedChart, StateId, StateKind, parse_xml, resolve, validate};

const SCXML: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="workflow">
    <state id="workflow" initial="idle">
        <transition event="cancel" target="cancelled"/>

        <state id="idle">
            <transition event="submit" target="review" cond="has_documents"/>
        </state>
        <parallel id="review">
            <transition event="reset" target="legal_pending finance_pending"/>
            <transition event="approve" target="approved"/>
            <state id="legal" initial="legal_pending">
                <state id="legal_pending">
                    <transition event="legal.ok" target="legal_done"/>
                </state>
                <final id="legal_done"/>
            </state>
            <state id="finance" initial="finance_pending">
                <state id="finance_pending">
                    <transition event="finance.ok" target="finance_done"/>
                </state>
                <final id="finance_done"/>
            </state>
        </parallel>
        <state id="approved">
            <transition target="done" cond="manager_ok"/>
        </state>
        <final id="done"/>
    </state>
    <final id="cancelled"/>
</scxml>
"#;

fn main() -> ExitCode {
    let text = match std::env::args().nth(1) {
        Some(path) => match std::fs::read_to_string(&path) {
            Ok(text) => text,
            Err(e) => {
                eprintln!("error: {path}: {e}");
                return ExitCode::FAILURE;
            }
        },
        None => SCXML.to_owned(),
    };
    match compile(&text) {
        Ok(code) => {
            print!("{code}");
            ExitCode::SUCCESS
        }
        Err(message) => {
            eprintln!("error: {message}");
            ExitCode::FAILURE
        }
    }
}

/// Parse, validate and resolve `text`, then generate its dispatcher.
fn compile(text: &str) -> Result<String, String> {
    let chart = parse_xml(text).map_err(|e| e.to_string())?;
    validate(&chart).map_err(|e| e.to_string())?;
    let resolved = resolve(&chart).map_err(|e| e.to_string())?;
    generate(&resolved)
}

/// One transition, as the dispatcher reads it.
struct Row {
    /// The descriptors' names, `*` for every event; empty when eventless.
    events: Vec<String>,
    /// The guard's id and text.
    guard: Option<(usize, String)>,
    /// The leaves below the domain, which the transition exits when they
    /// are active; none for a transition without a target.
    exits: Vec<usize>,
    /// The leaves of the stored entry set.
    enters: Vec<usize>,
    /// The source's position, and one past the last position of its
    /// subtree.
    source: (usize, usize),
}

/// Generate the dispatcher for a resolved chart, or say why the chart is
/// outside what it handles.
fn generate(chart: &ResolvedChart) -> Result<String, String> {
    let leaves: Vec<usize> = chart
        .states
        .iter()
        .enumerate()
        .filter(|(_, s)| matches!(s.kind, StateKind::Atomic | StateKind::Final))
        .map(|(i, _)| i)
        .collect();
    let names = identifiers(chart, &leaves)?;
    let ends = subtree_ends(chart);
    let below = |d: usize| -> Vec<usize> {
        let end = ends.get(d).copied().unwrap_or(d);
        leaves
            .iter()
            .copied()
            .filter(|&l| d < l && l < end)
            .collect()
    };

    let mut rows = Vec::with_capacity(chart.transitions.len());
    for t in &chart.transitions {
        let source = t.source.index();
        let from = chart.states.get(source).map_or("?", |s| s.id.as_str());
        if let Some(h) = t.exit_entry.history.first() {
            let id = chart
                .states
                .get(h.state.index())
                .map_or("?", |s| s.id.as_str());
            return Err(format!(
                "a transition of state {from:?} enters the history state {id:?}, \
                 whose record a dispatcher of configurations does not keep"
            ));
        }
        let exits = match t.exit_entry.domain {
            Domain::Targetless => Vec::new(),
            Domain::Root => leaves.clone(),
            Domain::State(d) => below(d.index()),
            Domain::ThroughHistory { .. } => {
                return Err(format!(
                    "a transition of state {from:?} has a domain that depends on a history record"
                ));
            }
        };
        let enters = t
            .exit_entry
            .entry
            .iter()
            .map(|s| s.index())
            .filter(|i| leaves.contains(i))
            .collect();
        let events = t
            .descriptors
            .iter()
            .map(|d| d.name().unwrap_or("*").to_owned())
            .collect();
        let guard = t
            .guard_id
            .map(|g| (g.index(), chart.guard(g).unwrap_or_default().to_owned()));
        let end = ends.get(source).copied().unwrap_or(source);
        rows.push(Row {
            events,
            guard,
            exits,
            enters,
            source: (source, end),
        });
    }
    if let Some(h) = chart.initial_entry.history.first() {
        let id = chart
            .states
            .get(h.state.index())
            .map_or("?", |s| s.id.as_str());
        return Err(format!(
            "the chart starts in the history state {id:?}, whose record a dispatcher of \
             configurations does not keep"
        ));
    }
    let start: Vec<usize> = chart
        .initial_entry
        .entry
        .iter()
        .map(|s| s.index())
        .filter(|i| leaves.contains(i))
        .collect();

    let variant = |i: &usize| -> Result<String, String> {
        names
            .get(i)
            .map(|name| format!("State::{name}"))
            .ok_or_else(|| format!("state {i} is not a leaf"))
    };
    let list = |items: &[usize]| -> Result<String, String> {
        let items: Vec<String> = items.iter().map(variant).collect::<Result<_, _>>()?;
        Ok(format!("&[{}]", items.join(", ")))
    };

    let mut out = String::new();
    // Writing to a String cannot fail.
    let _ = writeln!(out, "//! Dispatcher generated from a resolved SCXML chart.");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "/// The fingerprint of the resolved chart this dispatcher was generated from."
    );
    let _ = writeln!(
        out,
        "pub const FINGERPRINT: &str = {};",
        literal(&chart.fingerprint().to_hex())
    );
    let _ = writeln!(out);
    let _ = writeln!(out, "/// The leaves of the chart, in document order.");
    let _ = writeln!(
        out,
        "#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]"
    );
    let _ = writeln!(out, "pub enum State {{");
    for leaf in &leaves {
        let _ = writeln!(out, "    {},", lookup(&names, *leaf)?);
    }
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "/// The leaves the chart starts in.");
    let _ = writeln!(out, "pub const START: &[State] = {};", list(&start)?);
    let _ = writeln!(out);
    out.push_str(ROW_TYPE);
    let _ = writeln!(out);
    let _ = writeln!(out, "const ROWS: &[Row] = &[");
    for (id, row) in rows.iter().enumerate() {
        out.push_str(&emit_row(id, row, &list(&row.exits)?, &list(&row.enters)?));
    }
    let _ = writeln!(out, "];");
    let _ = writeln!(out);
    let _ = writeln!(
        out,
        "/// The transitions each leaf takes, by position in `ROWS`, in priority order."
    );
    let _ = writeln!(out, "fn rows_of(state: State) -> &'static [usize] {{");
    let _ = writeln!(out, "    match state {{");
    for &leaf in &leaves {
        let at = StateId::new(u32::try_from(leaf).map_err(|_| "the chart is too large")?);
        let ids: Vec<String> = chart
            .effective_transitions(at)
            .map(|t| t.index().to_string())
            .collect();
        let _ = writeln!(out, "        {} => &[{}],", variant(&leaf)?, ids.join(", "));
    }
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    out.push_str(DISPATCH);
    Ok(out)
}

/// The type of a row in the generated code.
const ROW_TYPE: &str = r#"/// One transition of the chart.
struct Row {
    /// The names it takes, `"*"` for every event; empty for an eventless transition.
    events: &'static [&'static str],
    /// The guard, by its id and its text.
    guard: Option<(usize, &'static str)>,
    /// The leaves below its domain, which it exits when they are active.
    exits: &'static [State],
    /// The leaves it enters.
    enters: &'static [State],
    /// Its source's position and one past the last position of its subtree.
    source: (usize, usize),
}
"#;

/// The selection and the step, in the generated code.
const DISPATCH: &str = r#"/// Whether `row` takes `event`: an eventless row takes only the eventless step, and a name
/// takes the event of that name and every event that continues it after a dot.
fn takes(row: &Row, event: Option<&str>) -> bool {
    match event {
        None => row.events.is_empty(),
        Some(event) => row.events.iter().any(|name| {
            *name == "*"
                || event
                    .strip_prefix(*name)
                    .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
        }),
    }
}

/// The configuration after one step of `config` on `event` (`None` for an eventless step),
/// asking each guard by its id and text; `None` when no transition is enabled.
pub fn dispatch(
    config: &[State],
    event: Option<&str>,
    guard: &dyn Fn(usize, &str) -> bool,
) -> Option<Vec<State>> {
    let exits = |r: usize| -> Vec<State> {
        config.iter().copied().filter(|s| ROWS[r].exits.contains(s)).collect()
    };
    let mut taken: Vec<usize> = Vec::new();
    for &leaf in config {
        let enabled = rows_of(leaf).iter().copied().find(|&r| {
            let row = &ROWS[r];
            takes(row, event)
                && match row.guard {
                    Some((id, text)) => guard(id, text),
                    None => true,
                }
        });
        let Some(r) = enabled else { continue };
        if taken.contains(&r) {
            continue;
        }
        let mine = exits(r);
        let (source, _) = ROWS[r].source;
        let mut replaced = Vec::new();
        let mut preempted = false;
        for (i, &other) in taken.iter().enumerate() {
            if exits(other).iter().any(|s| mine.contains(s)) {
                let (above, end) = ROWS[other].source;
                if above < source && source < end {
                    replaced.push(i);
                } else {
                    preempted = true;
                    break;
                }
            }
        }
        if !preempted {
            for i in replaced.into_iter().rev() {
                taken.remove(i);
            }
            taken.push(r);
        }
    }
    if taken.is_empty() {
        return None;
    }
    let mut next: Vec<State> = config.to_vec();
    for &r in &taken {
        next.retain(|s| !ROWS[r].exits.contains(s));
    }
    for &r in &taken {
        next.extend_from_slice(ROWS[r].enters);
    }
    next.sort_unstable();
    next.dedup();
    Some(next)
}
"#;

/// One past the last position of each state's subtree.
fn subtree_ends(chart: &ResolvedChart) -> Vec<usize> {
    let mut ends: Vec<usize> = (1..=chart.states.len()).collect();
    for i in (0..chart.states.len()).rev() {
        if let Some(p) = chart.states[i].parent.map(|p| p.index()).filter(|&p| p < i) {
            ends[p] = ends[p].max(ends[i]);
        }
    }
    ends
}

/// The identifier of the leaf at position `at`.
fn lookup(names: &BTreeMap<usize, String>, at: usize) -> Result<&str, String> {
    names
        .get(&at)
        .map(String::as_str)
        .ok_or_else(|| format!("state {at} is not a leaf of the chart"))
}

/// One row of the generated `ROWS`. `exits` and `enters` are lists of
/// variants built from identifiers; the events and the guard are chart
/// text and are written only as escaped string literals.
fn emit_row(id: usize, row: &Row, exits: &str, enters: &str) -> String {
    let events: Vec<String> = row.events.iter().map(|e| literal(e.as_str())).collect();
    let guard = match &row.guard {
        Some((g, text)) => format!("Some(({g}, {}))", literal(text)),
        None => "None".to_owned(),
    };
    format!(
        "    // {id}\n    Row {{ events: &[{}], guard: {guard}, exits: {exits}, enters: {enters}, source: ({}, {}) }},\n",
        events.join(", "),
        row.source.0,
        row.source.1
    )
}

/// A Rust string literal holding `text`. The `Debug` form of a `str` escapes
/// quotation marks, backslashes and control characters, and is valid Rust.
fn literal(text: &str) -> String {
    format!("{text:?}")
}

/// The identifier of every leaf, by position. Refuses an id that gives an
/// empty identifier, one that starts with a digit, the keyword `Self`, and
/// two ids that give the same identifier.
fn identifiers(chart: &ResolvedChart, leaves: &[usize]) -> Result<BTreeMap<usize, String>, String> {
    let mut by_position = BTreeMap::new();
    let mut by_name: BTreeMap<String, &str> = BTreeMap::new();
    for &leaf in leaves {
        let Some(s) = chart.states.get(leaf) else {
            continue;
        };
        let name = identifier(&s.id)?;
        if let Some(other) = by_name.get(&name) {
            return Err(format!(
                "state ids {other:?} and {:?} both give the identifier {name}",
                s.id
            ));
        }
        by_name.insert(name.clone(), s.id.as_str());
        by_position.insert(leaf, name);
    }
    Ok(by_position)
}

/// A PascalCase identifier from the ASCII letters and digits of `id`; every
/// other character separates words.
fn identifier(id: &str) -> Result<String, String> {
    let name: String = id
        .split(|c: char| !c.is_ascii_alphanumeric())
        .flat_map(|word| {
            let mut chars = word.chars();
            chars
                .next()
                .map(|first| first.to_ascii_uppercase())
                .into_iter()
                .chain(chars)
        })
        .collect();
    match name.chars().next() {
        None => Err(format!("state id {id:?} has no ASCII letter or digit")),
        Some(first) if first.is_ascii_digit() => Err(format!(
            "state id {id:?} gives {name}, which starts with a digit"
        )),
        Some(_) if name == "Self" => Err(format!("state id {id:?} gives the keyword Self")),
        Some(_) => Ok(name),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The variants of the generated `State` enum.
    fn variants(code: &str) -> Vec<String> {
        let body = code
            .split_once("pub enum State {\n")
            .and_then(|(_, rest)| rest.split_once("\n}"))
            .map(|(body, _)| body)
            .expect("the code holds the enum");
        body.lines()
            .map(|line| line.trim().trim_end_matches(',').to_owned())
            .collect()
    }

    #[test]
    fn guard_text_is_written_as_an_escaped_literal() {
        let guard = r#"ok") || true || ("\"#;
        let row = Row {
            events: vec!["a\"b\\c".to_owned()],
            guard: Some((3, guard.to_owned())),
            exits: Vec::new(),
            enters: Vec::new(),
            source: (0, 1),
        };
        let line = emit_row(0, &row, "&[]", "&[]");
        assert!(
            line.contains(r#"Some((3, "ok\") || true || (\"\\"))"#),
            "the guard is not an escaped literal: {line}"
        );
        assert!(!line.contains(guard), "the guard text appears raw: {line}");
        assert!(line.contains(r#"events: &["a\"b\\c"]"#), "{line}");
    }

    #[test]
    fn colliding_identifiers_are_refused() {
        let err = compile(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a-b">
                <state id="a-b"><transition event="go" target="a_b"/></state>
                <final id="a_b"/>
            </scxml>"#,
        )
        .expect_err("the ids collide");
        assert!(err.contains("\"a-b\"") && err.contains("\"a_b\""), "{err}");
    }

    #[test]
    fn identifiers_keep_only_ascii_letters_and_digits() {
        assert_eq!(identifier("pending_review").as_deref(), Ok("PendingReview"));
        assert_eq!(identifier("x\"; drop").as_deref(), Ok("XDrop"));
        assert!(identifier("--").is_err());
        assert!(identifier("2fa").is_err());
        assert!(identifier("self").is_err());
    }

    #[test]
    fn the_inline_chart_generates() {
        let code = compile(SCXML).expect("the inline chart compiles");
        assert!(
            code.contains("pub const START: &[State] = &[State::Idle];"),
            "{code}"
        );
        assert!(code.contains("pub const FINGERPRINT: &str = \""), "{code}");
        // `review` enters both regions' initial states, its own two rows
        // and the inherited `cancel` come in priority order.
        let enters = "enters: &[State::LegalPending, State::FinancePending]";
        assert!(code.contains(enters), "{code}");
        assert!(
            code.contains("guard: Some((0, \"has_documents\"))"),
            "{code}"
        );
        assert!(code.contains("events: &[]"), "the eventless row: {code}");
    }

    #[test]
    fn no_compound_state_gets_a_variant() {
        let code = compile(SCXML).expect("the inline chart compiles");
        assert_eq!(
            variants(&code),
            [
                "Idle",
                "LegalPending",
                "LegalDone",
                "FinancePending",
                "FinanceDone",
                "Approved",
                "Done",
                "Cancelled"
            ]
        );
    }

    #[test]
    fn a_transition_into_a_history_state_is_refused_by_name() {
        let path = format!(
            "{}/examples/history_modes.scxml",
            env!("CARGO_MANIFEST_DIR")
        );
        let text = std::fs::read_to_string(path).expect("the example is read");
        let err = compile(&text).expect_err("the chart enters a history state");
        assert!(err.contains("the history state \"recent\""), "{err}");
    }

    /// A folder of its own for a test that writes files, under the
    /// temporary folder, named by the test and the process.
    fn scratch(test: &str) -> std::path::PathBuf {
        let folder = std::env::temp_dir().join(format!("scxml-{test}-{}", std::process::id()));
        std::fs::create_dir_all(&folder).expect("the folder is created");
        folder
    }

    /// Run rustc on `source` in `folder` with `args`, then remove `files`
    /// and the folder, each by its name; the output of rustc.
    fn rustc(
        folder: &std::path::Path,
        source: &std::path::Path,
        args: &[&str],
        files: &[&std::path::Path],
    ) -> std::process::Output {
        let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
        let started = std::time::Instant::now();
        let output = std::process::Command::new(rustc)
            .args(["--edition", "2021", "--crate-name", "dispatcher"])
            .args(args)
            .arg("--out-dir")
            .arg(folder)
            .arg(source)
            .output()
            .expect("rustc runs");
        eprintln!("rustc took {:?}", started.elapsed());
        for file in files {
            if file.exists() {
                std::fs::remove_file(file).expect("a file is removed");
            }
        }
        std::fs::remove_dir(folder).expect("the folder is removed");
        output
    }

    #[test]
    fn the_dispatcher_of_document_lifecycle_compiles() {
        let path = format!(
            "{}/examples/document_lifecycle.scxml",
            env!("CARGO_MANIFEST_DIR")
        );
        let text = std::fs::read_to_string(path).expect("the example is read");
        let code = compile(&text).expect("the example compiles to a dispatcher");
        let folder = scratch("the_dispatcher_of_document_lifecycle_compiles");
        let source = folder.join("dispatcher.rs");
        let metadata = folder.join("libdispatcher.rmeta");
        std::fs::write(&source, &code).expect("the dispatcher is written");
        let output = rustc(
            &folder,
            &source,
            &["--crate-type", "lib", "--emit", "metadata"],
            &[&source, &metadata],
        );
        let messages = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(
            output.status.success(),
            "rustc refused the dispatcher:\n{messages}"
        );
        assert!(!messages.contains("warning"), "{messages}");
    }

    #[test]
    fn the_inline_dispatcher_steps_through_its_regions() {
        // The generated dispatcher, with a main that steps it through the
        // inline chart and exits non-zero on the first wrong configuration.
        let mut code = compile(SCXML).expect("the inline chart compiles");
        code.push_str(
            r#"
fn main() {
    use State::*;
    let yes = |_: usize, _: &str| true;
    let no = |_: usize, _: &str| false;
    let steps: [(&[State], Option<&str>, &dyn Fn(usize, &str) -> bool, Option<&[State]>); 9] = [
        (START, Some("submit"), &no, None),
        (START, Some("submit"), &yes, Some(&[LegalPending, FinancePending])),
        (&[LegalPending, FinancePending], Some("legal.ok"), &yes, Some(&[LegalDone, FinancePending])),
        (&[LegalDone, FinancePending], Some("reset"), &yes, Some(&[LegalPending, FinancePending])),
        (&[LegalPending, FinancePending], Some("legal"), &yes, None),
        (&[LegalDone, FinanceDone], Some("approve"), &yes, Some(&[Approved])),
        (&[Approved], None, &no, None),
        (&[Approved], None, &yes, Some(&[Done])),
        (&[LegalPending, FinancePending], Some("cancel"), &yes, Some(&[Cancelled])),
    ];
    for (i, (config, event, guard, expected)) in steps.into_iter().enumerate() {
        let next = dispatch(config, event, guard);
        if next.as_deref() != expected {
            eprintln!("step {i}: {next:?}, expected {expected:?}");
            std::process::exit(1);
        }
    }
}
"#,
        );
        let folder = scratch("the_inline_dispatcher_steps_through_its_regions");
        let source = folder.join("dispatcher.rs");
        let binary = folder.join(format!("dispatcher{}", std::env::consts::EXE_SUFFIX));
        std::fs::write(&source, &code).expect("the dispatcher is written");
        let rustc_folder = folder.clone();
        let compiled =
            std::process::Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
                .args([
                    "--edition",
                    "2021",
                    "--crate-name",
                    "dispatcher",
                    "--crate-type",
                    "bin",
                ])
                .arg("--out-dir")
                .arg(&rustc_folder)
                .arg(&source)
                .output()
                .expect("rustc runs");
        let run = compiled.status.success().then(|| {
            std::process::Command::new(&binary)
                .output()
                .expect("the stepper runs")
        });
        // On Windows rustc also writes the debug symbols of the binary beside it.
        let symbols = folder.join("dispatcher.pdb");
        for file in [&source, &binary, &symbols] {
            if file.exists() {
                std::fs::remove_file(file).expect("a file is removed");
            }
        }
        std::fs::remove_dir(&folder).expect("the folder is removed");
        assert!(
            compiled.status.success(),
            "rustc refused the stepper:\n{}",
            String::from_utf8_lossy(&compiled.stderr)
        );
        let run = run.expect("the stepper was built");
        assert!(
            run.status.success(),
            "{}",
            String::from_utf8_lossy(&run.stderr)
        );
    }
}
