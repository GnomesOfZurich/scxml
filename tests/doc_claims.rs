//! What the pages under `docs/` and the security policy say of the crate and
//! no other test holds:
//! the source tree, the dependencies, the limits given as numbers, and what
//! the diagrams and the refusals of a reader show, the order of the event
//! catalogue and the end of a composed chart.

#![cfg(all(
    feature = "xml",
    feature = "json",
    feature = "export",
    feature = "xstate",
    feature = "interpret",
    feature = "codegen"
))]

use std::collections::BTreeSet;
use std::path::PathBuf;

use scxml::codegen::{DEFAULT_MAX_OUTPUT_BYTES, MAX_CHART_SIZE, MAX_CHART_SIZE_WITH_SERDE};
use scxml::compose::compose;
use scxml::export::{dot, dot::to_dot, mermaid, mermaid::to_mermaid};
use scxml::interpret::guards_by_text;
use scxml::sanitize::InputLimits;
use scxml::simulate::Simulator;
use scxml::validate::diagnose;
use scxml::{
    Depth, MAX_ACTION_DEPTH, State, Statechart, Transition, XmlOptions, parse_json, parse_xml,
    parse_xstate, resolve,
};

const ARCHITECTURE: &str = include_str!("../docs/architecture.md");
const CAPABILITIES: &str = include_str!("../docs/capabilities.md");
const SECURITY: &str = include_str!("../SECURITY.md");

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

/// The entries of the page's tree under `src/`, and those beside it.
fn tree() -> (BTreeSet<String>, BTreeSet<String>) {
    let block = ARCHITECTURE
        .split("## Crate structure")
        .nth(1)
        .and_then(|rest| rest.split("```").nth(1))
        .expect("the page draws the tree");
    let (mut inside, mut beside) = (BTreeSet::new(), BTreeSet::new());
    for line in block.lines().filter(|line| line.contains(" - ")) {
        let entry = line.split_whitespace().next().expect("an entry").to_owned();
        if line.starts_with(' ') {
            inside.insert(entry);
        } else {
            beside.insert(entry);
        }
    }
    (inside, beside)
}

#[test]
fn the_architecture_page_lists_every_module_of_the_library() {
    let (inside, beside) = tree();
    let src = root().join("src");
    for entry in &inside {
        assert!(src.join(entry).exists(), "src/{entry} does not exist");
    }
    // A module is one entry, by its file or by the folder of its parts.
    let stem = |name: &str| {
        name.trim_end_matches('/')
            .trim_end_matches(".rs")
            .to_owned()
    };
    let listed: BTreeSet<String> = inside.iter().map(|name| stem(name)).collect();
    let mut present: BTreeSet<String> = std::fs::read_dir(&src)
        .expect("src/ is readable")
        .map(|entry| entry.expect("an entry").file_name())
        .map(|name| stem(name.to_str().expect("a name in UTF-8")))
        .collect();
    // The doc-tests of the pages, which exist only under `cfg(doctest)`.
    assert!(present.remove("readme"));
    assert_eq!(listed, present);
    // The published package leaves some folders out.
    if root().join("lean").is_dir() {
        for entry in beside {
            assert!(root().join(&entry).is_dir(), "{entry} is no folder");
        }
    }
}

/// The names of the packages the library is built from with every feature:
/// the dependencies its manifest names, and all the lockfile gives below
/// them. The dev-dependencies of the library and of the other members of the
/// workspace are no part of it.
fn dependencies() -> BTreeSet<String> {
    let read = |name: &str| std::fs::read_to_string(root().join(name)).expect("the file reads");
    let manifest = read("Cargo.toml");
    let lock = read("Cargo.lock");
    let below = |package: &str| -> Vec<String> {
        lock.split("[[package]]")
            .filter(|entry| entry.contains(&format!("\nname = \"{package}\"\n")))
            .flat_map(|entry| {
                let list = entry.split("dependencies = [").nth(1).unwrap_or("");
                let list = list.split(']').next().unwrap_or("");
                list.split(',')
                    .filter_map(|item| item.trim().trim_matches('"').split(' ').next())
                    .filter(|name| !name.is_empty())
                    .map(str::to_owned)
                    .collect::<Vec<_>>()
            })
            .collect()
    };
    // One table names them all here; each has its own in the manifest cargo
    // writes for the published package.
    let mut open = Vec::new();
    for section in manifest.split("\n[") {
        if let Some(table) = section.strip_prefix("dependencies]") {
            let lines = table.lines().filter(|line| !line.starts_with('#'));
            open.extend(lines.filter_map(|line| Some(line.split_once(" = ")?.0.to_owned())));
        } else if let Some(table) = section.strip_prefix("dependencies.") {
            open.extend(table.split(']').next().map(str::to_owned));
        }
    }
    let mut seen = BTreeSet::new();
    while let Some(name) = open.pop() {
        if seen.insert(name.clone()) {
            open.extend(below(&name));
        }
    }
    seen
}

#[test]
fn the_library_depends_on_no_async_runtime_and_no_web_framework() {
    let names = dependencies();
    for present in ["quick-xml", "serde_json", "rkyv", "memchr"] {
        assert!(names.contains(present), "{present} is not found: {names:?}");
    }
    for absent in [
        "tokio",
        "async-std",
        "smol",
        "axum",
        "actix-web",
        "rocket",
        "poem",
        "hyper",
    ] {
        assert!(!names.contains(absent), "the library depends on {absent}");
    }
}

#[test]
fn the_pages_give_the_limits_the_code_has() {
    let generator = format!(
        "more than {} states, events or guard texts (`MAX_CHART_SIZE`), or {} with serde derives",
        thousands(MAX_CHART_SIZE),
        thousands(MAX_CHART_SIZE_WITH_SERDE)
    );
    assert!(CAPABILITIES.contains(&generator), "{generator}");
    let depth = format!("the default depth of {}", scxml::DEFAULT_MAX_DEPTH);
    assert!(CAPABILITIES.contains(&depth), "{depth}");

    // "so does the 1,000th refusal": one attribute at fault in each of
    // 1,200 states, of which the reading records the first 1,000.
    assert!(CAPABILITIES.contains("and so does the 1,000th refusal"));
    let states: String = (0..1_200)
        .map(|i| format!("<state id=\"s{i}\" wrong=\"\"/>"))
        .collect();
    let text = format!(
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\">{states}</scxml>"
    );
    let found = diagnose(&text, &XmlOptions::default());
    let refused = found
        .errors
        .iter()
        .filter(|finding| format!("{finding:?}").contains("UnexpectedAttribute"))
        .count();
    assert_eq!(refused, 1_000);
}

/// `n` with a comma between each three digits.
fn thousands(n: usize) -> String {
    let digits = n.to_string();
    let mut text = String::new();
    for (i, digit) in digits.chars().enumerate() {
        if i > 0 && (digits.len() - i).is_multiple_of(3) {
            text.push(',');
        }
        text.push(digit);
    }
    text
}

/// The bounds a caller who changes nothing has, as the threat model gives
/// them.
#[test]
fn the_security_policy_gives_the_default_bounds() {
    const MIB: usize = 1024 * 1024;
    let input = InputLimits::default();
    let step = scxml::interpret::Limits::default();
    let resolved = scxml::ResolveLimits::default();
    let mut said = vec![
        format!("`max_input_bytes` ({} MB)", input.max_input_bytes() / MIB),
        format!(
            "`max_depth` ({} by default, at most {})",
            input.max_depth().get(),
            Depth::CEILING
        ),
        format!("(`max_depth` {} by default)", input.max_depth().get()),
        format!(
            "(by default {} MB, {} states, {} transitions)",
            input.max_input_bytes() / MIB,
            thousands(input.max_states()),
            thousands(input.max_transitions())
        ),
        format!(
            "({} MiB of text by default",
            resolved.max_json_bytes() / MIB
        ),
        format!("actions at most {MAX_ACTION_DEPTH} levels deep"),
        format!(
            "its microsteps ({} by default)",
            thousands(step.max_microsteps())
        ),
        format!("the actions it returns ({})", thousands(step.max_actions())),
        format!(
            "its queued internal events ({})",
            thousands(step.max_queued_events())
        ),
        format!(
            "`DEFAULT_MAX_OUTPUT_BYTES` ({} MiB)",
            DEFAULT_MAX_OUTPUT_BYTES / MIB
        ),
    ];
    #[cfg(feature = "rkyv")]
    said.push(format!(
        "a byte bound ({} MiB by default)",
        scxml::ArchiveLimits::default().max_bytes() / MIB
    ));
    said.retain(|bound| !SECURITY.contains(bound.as_str()));
    assert!(said.is_empty(), "SECURITY.md does not say: {said:#?}");
}

#[test]
fn the_diagrams_show_what_the_capabilities_page_says() {
    let chart = parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" initial="p">
          <parallel id="p">
            <state id="a"><onentry><log label="came"/></onentry><onexit><log label="went"/></onexit></state>
            <state id="b"/>
            <transition event="ok" target="end" gnomes:quorum="3"/>
            <transition target="end" delay="PT48H"/>
          </parallel>
          <final id="end"/>
        </scxml>"#,
    )
    .expect("the chart reads");
    let dot = to_dot(&chart);
    for part in ["PT48H", "⚡3", "entry/ log(came)", "exit/ log(went)"] {
        assert!(dot.contains(part), "DOT leaves out {part}:\n{dot}");
    }
    let mermaid = to_mermaid(&chart);
    assert!(
        mermaid.lines().any(|line| line.trim() == "--"),
        "Mermaid separates no regions:\n{mermaid}"
    );
    // "`to_*()`, which returns a `String`, and `write_*()`, which streams".
    let (mut streamed_dot, mut streamed_mermaid) = (String::new(), String::new());
    dot::write_dot(&chart, &mut streamed_dot).expect("a string takes the text");
    mermaid::write_mermaid(&chart, &mut streamed_mermaid).expect("a string takes the text");
    assert_eq!((streamed_dot, streamed_mermaid), (dot, mermaid));
}

#[test]
fn a_json_fault_names_its_place() {
    // Text that is no JSON: a line and a column, from both readers.
    for refusal in [
        parse_json("{\n  \"initial\": [,]\n}").map(drop),
        parse_xstate("{\n  \"initial\": [,]\n}").map(drop),
    ] {
        let text = refusal.expect_err("no JSON").to_string();
        assert!(text.contains("line 2 column"), "{text}");
    }
    // JSON of another shape than a chart: the place in it.
    let text =
        parse_json(r#"{"initial": ["a"], "states": [{"id": "a", "kind": "atomic", "x": 1}]}"#)
            .expect_err("an unknown key")
            .to_string();
    assert!(
        text.contains("line 1 column") || text.contains("/states/0"),
        "{text}"
    );
    let text = parse_xstate(r#"{"initial": "a", "states": {"a": {"type": "odd"}}}"#)
        .expect_err("an unknown type")
        .to_string();
    assert!(text.contains("/states/a"), "{text}");
}

#[test]
fn the_event_catalogue_is_sorted() {
    let mut first = State::atomic("a");
    for event in ["zeta", "alpha.two", "mid", "alpha"] {
        first.transitions.push(Transition::new(event, "b"));
    }
    let chart = Statechart::new("a", vec![first, State::final_state("b")]);
    let ir = resolve(&chart).expect("the chart resolves");
    assert_eq!(ir.events, ["alpha", "alpha.two", "mid", "zeta"]);
}

/// "The composed chart halts only if the caller adds a transition on the
/// parallel state's done event to a top-level final state."
#[test]
fn a_composed_chart_halts_only_on_a_transition_the_caller_adds() {
    let mut open = State::atomic("open");
    open.transitions.push(Transition::new("close", "closed"));
    let part = Statechart::new("open", vec![open, State::final_state("closed")]);
    let composed = compose("both", &[("x", &part), ("y", &part)]).expect("the parts compose");
    let mut joined = composed.clone();
    joined.states[0]
        .transitions
        .push(Transition::new("done.state.both", "end"));
    joined.states.push(State::final_state("end"));

    for (chart, halts) in [(&composed, false), (&joined, true)] {
        let answers = guards_by_text(|_guard| true, |_quorum| true);
        let mut run = Simulator::new(chart, answers);
        assert!(!run.is_final());
        run.send("close").expect("both parts close");
        assert_eq!(run.is_final(), halts, "{:?}", run.configuration());
    }
}
