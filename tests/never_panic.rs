//! Hostile input for every parser and walker: each call must return, with a
//! value or an error, and must not panic, abort or run without end.
//!
//! Three kinds of test:
//!
//! - arbitrary text, from a strategy of XML, JSON and XState fragments mixed
//!   with arbitrary strings, into every parser, the untrusted XState importer
//!   among them, whose accepted charts must pass `validate`, and the readers
//!   that take a depth at `Depth::CEILING`; the resolved
//!   chart's JSON, written and then spliced, into both of its readers; and
//!   duration texts into the duration parser;
//! - arbitrary charts, from a strategy over the model types written here and
//!   not filtered through `validate` (states of every kind nested a few
//!   levels, empty and repeated ids, transitions and actions of every kind
//!   with arbitrary strings, `<if>` actions with arbitrary branch counts),
//!   through validation, every exporter, stats, flatten, resolve, the state
//!   index and the simulator, the resolved chart through the check, the
//!   fingerprint, the code generator and the interpreter (with the calls
//!   that read a configuration the caller hands over, on configurations no
//!   run produces, and the reachable states), and in pairs (two
//!   charts drawn apart, or a chart and an edited copy that keeps its ids)
//!   through diff and is_equivalent both ways;
//! - the inputs of the fixes of this release, as named cases, each asserting
//!   what its fix does (the refusal by name, the bound) besides the time.
//!
//! Every call runs on a thread of its own and is given a time limit, so a
//! call that never returns fails its test instead of hanging the suite. A
//! stack overflow aborts the whole test process: that is the failure the
//! deep-nesting cases look for. A property writes the input of each call to
//! a file before it makes the call (see [`returns_on`]), so a call that never
//! returns leaves its input behind even when the run is stopped before
//! shrinking ends. Those files are kept on purpose, under Cargo's
//! `CARGO_TARGET_TMPDIR` and not under the system's temporary directory: they
//! are the failure inputs that CI uploads, and no test removes them.

use std::io::Write as _;
use std::path::PathBuf;
use std::sync::mpsc;
use std::thread;
use std::time::Duration;

use compact_str::CompactString;
use proptest::option;
use proptest::prelude::*;
use proptest::sample::Index;
use scxml::Depth;
use scxml::ScxmlError;
use scxml::diff::{diff, is_equivalent};
use scxml::export::{dot, json, mermaid, xml};
use scxml::model::{
    Action, ActionKind, Binding, DataItem, DataModel, DataValue, ElseIf, HistoryKind, SendMessage,
    State, StateKind, Statechart, Transition, TransitionType, ValueOrExpr,
};
use scxml::parse::sanitize::{InputLimits, check, parse_json_untrusted, parse_untrusted};
use scxml::validate::liveness::validate_liveness;
use scxml::validate::structural::collect_structural_errors;
use scxml::{
    IsoDuration, ResolvedChart, StateIndex, flatten, parse_json, parse_xml, resolve, stats,
    validate, validate_all, validate_report,
};
#[cfg(feature = "interpret")]
use scxml::{interpret::guards_by_text, simulate::Simulator};

#[path = "common/hostile_ir.rs"]
pub mod hostile_ir;

const NS: &str = "http://www.w3.org/2005/07/scxml";
const EXT_NS: &str = "http://gnomes.dev/scxml";

/// How long one call may take before it counts as never returning: the
/// hang guard of every test of the crate. Generous: the coverage build is
/// instrumented and slow.
const ANSWER_WITHIN: Duration = Duration::from_secs(60);

/// The stack of the threads that parse deeply nested documents, as small as
/// the parser's own tests use: 65 levels of a debug build fit in it.
const SMALL_STACK: usize = 1024 * 1024;

/// The stack of the threads that walk generated charts.
const WALK_STACK: usize = 8 * 1024 * 1024;

/// The configuration of the properties: the default (which reads
/// `PROPTEST_CASES` and `PROPTEST_MAX_SHRINK_TIME`), with shrinking bounded
/// to five minutes when the environment sets no bound. Each shrinking step
/// of a case that does not return costs [`ANSWER_WITHIN`] and leaves one more
/// thread running, so unbounded shrinking can outlast the job before proptest
/// prints the input; the input file of [`returns_on`] keeps it either way.
fn config() -> ProptestConfig {
    let config = ProptestConfig::default();
    let max_shrink_time = match config.max_shrink_time {
        0 => 300_000,
        set => set,
    };
    ProptestConfig {
        max_shrink_time,
        ..config
    }
}

/// Run `f` on a thread with a stack of `stack` bytes and wait for it, at most
/// [`ANSWER_WITHIN`].
fn answer<T: Send + 'static>(
    what: &str,
    stack: usize,
    f: impl FnOnce() -> T + Send + 'static,
) -> Result<T, mpsc::RecvTimeoutError> {
    let (tx, rx) = mpsc::channel();
    let spawned = thread::Builder::new().stack_size(stack).spawn(move || {
        let _ = tx.send(f());
    });
    if let Err(e) = spawned {
        panic!("{what}: the thread did not start: {e}");
    }
    rx.recv_timeout(ANSWER_WITHIN)
}

/// Run `f` on a thread with a stack of `stack` bytes and wait for it. A panic
/// or no answer within [`ANSWER_WITHIN`] fails the test, naming `what`.
fn returns<T: Send + 'static>(
    what: &str,
    stack: usize,
    f: impl FnOnce() -> T + Send + 'static,
) -> T {
    match answer(what, stack, f) {
        Ok(v) => v,
        Err(mpsc::RecvTimeoutError::Timeout) => {
            panic!("{what}: no answer within {ANSWER_WITHIN:?}")
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => panic!("{what}: panicked"),
    }
}

/// The file in which `property` keeps an input:
/// `<target>/tmp/never_panic/<property>.<extension>`.
fn input_file(property: &str, extension: &str) -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("never_panic");
    std::fs::create_dir_all(&dir)
        .unwrap_or_else(|e| panic!("{property}: {} cannot be made: {e}", dir.display()));
    dir.join(format!("{property}.{extension}"))
}

/// At most 4,000 characters of an input, for a failure message.
fn shown(input: &str) -> String {
    let mut cut: String = input.chars().take(4_000).collect();
    if cut.len() < input.len() {
        cut.push_str("\n[cut]");
    }
    cut
}

/// [`returns`] for one case of `property`. `input` is written to
/// `<property>.input` before the call, so the input of a call that never
/// returns survives even a run that is stopped while proptest shrinks; a
/// call that runs out of time is also appended to `<property>.hangs`, whose
/// first entry is then the input as generated, before any shrinking. A panic
/// or a time-out names both files and shows the input.
fn returns_on<T: Send + 'static>(
    property: &str,
    input: &str,
    f: impl FnOnce() -> T + Send + 'static,
) -> T {
    let path = input_file(property, "input");
    std::fs::write(&path, input)
        .unwrap_or_else(|e| panic!("{property}: {} cannot be written: {e}", path.display()));
    match answer(property, WALK_STACK, f) {
        Ok(v) => v,
        Err(mpsc::RecvTimeoutError::Timeout) => {
            let hangs = input_file(property, "hangs");
            let kept = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&hangs)
                .and_then(|mut file| writeln!(file, "{input}\n-- end of input --"));
            panic!(
                "{property}: no answer within {ANSWER_WITHIN:?}; the input is in {} (kept in {}: {kept:?}):\n{}",
                path.display(),
                hangs.display(),
                shown(input)
            )
        }
        Err(mpsc::RecvTimeoutError::Disconnected) => panic!(
            "{property}: panicked; the input is in {}:\n{}",
            path.display(),
            shown(input)
        ),
    }
}

/// A chart as text a test can read back: its JSON export, which `parse_json`
/// reads back equal, or its debug form when it has none.
fn chart_input(chart: &Statechart) -> String {
    json::to_json_string(chart).unwrap_or_else(|_| format!("{chart:#?}"))
}

/// Every parser on one text. A chart a parser returns is walked too.
fn parse_everything(text: &str) {
    if let Ok(chart) = parse_xml(text) {
        walk(&chart);
    }
    if let Ok(chart) = parse_untrusted(text, &InputLimits::default()) {
        walk(&chart);
    }
    if let Ok(chart) = parse_json(text) {
        walk(&chart);
    }
    if let Ok(chart) = parse_json_untrusted(text, &InputLimits::default()) {
        walk(&chart);
    }
    #[cfg(feature = "xstate")]
    if let Ok(chart) = scxml::parse_xstate(text) {
        walk(&chart);
    }
    #[cfg(feature = "xstate")]
    if let Ok(chart) = scxml::xstate::parse_xstate_untrusted(text, &InputLimits::default()) {
        untrusted_xstate_holds(&chart);
        walk(&chart);
    }
    // The readers that take a depth, at the greatest depth a limit holds.
    let ceiling = Depth::new(Depth::CEILING).expect("the ceiling is a depth");
    let deep = InputLimits::default().with_max_depth(ceiling);
    if let Ok(chart) = scxml::parse_json_with(text, &deep) {
        walk(&chart);
    }
    let options = scxml::XmlOptions::default().with_max_depth(ceiling);
    if let Ok(parsed) = scxml::parse_xml_with(text, &options) {
        walk(&parsed.chart);
    }
    #[cfg(feature = "xstate")]
    if let Ok((chart, _)) = scxml::xstate::parse_xstate_with(text, &deep) {
        walk(&chart);
    }
    diagnosis_holds(text, &options);
    let untrusted = scxml::XmlOptions::untrusted(InputLimits::default());
    diagnosis_holds(text, &untrusted);
}

/// What `diagnose` promises of any text: the refusal of the reader is among
/// its errors, a document that reads is read as the same chart, and every
/// range is one of the text.
fn diagnosis_holds(text: &str, options: &scxml::XmlOptions) {
    let found = scxml::diagnose(text, options);
    match scxml::parse_xml_located(text, options) {
        Ok(parsed) => assert_eq!(found.chart, Some(parsed.chart), "{text}"),
        Err(refusal) => assert!(
            found.errors.contains(&refusal),
            "{refusal:?} is not among {:?} for {text}",
            found.errors
        ),
    }
    let errors = found.errors.iter().map(|e| e.span);
    for span in errors.chain(found.warnings.iter().map(|w| w.span)) {
        assert!(text.get(span.range()).is_some(), "{span:?} of {text}");
    }
}

/// What the untrusted XState importer promises of a chart it accepts: it
/// passes `validate`, which its last check applies, and a machine the
/// exporter writes for it reads back through `parse_xstate`. The exporter
/// may refuse the chart (its refusals include forms the importer reads), and
/// the machine read back need not be the same chart: the round trip fills a
/// compound state's initial in and writes an exact key as a wildcard.
#[cfg(feature = "xstate")]
fn untrusted_xstate_holds(chart: &Statechart) {
    if let Err(e) = validate(chart) {
        panic!("parse_xstate_untrusted accepted a chart that validate refuses: {e}");
    }
    if let Ok(exported) = scxml::to_xstate(chart)
        && let Err(e) = scxml::parse_xstate(&exported)
    {
        panic!("parse_xstate refused the export of a chart parse_xstate_untrusted accepted: {e}");
    }
}

/// Every walker on one chart.
fn walk(chart: &Statechart) {
    let _ = validate(chart);
    let _ = validate_all(chart);
    let _ = validate_report(chart);
    let _ = validate_liveness(chart);
    let _ = collect_structural_errors(chart);
    let _ = check(chart, &InputLimits::default());

    let _ = dot::to_dot(chart);
    let _ = mermaid::to_mermaid(chart);
    if let Ok(exported) = xml::to_xml(chart) {
        let _ = parse_xml(&exported);
    }
    if let Ok(text) = json::to_json_string(chart) {
        let _ = parse_json(&text);
    }
    #[cfg(feature = "xstate")]
    if let Ok(text) = scxml::to_xstate(chart) {
        let _ = scxml::parse_xstate(&text);
    }

    let empty = Statechart::new("other", Vec::new());
    let _ = diff(chart, chart);
    let _ = diff(chart, &empty);
    let _ = diff(&empty, chart);
    let _ = stats(chart);
    let _ = flatten(chart);
    if let Ok(ir) = resolve(chart) {
        run_engines(&ir);
    }

    let index = StateIndex::new(chart);
    let bound = index.state_count() + 1;
    for (id, _) in index.iter() {
        let mut up = index.parent(id);
        let mut steps = 0;
        while let Some(parent) = up {
            steps += 1;
            assert!(steps <= bound, "the parent chain of '{id}' does not end");
            up = index.parent(parent);
        }
    }

    #[cfg(feature = "interpret")]
    {
        let mut sim = Simulator::new(chart, guards_by_text(|_| true, |_| true));
        let mut events: Vec<CompactString> = chart
            .iter_all_states()
            .flat_map(|s| s.transitions.iter().filter_map(|t| t.event.clone()))
            .take(16)
            .collect();
        events.push("never-sent".into());
        for event in events.iter().chain(events.iter()) {
            let _ = sim.send(event);
        }
        sim.reset();
    }

    #[cfg(feature = "rkyv")]
    archive_and_read(chart);
}

/// The most steps [`run_engines`] runs on one chart.
#[cfg(feature = "interpret")]
const STEPS: usize = 64;

/// The engines over one resolved chart: the check, the fingerprint and the
/// structured graph, the code generator with `codegen`, and with `interpret` the interpreter's
/// `Machine::try_new`, its initial step and at most [`STEPS`] steps on the
/// chart's own events under the default limits, every guard and quorum
/// holding, and the calls that read a configuration the caller hands over on
/// configurations no run produces. Every result is dropped: a refusal is an
/// answer.
fn run_engines(ir: &ResolvedChart) {
    let _ = ir.check();
    let _ = ir.fingerprint();
    let _ = scxml::export::graph::state_graph(ir);
    #[cfg(feature = "codegen")]
    let _ = scxml::codegen::generate(ir, &scxml::codegen::CodegenOptions::default());
    #[cfg(feature = "interpret")]
    interpret_steps(ir);
}

#[cfg(feature = "interpret")]
fn interpret_steps(ir: &ResolvedChart) {
    use scxml::interpret::{Env, Event, Limits, Machine};
    let Ok(machine) = Machine::try_new(ir) else {
        return;
    };
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards).with_limits(Limits::default());
    let Ok(start) = machine.initial(&env) else {
        return;
    };
    let mut configuration = start.configuration;
    hostile_configurations(&machine, &configuration);
    for name in ir.events.iter().cycle().take(STEPS) {
        match machine.step(&configuration, &Event::new(name.clone()), &env) {
            Ok(next) => configuration = next.configuration,
            Err(_) => return,
        }
    }
}

/// The calls that read a configuration the caller hands over, on
/// configurations no run produces: the machine's `check`, a step from it,
/// `Configuration::from_leaves` on its active states, and `restore` of a
/// snapshot of the chart that holds it; then `reachable` under a small bound.
/// The configurations name every state, in document order and reversed, one
/// state twice, a state the chart does not hold, the empty id, and history
/// records under every id, a history state's and others, of every state and
/// of none. Every result is dropped: a refusal is an answer.
#[cfg(feature = "interpret")]
fn hostile_configurations(
    machine: &scxml::interpret::Machine<&ResolvedChart>,
    reached: &scxml::interpret::Configuration,
) {
    use std::collections::BTreeMap;

    use scxml::interpret::{
        Configuration, Env, Event, ReachLimits, Snapshot, guards_by_text, reachable,
    };
    let ir = machine.ir();
    let ids: Vec<CompactString> = ir.states.iter().map(|s| s.id.clone()).collect();
    let mut reversed = ids.clone();
    reversed.reverse();
    let first: Vec<CompactString> = ids
        .iter()
        .take(1)
        .chain(ids.iter().take(1))
        .cloned()
        .collect();
    let stranger: Vec<CompactString> = vec!["never-a-state".into(), CompactString::default()];
    let mut half = reached.active.clone();
    half.truncate(reached.active.len() / 2);
    let actives = [
        ids.clone(),
        reversed,
        first,
        stranger.clone(),
        half,
        Vec::new(),
    ];
    let mut records: Vec<BTreeMap<CompactString, Vec<CompactString>>> = vec![BTreeMap::new()];
    records.push(ids.iter().map(|id| (id.clone(), ids.clone())).collect());
    records.push(ids.iter().map(|id| (id.clone(), Vec::new())).collect());
    records.push(
        stranger
            .iter()
            .map(|id| (id.clone(), stranger.clone()))
            .collect(),
    );
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let snapshot = machine.snapshot(reached).ok();
    for active in &actives {
        for history in &records {
            let cfg = Configuration {
                active: active.clone(),
                history: history.clone(),
            };
            let _ = machine.check(&cfg);
            if let Some(name) = ir.events.first() {
                let _ = machine.step(&cfg, &Event::new(name.clone()), &env);
            }
            let _ = Configuration::from_leaves(machine, active, history.clone());
            if let Some(snapshot) = &snapshot {
                let hostile = Snapshot {
                    active: active.clone(),
                    history: history.clone(),
                    ..snapshot.clone()
                };
                let _ = machine.restore(&hostile);
            }
        }
    }
    let _ = reachable(machine, &ReachLimits::default().with_max_pairs(256));
}

/// Diff and equivalence on two charts, both ways.
fn walk_pair(a: &Statechart, b: &Statechart) {
    let _ = diff(a, b);
    let _ = diff(b, a);
    let _ = is_equivalent(a, b);
    let _ = is_equivalent(b, a);
}

/// Archive `chart`, read it back through the checked reader, and walk what
/// it holds.
#[cfg(feature = "rkyv")]
fn archive_and_read(chart: &Statechart) {
    use rkyv::util::AlignedVec;
    let Ok(bytes) =
        rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(chart, AlignedVec::<16>::new())
    else {
        return;
    };
    read_archive(&bytes);
}

/// Read `bytes` through the checked reader; deserialize what it accepts.
#[cfg(feature = "rkyv")]
fn read_archive(bytes: &[u8]) {
    if let Ok(archived) = scxml::from_archived_bytes(bytes) {
        let _ = rkyv::deserialize::<Statechart, rkyv::rancor::Error>(archived);
    }
}

// ── Strategies: text ──────────────────────────────────────────────────────────

/// Pieces of SCXML, JSON and XState documents, hostile ones among them.
const FRAGMENTS: &[&str] = &[
    r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">"#,
    r#"<scxml xmlns:gnomes="http://gnomes.dev/scxml" initial="a b">"#,
    "</scxml>",
    r#"<state id="a">"#,
    r#"<state id="a" initial="b">"#,
    r#"<state id=" b ">"#,
    "</state>",
    r#"<state id="b"/>"#,
    r#"<parallel id="p">"#,
    "</parallel>",
    "<parallel/>",
    r#"<final id="f"/>"#,
    r#"<history id="h" type="deep">"#,
    "</history>",
    r#"<initial><transition target="a"/></initial>"#,
    r#"<transition event="e" target="a b" cond="x &amp;&amp; y"/>"#,
    r#"<transition event="e" type="internal" delay="PT1S" gnomes:quorum="3">"#,
    "</transition>",
    "<onentry>",
    "</onentry>",
    "<onexit>",
    "</onexit>",
    r#"<if cond="c">"#,
    r#"<elseif cond="d"/>"#,
    "<else/>",
    "</if>",
    r#"<foreach array="xs" item="x">"#,
    "</foreach>",
    r#"<raise event="x"/>"#,
    r#"<send event="e" target="t" delay="PT1S"/>"#,
    r#"<log label="l" expr="e"/>"#,
    "<script>a &lt; b</script>",
    r#"<gnomes:action name="n"><gnomes:param name="p" value="v"/></gnomes:action>"#,
    r#"<datamodel><data id="d" expr="1"/></datamodel>"#,
    "<!DOCTYPE x [<!ENTITY e \"eeeeeeee\">]>",
    "<!doctype x>",
    "<!--",
    "-->",
    "<![CDATA[",
    "]]>",
    "&amp;",
    "&#0;",
    "&#x110000;",
    "&nbsp;",
    "<x\"><!--",
    "<x'>",
    "\"",
    "'",
    "<",
    ">",
    "\u{0}",
    "\u{7}",
    "\u{e9}\u{3042}\u{10000}",
    "{",
    "}",
    "[",
    "]",
    ",",
    ":",
    r#""initial": ["a"]"#,
    r#""states": ["#,
    r#"{"id": "a", "kind": "compound", "children": ["#,
    r#""kind": {"type": "history"}"#,
    r#""transitions": [{"event": "go", "targets": ["b"]}]"#,
    r#"{"kind": {"type": "if", "cond": "c", "actions": [], "else_ifs": [{"cond": "d", "actions": []}], "else_actions": []}}"#,
    r#""on_entry": ["#,
    r#""id": "m", "initial": "a", "states": {"a": {"#,
    r#""type": "parallel""#,
    r#""on": {"GO": "b"}"#,
    r#""after": {"1000": "b"}"#,
    r#""always": [{"target": "a", "guard": "g"}]"#,
    "null",
    "18446744073709551616",
    "-1",
    "1e999",
];

fn arb_text() -> impl Strategy<Value = String> {
    prop::collection::vec(
        prop_oneof![
            4 => prop::sample::select(FRAGMENTS).prop_map(str::to_owned),
            1 => any::<String>(),
        ],
        0..40,
    )
    .prop_map(|pieces| pieces.concat())
}

/// The resolved chart's JSON: the IR of a drawn chart as `to_json_string`
/// writes it, the same text with a piece cut out and another put in its
/// place, and arbitrary text. A drawn chart `resolve` refuses gives the
/// empty text.
fn arb_ir_text() -> BoxedStrategy<String> {
    let written = arb_any_chart()
        .prop_map(|chart| {
            resolve(&chart)
                .ok()
                .and_then(|ir| ir.to_json_string().ok())
                .unwrap_or_default()
        })
        .boxed();
    let spliced = (written.clone(), any::<Index>(), 0..64usize, arb_str()).prop_map(
        |(text, at, cut, put)| {
            let start = floor_char_boundary(&text, at.index(text.len() + 1));
            let end = floor_char_boundary(&text, (start + cut).min(text.len()));
            format!("{}{put}{}", &text[..start], &text[end..])
        },
    );
    prop_oneof![
        2 => written,
        3 => spliced,
        1 => arb_text(),
    ]
    .boxed()
}

/// The greatest char boundary of `text` at or below `at`.
fn floor_char_boundary(text: &str, at: usize) -> usize {
    (0..=at.min(text.len()))
        .rev()
        .find(|&i| text.is_char_boundary(i))
        .unwrap_or(0)
}

/// Duration texts: `P`, digits and the designators in any order, with the
/// full stop, the comma and the white space the parser trims or refuses,
/// and arbitrary text.
fn arb_duration_text() -> impl Strategy<Value = String> {
    prop_oneof![
        4 => "[ \t\n\r\u{a0}]?P?[0-9YMWDTHS.,]{0,16}[ \t\n\r]?",
        2 => "[ \t]?[+-]?[0-9]{0,12}(\\.[0-9]{0,11})?[mM]?[sS]?[ \n]?",
        1 => "P([0-9]{1,11}[YMWD]){0,4}(T([0-9]{1,11}[HM]){0,2}([0-9]{1,11}(\\.[0-9]{0,10})?S)?)?",
        1 => any::<String>(),
    ]
}

// ── Strategies: charts ────────────────────────────────────────────────────────

/// Short strings, with empty ones, white space, multi-byte and control
/// characters among them, and now and then an arbitrary one.
fn arb_str() -> impl Strategy<Value = CompactString> {
    prop_oneof![
        3 => prop::sample::select(&["a", "b", "c", "s0", "go", "", " a", "a b", "\u{e9}", "x<&\"'", "\u{7}"][..])
            .prop_map(CompactString::from),
        1 => any::<String>().prop_map(CompactString::from),
    ]
}

/// Ids from a small pool, so that targets often name a state and ids repeat.
fn arb_id() -> impl Strategy<Value = CompactString> {
    prop_oneof![
        4 => prop::sample::select(&["a", "b", "c", "d", "p", "h"][..]).prop_map(CompactString::from),
        1 => arb_str(),
    ]
}

/// An attribute pair: a value or an expression.
fn arb_pair() -> impl Strategy<Value = ValueOrExpr> {
    prop_oneof![
        3 => arb_str().prop_map(ValueOrExpr::Value),
        1 => arb_str().prop_map(ValueOrExpr::Expr),
    ]
}

fn arb_action() -> impl Strategy<Value = Action> {
    let leaf = prop_oneof![
        arb_str().prop_map(|event| ActionKind::Raise { event }),
        (
            arb_pair(),
            option::of(arb_pair()),
            option::of(arb_pair()),
            option::of(arb_pair()),
            option::of(arb_pair())
        )
            .prop_map(|(event, target, send_type, id, delay)| ActionKind::Send {
                message: SendMessage::Event {
                    event,
                    namelist: Vec::new(),
                    params: Vec::new(),
                },
                target,
                send_type,
                id,
                delay
            }),
        (arb_str(), arb_str()).prop_map(|(location, expr)| ActionKind::Assign {
            location,
            value: scxml::Content::Expr(expr),
        }),
        (option::of(arb_str()), option::of(arb_str()))
            .prop_map(|(label, expr)| ActionKind::Log { label, expr }),
        arb_pair().prop_map(|sendid| ActionKind::Cancel { sendid }),
        arb_str().prop_map(|content| ActionKind::Script { content }),
        (
            arb_str(),
            prop::collection::vec((arb_str(), arb_str()), 0..3)
        )
            .prop_map(|(name, params)| ActionKind::Custom { name, params }),
    ]
    .prop_map(|kind| Action { kind });
    leaf.prop_recursive(3, 16, 4, |inner| {
        prop_oneof![
            (
                arb_str(),
                prop::collection::vec(inner.clone(), 0..4),
                prop::collection::vec(
                    (arb_str(), prop::collection::vec(inner.clone(), 0..2))
                        .prop_map(|(cond, actions)| ElseIf { cond, actions }),
                    0..3,
                ),
                option::of(prop::collection::vec(inner.clone(), 0..2)),
            )
                .prop_map(|(cond, actions, else_ifs, else_actions)| Action {
                    kind: ActionKind::If {
                        cond,
                        actions,
                        else_ifs,
                        else_actions,
                    },
                }),
            (
                arb_str(),
                arb_str(),
                option::of(arb_str()),
                prop::collection::vec(inner, 0..3),
            )
                .prop_map(|(array, item, index, actions)| Action {
                    kind: ActionKind::Foreach {
                        array,
                        item,
                        index,
                        actions,
                    },
                }),
        ]
    })
}

fn arb_transition() -> impl Strategy<Value = Transition> {
    (
        option::of(arb_str()),
        option::of(arb_str()),
        prop::collection::vec(arb_id(), 0..3),
        prop_oneof![
            Just(TransitionType::External),
            Just(TransitionType::Internal)
        ],
        prop::collection::vec(arb_action(), 0..3),
        option::of(arb_str()),
        option::of(any::<u32>()),
    )
        .prop_map(
            |(event, guard, targets, transition_type, actions, delay, quorum)| Transition {
                event,
                guard,
                targets,
                transition_type,
                actions,
                delay,
                quorum,
                extensions: Vec::new(),
                children_before: 0,
            },
        )
}

fn arb_kind() -> impl Strategy<Value = StateKind> {
    prop_oneof![
        Just(StateKind::Atomic),
        Just(StateKind::Compound),
        Just(StateKind::Parallel),
        Just(StateKind::Final),
        Just(StateKind::History(HistoryKind::Shallow)),
        Just(StateKind::History(HistoryKind::Deep)),
    ]
}

/// A state of any kind with any children: the kind and the children need
/// not agree.
fn arb_state() -> impl Strategy<Value = State> {
    let parts = || {
        (
            arb_id(),
            arb_kind(),
            prop::collection::vec(arb_transition(), 0..3),
            prop::collection::vec(arb_action(), 0..2),
            prop::collection::vec(arb_action(), 0..2),
            option::of(arb_id()),
        )
    };
    let leaf = parts().prop_map(
        |(id, kind, transitions, on_entry, on_exit, initial)| State {
            id,
            kind,
            transitions,
            on_entry,
            on_exit,
            children: Vec::new(),
            initial: initial.into_iter().collect(),
            initial_actions: Vec::new(),
            invokes: Vec::new(),
            datamodel: Default::default(),
            donedata: Default::default(),
            extensions: Vec::new(),
        },
    );
    leaf.prop_recursive(3, 24, 4, move |inner| {
        (parts(), prop::collection::vec(inner, 0..4)).prop_map(
            |((id, kind, transitions, on_entry, on_exit, initial), children)| State {
                id,
                kind,
                transitions,
                on_entry,
                on_exit,
                children,
                initial: initial.into_iter().collect(),
                initial_actions: Vec::new(),
                invokes: Vec::new(),
                datamodel: Default::default(),
                donedata: Default::default(),
                extensions: Vec::new(),
            },
        )
    })
}

fn arb_any_chart() -> impl Strategy<Value = Statechart> {
    (
        option::of(arb_str()),
        arb_id(),
        prop::collection::vec(arb_state(), 0..4),
        prop::collection::vec(
            (
                arb_id(),
                option::of(prop_oneof![
                    arb_str().prop_map(DataValue::Expr),
                    arb_str().prop_map(DataValue::Src),
                    arb_str().prop_map(DataValue::Content),
                ]),
            )
                .prop_map(|(id, value)| DataItem { id, value }),
            0..3,
        ),
        prop_oneof![Just(Binding::Early), Just(Binding::Late)],
        prop_oneof![Just(CompactString::from("1.0")), arb_str()],
        prop_oneof![3 => Just(CompactString::from(NS)), 1 => arb_str()],
    )
        .prop_map(
            |(name, initial, states, items, binding, version, xmlns)| Statechart {
                name,
                initial: vec![initial],
                states,
                datamodel: DataModel { items },
                binding,
                version,
                xmlns,
                script: None,
                datamodel_language: None,
                extensions: Vec::new(),
            },
        )
}

/// One edit of a chart. An edit of a state keeps its id, so `diff` pairs the
/// state with the one it was and compares their fields.
#[derive(Debug, Clone)]
struct Edit {
    at: Index,
    what: u8,
    text: CompactString,
    kind: StateKind,
    row: Transition,
    action: Action,
}

fn arb_edit() -> impl Strategy<Value = Edit> {
    (
        any::<Index>(),
        0u8..15,
        arb_str(),
        arb_kind(),
        arb_transition(),
        arb_action(),
    )
        .prop_map(|(at, what, text, kind, row, action)| Edit {
            at,
            what,
            text,
            kind,
            row,
            action,
        })
}

/// The `n`th state of `states` in document order.
fn nth_state_mut<'a>(states: &'a mut [State], n: &mut usize) -> Option<&'a mut State> {
    for state in states {
        if *n == 0 {
            return Some(state);
        }
        *n -= 1;
        if let Some(found) = nth_state_mut(&mut state.children, n) {
            return Some(found);
        }
    }
    None
}

/// `chart` with `edits` applied.
fn edited(chart: &Statechart, edits: &[Edit]) -> Statechart {
    let mut b = chart.clone();
    for e in edits {
        match e.what {
            10 => b.initial = vec![e.text.clone()],
            11 => {
                b.binding = match b.binding {
                    Binding::Early => Binding::Late,
                    Binding::Late => Binding::Early,
                }
            }
            12 => b.datamodel.items.push(DataItem {
                id: e.text.clone(),
                value: None,
            }),
            13 => b.datamodel.items.reverse(),
            14 => b.states.reverse(),
            _ => {
                let count = b.iter_all_states().count();
                if count == 0 {
                    continue;
                }
                let mut n = e.at.index(count);
                let Some(s) = nth_state_mut(&mut b.states, &mut n) else {
                    continue;
                };
                match e.what {
                    0 => s.kind = e.kind,
                    1 => s.transitions.push(e.row.clone()),
                    2 => {
                        s.transitions.pop();
                    }
                    3 => {
                        if let Some(t) = s.transitions.first_mut() {
                            t.event = Some(e.text.clone());
                        }
                    }
                    4 => s.children.reverse(),
                    5 => s.on_entry.push(e.action.clone()),
                    6 => s.initial = vec![e.text.clone()],
                    7 => s.transitions.reverse(),
                    8 => s.on_exit.push(e.action.clone()),
                    _ => {
                        s.children.pop();
                    }
                }
            }
        }
    }
    b
}

/// Two charts drawn apart, or a chart and an edited copy of it.
fn arb_chart_pair() -> impl Strategy<Value = (Statechart, Statechart)> {
    prop_oneof![
        (arb_any_chart(), arb_any_chart()),
        (arb_any_chart(), prop::collection::vec(arb_edit(), 1..6)).prop_map(|(a, edits)| {
            let b = edited(&a, &edits);
            (a, b)
        }),
    ]
}

// ── Properties ────────────────────────────────────────────────────────────────

proptest! {
    #![proptest_config(config())]

    #[test]
    fn parsers_return_on_arbitrary_text(text in arb_text()) {
        let input = text.clone();
        returns_on("parsers_return_on_arbitrary_text", &input, move || parse_everything(&text));
    }

    #[test]
    fn walkers_return_on_arbitrary_charts((a, b) in arb_chart_pair()) {
        let input = format!("{}\n-- second chart --\n{}", chart_input(&a), chart_input(&b));
        returns_on("walkers_return_on_arbitrary_charts", &input, move || {
            walk(&a);
            walk_pair(&a, &b);
        });
    }

    #[test]
    fn ir_readers_return_on_arbitrary_text(text in arb_ir_text()) {
        let input = text.clone();
        returns_on("ir_readers_return_on_arbitrary_text", &input, move || {
            if let Ok(ir) = ResolvedChart::from_json(&text) {
                run_engines(&ir);
            }
            if let Ok(ir) = ResolvedChart::from_json_unchecked(&text) {
                run_engines(&ir);
            }
        });
    }

    #[test]
    fn the_duration_parser_returns_on_arbitrary_text(text in arb_duration_text()) {
        let input = text.clone();
        returns_on("the_duration_parser_returns_on_arbitrary_text", &input, move || {
            let (iso, css) = (IsoDuration::parse(&text), IsoDuration::parse_css_time(&text));
            assert!(iso.is_err() || css.is_err(), "both forms read {text:?}");
            let Ok(duration) = iso.or(css) else {
                return;
            };
            // The rustdoc of Display: parse of the canonical text returns
            // the value itself.
            let written = duration.to_string();
            assert_eq!(
                IsoDuration::parse(&written),
                Ok(duration),
                "{text:?} parsed, and its canonical text {written} parses otherwise"
            );
            let _ = duration.fixed();
        });
    }
}

#[cfg(feature = "rkyv")]
proptest! {
    #![proptest_config(config())]

    #[test]
    fn archive_reader_returns_on_damaged_archives(
        chart in arb_any_chart(),
        flips in prop::collection::vec((any::<Index>(), any::<u8>()), 0..8),
        cut in any::<Index>(),
    ) {
        let input = format!("{}\nflips {flips:?}\ncut {cut:?}", chart_input(&chart));
        returns_on("archive_reader_returns_on_damaged_archives", &input, move || {
            use rkyv::util::AlignedVec;
            let Ok(bytes) =
                rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(&chart, AlignedVec::<16>::new())
            else {
                return;
            };
            if bytes.is_empty() {
                return;
            }
            let mut damaged = AlignedVec::<16>::new();
            damaged.extend_from_slice(&bytes);
            for (at, value) in &flips {
                let i = at.index(damaged.len());
                damaged[i] ^= *value;
            }
            read_archive(&damaged);
            let len = cut.index(damaged.len() + 1);
            read_archive(&damaged[..len]);
        });
    }

    #[test]
    fn archive_reader_returns_on_arbitrary_bytes(bytes in prop::collection::vec(any::<u8>(), 0..512)) {
        let input = format!("{bytes:?}");
        returns_on("archive_reader_returns_on_arbitrary_bytes", &input, move || {
            let mut aligned = rkyv::util::AlignedVec::<16>::new();
            aligned.extend_from_slice(&bytes);
            read_archive(&aligned);
        });
    }
}

// ── Named inputs of this release's fixes ──────────────────────────────────────

/// A one-state chart whose state `a` holds `body` and moves to final `b`.
fn in_state(body: &str) -> String {
    format!(
        r#"<scxml xmlns="{NS}" xmlns:gnomes="{EXT_NS}" version="1.0" initial="a">
  <state id="a">{body}<transition event="go" target="b"/></state>
  <final id="b"/>
</scxml>"#
    )
}

fn in_onentry(body: &str) -> String {
    in_state(&format!("<onentry>{body}</onentry>"))
}

/// What the XML readers return for one text: `parse_xml`, `parse_untrusted`
/// with the default limits, and `parse_untrusted` with the depth limit of
/// `Depth::CEILING`.
struct Read {
    trusted: Result<Statechart, ScxmlError>,
    untrusted: Result<Statechart, ScxmlError>,
    deep: Result<Statechart, ScxmlError>,
}

/// Parse `text` with both XML parsers on a small stack.
fn xml_parsers_return(what: &str, text: String) -> Read {
    returns(what, SMALL_STACK, move || {
        let deep = InputLimits::default().with_max_depth(Depth::new(Depth::CEILING).unwrap());
        Read {
            trusted: parse_xml(&text),
            untrusted: parse_untrusted(&text, &InputLimits::default()),
            deep: parse_untrusted(&text, &deep),
        }
    })
}

/// The result is a refusal whose text holds every one of `parts`.
#[track_caller]
fn assert_refused<T: std::fmt::Debug>(result: &Result<T, ScxmlError>, parts: &[&str]) {
    match result {
        Err(e) => {
            let text = e.to_string();
            for part in parts {
                assert!(text.contains(part), "refused without '{part}': {text}");
            }
        }
        Ok(v) => panic!("accepted, expected a refusal naming {parts:?}: {v:?}"),
    }
}

/// The result is a refusal for a state nested deeper than `limit`.
#[track_caller]
fn assert_too_deep<T: std::fmt::Debug>(result: &Result<T, ScxmlError>, limit: usize) {
    assert!(
        matches!(result, Err(ScxmlError::DepthLimitExceeded { limit: l, .. }) if *l == limit),
        "expected a refusal for nesting past {limit}: {result:?}"
    );
}

/// An error text shown whole: at most 300 characters and no control
/// character of the input.
#[track_caller]
fn assert_bounded(text: &str) {
    assert!(!text.contains('\u{1b}'), "{text}");
    assert!(!text.contains('\u{7}'), "{text}");
    assert!(
        text.chars().count() < 300,
        "{} characters",
        text.chars().count()
    );
}

#[test]
fn nested_states_on_a_small_stack_return() {
    // 0.2.3: the parser recursed once per level and the process aborted.
    let open = |n: usize| {
        format!(
            r#"<scxml xmlns="{NS}" initial="a">{}"#,
            r#"<state id="a">"#.repeat(n)
        )
    };
    let closed = |n: usize| {
        format!(
            r#"<scxml xmlns="{NS}" initial="a">{}{}</scxml>"#,
            r#"<state id="a">"#.repeat(n),
            "</state>".repeat(n)
        )
    };
    let deepest = scxml::DEFAULT_MAX_DEPTH;
    // Over the default input limit: the untrusted reader refuses the size.
    for (what, text) in [
        ("100,000 unclosed states", open(100_000)),
        ("100,000 closed states", closed(100_000)),
    ] {
        let read = xml_parsers_return(what, text);
        assert_too_deep(&read.trusted, deepest);
        assert_refused(&read.untrusted, &["input bytes over the limit"]);
        assert_refused(&read.deep, &["input bytes over the limit"]);
    }
    // Inside it: refused for depth, at the limit in force.
    for (what, text) in [
        ("70,000 unclosed states", open(70_000)),
        ("45,000 closed states", closed(45_000)),
    ] {
        let read = xml_parsers_return(what, text);
        assert_too_deep(&read.trusted, deepest);
        assert_too_deep(&read.untrusted, InputLimits::default().max_depth().get());
        assert_too_deep(&read.deep, Depth::CEILING);
    }
}

#[test]
fn deep_chart_built_in_code_returns() {
    // The walkers stop at the depth limit; a chart built in code may be deeper.
    let mut state = State::final_state("leaf");
    for i in (0..1_000).rev() {
        state = State::compound(format!("s{i}"), state.id.clone(), vec![state]);
    }
    let chart = Statechart::new("s0", vec![state]);
    let (valid, resolved) = returns("a chart 1,000 states deep", WALK_STACK, move || {
        walk(&chart);
        (validate(&chart), resolve(&chart))
    });
    assert_too_deep(&valid, scxml::DEFAULT_MAX_DEPTH);
    assert_too_deep(&resolved, scxml::DEFAULT_MAX_DEPTH);
}

/// An id of `len` bytes whose multi-byte characters start at byte `offset`.
fn straddling_id(len: usize, ch: char, offset: usize) -> String {
    let mut id = "a".repeat(offset - 1);
    let width = ch.len_utf8();
    while id.len() + width <= len {
        id.push(ch);
    }
    while id.len() < len {
        id.push('a');
    }
    id
}

/// The positions of an identifier in a document, with the name the
/// untrusted reader gives the position when it refuses it. `@` stands for
/// the identifier.
fn identifier_positions() -> Vec<(&'static str, String)> {
    vec![
        (
            "chart initial",
            format!(r#"<scxml xmlns="{NS}" initial="@"><final id="@"/></scxml>"#),
        ),
        (
            "event name",
            in_state(r#"<transition event="@" target="b"/>"#),
        ),
        ("raise event", in_onentry(r#"<raise event="@"/>"#)),
        (
            "assign location",
            in_onentry(r#"<assign location="@" expr="1"/>"#),
        ),
        ("cancel sendid", in_onentry(r#"<cancel sendid="@"/>"#)),
        (
            "foreach item",
            in_onentry(r#"<foreach array="xs" item="@"/>"#),
        ),
        (
            "foreach index",
            in_onentry(r#"<foreach array="xs" item="i" index="@"/>"#),
        ),
        ("invoke id", in_state(r#"<invoke id="@"/>"#)),
    ]
}

#[test]
fn long_multibyte_ids_return() {
    // 0.2.3: parse_untrusted panicked, byte index 32 is not a char boundary.
    let two_byte = format!("a{}", "\u{e9}".repeat(128));
    assert_eq!(two_byte.len(), 257);
    let mut ids = vec![two_byte];
    for ch in ['\u{e9}', '\u{3042}', '\u{10000}'] {
        for len in [256, 257, 258, 4097] {
            for offset in 30..=34 {
                ids.push(straddling_id(len, ch, offset));
            }
        }
    }
    let positions = identifier_positions();
    for id in ids {
        // An identifier position: the trusted reader keeps the id whole, the
        // untrusted one refuses it by position for its characters, which it
        // tests before the length. A long state id it refuses while it reads,
        // so before the `initial` that names the state.
        for (position, template) in &positions {
            let read = xml_parsers_return(position, template.replace('@', &id));
            assert!(read.trusted.is_ok(), "{position}: {:?}", read.trusted);
            let refused = match *position {
                "chart initial" if id.len() > 256 => "state id",
                position => position,
            };
            assert_refused(&read.untrusted, &[refused, "holds the character"]);
            assert_refused(&read.deep, &[refused, "holds the character"]);
        }
        let read = xml_parsers_return(
            "a long multi-byte id",
            format!(r#"<scxml xmlns="{NS}" initial="{id}"><final id="{id}"/></scxml>"#),
        );
        let chart = read.trusted.expect("parse_xml reads the long id");
        assert_eq!(chart.initial, [id.as_str()], "the id is read whole");

        // A free-form value: accepted up to 4,096 bytes, refused past them.
        let read = xml_parsers_return(
            "a long multi-byte value",
            in_onentry(&format!(r#"<log expr="{id}"/>"#)),
        );
        if id.len() <= 4096 {
            assert!(
                read.untrusted.is_ok(),
                "{} bytes: {:?}",
                id.len(),
                read.untrusted
            );
        } else {
            assert_refused(&read.untrusted, &["log expr", "is longer than 4096 bytes"]);
        }

        let json =
            format!(r#"{{"initial": ["{id}"], "states": [{{"id": "{id}", "kind": "final"}}]}}"#);
        let refused = returns("a long multi-byte id in JSON", WALK_STACK, move || {
            parse_everything(&json);
            parse_json_untrusted(&json, &InputLimits::default())
        });
        assert_refused(&refused, &["chart initial", "holds the character"]);
        let chart = Statechart::new(id.as_str(), vec![State::final_state(id.as_str())]);
        returns("a long multi-byte id in a chart", WALK_STACK, move || {
            walk(&chart)
        });
    }
}

#[test]
fn custom_action_name_of_86_three_byte_characters_returns() {
    // 0.2.3: parse_untrusted panicked on the start form; parse_xml dropped
    // the empty form, so it passed parse_untrusted.
    let name = "\u{3042}".repeat(86);
    assert_eq!(name.len(), 258);
    for form in [format!("<{name}></{name}>"), format!("<{name}/>")] {
        let read = xml_parsers_return("a custom action name of 258 bytes", in_onentry(&form));
        let chart = read.trusted.expect("parse_xml reads the custom action");
        assert!(
            matches!(
                &chart.states[0].on_entry[..],
                [a] if matches!(&a.kind, ActionKind::Custom { name: n, .. } if *n == name)
            ),
            "{form}: {:?}",
            chart.states[0].on_entry
        );
        assert_refused(
            &read.untrusted,
            &["name bytes over the limit: 258 (limit: 256)"],
        );
        assert_refused(&read.deep, &["name bytes over the limit: 258 (limit: 256)"]);
    }
}

fn atomic(id: &str, transitions: Vec<Transition>) -> State {
    let mut s = State::atomic(id);
    s.transitions = transitions;
    s
}

fn compound(id: &str, children: Vec<State>, transitions: Vec<Transition>) -> State {
    let initial = children.first().map(|c| c.id.clone()).unwrap_or_default();
    let mut s = State::compound(id, initial, children);
    s.transitions = transitions;
    s
}
/// Charts that repeat a state id: a state with its ancestor's id, a cycle of
/// two ids, and two siblings with one id.
fn repeated_id_charts() -> Vec<(&'static str, Statechart)> {
    vec![
        (
            "a > a",
            Statechart::new(
                "a",
                vec![compound(
                    "a",
                    vec![atomic("a", vec![Transition::new("in", "a")])],
                    vec![Transition::new("up", "a")],
                )],
            ),
        ),
        (
            "a > b > a",
            Statechart::new(
                "a",
                vec![compound(
                    "a",
                    vec![compound(
                        "b",
                        vec![atomic("a", vec![Transition::new("in", "a")])],
                        vec![],
                    )],
                    vec![Transition::new("up", "b")],
                )],
            ),
        ),
        (
            "x > a beside a > x",
            Statechart::new(
                "a",
                vec![
                    compound(
                        "x",
                        vec![atomic("a", vec![Transition::new("in", "x")])],
                        vec![Transition::new("up", "a")],
                    ),
                    compound(
                        "a",
                        vec![atomic("x", vec![Transition::new("in", "a")])],
                        vec![Transition::new("up", "x")],
                    ),
                ],
            ),
        ),
        (
            "two siblings with one id",
            Statechart::new(
                "s",
                vec![
                    atomic("s", vec![Transition::new("go", "s")]),
                    atomic("s", vec![Transition::new("go", "s")]),
                ],
            ),
        ),
    ]
}

#[test]
fn repeated_ids_return_within_the_time_limit() {
    // 0.2.3: resolve and the simulator never returned while memory grew.
    for (name, chart) in repeated_id_charts() {
        let valid = returns(name, WALK_STACK, move || {
            walk(&chart);
            validate(&chart)
        });
        assert!(
            matches!(valid, Err(ScxmlError::DuplicateStateId { .. })),
            "{name}: {valid:?}"
        );
    }
}

/// A document whose transition hides behind a quotation mark in an element
/// name, as in a comment.
fn hidden_transition(quote: char, ext_ns: &str, quorum: &str) -> String {
    format!(
        r#"<scxml xmlns="{NS}" xmlns:gnomes="{ext_ns}" version="1.0" initial="draft">
  <state id="draft">
    <x{quote}><!-- {quote} />
    <transition event="approve" target="approved" gnomes:quorum="{quorum}"/>
    -->
  </state>
  <final id="approved"/>
</scxml>"#
    )
}

#[test]
fn quotation_mark_in_an_element_name_returns() {
    // 0.2.3: the reader ended the tag elsewhere than a reader of the text,
    // and the hidden markup could nest 70,000 states and overflow the stack.
    for quote in ['"', '\''] {
        let read = xml_parsers_return(
            "a quotation mark in a name",
            hidden_transition(quote, EXT_NS, "3"),
        );
        let shown: String = format!("x{quote}><!--")
            .chars()
            .flat_map(char::escape_debug)
            .collect();
        for result in [&read.trusted, &read.untrusted, &read.deep] {
            assert_refused(result, &["is not an XML name", &shown]);
        }
        let read = xml_parsers_return(
            "a quotation mark in a name with other faults",
            hidden_transition(quote, "urn:gnomes", "3 "),
        );
        for result in [&read.trusted, &read.untrusted, &read.deep] {
            assert!(result.is_err(), "{result:?}");
        }
    }
    let deep = format!(
        r#"<scxml xmlns="{NS}" initial="draft"><state id="draft"><x'><!-- ' />{}--></state></scxml>"#,
        r#"<state id="a">"#.repeat(70_000)
    );
    let read = xml_parsers_return("a quotation mark hiding 70,000 states", deep);
    let shown: String = "x'><!--".chars().flat_map(char::escape_debug).collect();
    for result in [&read.trusted, &read.untrusted, &read.deep] {
        assert_refused(result, &["is not an XML name", &shown]);
    }
}

#[test]
fn reader_limits_return() {
    let declarations: String = (1..=129)
        .map(|i| format!(r#" xmlns:p{i}="urn:p{i}""#))
        .collect();
    let many = in_state("").replace(
        r#"<state id="a">"#,
        &format!(r#"<state id="a"{declarations}>"#),
    );
    let read = xml_parsers_return("129 namespace declarations", many);
    for result in [&read.trusted, &read.untrusted, &read.deep] {
        assert_refused(
            result,
            &["namespace declarations in scope over the limit: 129 (limit: 128)"],
        );
    }
    let unknown = in_state(&format!(
        "{}{}",
        "<x>".repeat(70_000),
        "</x>".repeat(70_000)
    ));
    let read = xml_parsers_return("70,000 nested unknown elements", unknown);
    for result in [&read.trusted, &read.untrusted, &read.deep] {
        assert_refused(result, &["element nesting over the limit"]);
    }
    for ifs in [32, 33, 1_000] {
        let raise = in_onentry(&format!(
            r#"{}<raise event="x"/>{}"#,
            r#"<if cond="c">"#.repeat(ifs),
            "</if>".repeat(ifs)
        ));
        let read = xml_parsers_return("a raise inside nested <if>", raise);
        for result in [&read.trusted, &read.untrusted, &read.deep] {
            if ifs <= 32 {
                assert!(result.is_ok(), "{ifs} levels: {result:?}");
            } else {
                assert_refused(result, &["action nesting over the limit: 33 (limit: 32)"]);
            }
        }
    }
}

#[test]
fn documents_that_resolve_would_blow_up_are_refused_by_the_untrusted_parser() {
    // 0.2.3 accepted them, after which resolve built about 2e8 rows; only the
    // untrusted parser is called, since resolve on them is unbounded by design.
    // Each is refused by the limit its fix added, inside the time limit.
    let mut rows = format!(r#"<scxml xmlns="{NS}" initial="p"><parallel id="p">"#);
    for i in 0..20_000 {
        rows.push_str(&format!(r#"<transition event="e{i}"/>"#));
    }
    for i in 0..9_999 {
        rows.push_str(&format!(r#"<state id="c{i}"/>"#));
    }
    rows.push_str("</parallel></scxml>");

    let mut actions =
        format!(r#"<scxml xmlns="{NS}" initial="p"><state id="p"><transition event="tick">"#);
    actions.push_str(&"<log/>".repeat(90_000));
    actions.push_str("</transition>");
    for i in 0..5_000 {
        let next = (i + 1) % 5_000;
        actions.push_str(&format!(
            r#"<state id="c{i}"><transition event="next" target="c{next}"/></state>"#
        ));
    }
    actions.push_str("</state></scxml>");

    let names: Vec<String> = (0..9_999).map(|i| format!("c{i}")).collect();
    let mut targets = format!(
        r#"<scxml xmlns="{NS}" initial="p"><parallel id="p"><transition event="reset" target="{}"/>"#,
        names.join(" ")
    );
    for name in &names {
        targets.push_str(&format!(r#"<state id="{name}"/>"#));
    }
    targets.push_str("</parallel></scxml>");

    for (what, text, refusal) in [
        (
            "inherited rows",
            rows,
            "effective transitions over the limit",
        ),
        (
            "inherited actions",
            actions,
            "inherited actions over the limit",
        ),
        (
            "inherited targets",
            targets,
            "inherited transition targets over the limit",
        ),
    ] {
        assert!(
            text.len() < InputLimits::default().max_input_bytes(),
            "{what}"
        );
        let read = returns(what, WALK_STACK, move || {
            parse_untrusted(&text, &InputLimits::default())
        });
        assert_refused(&read, &[refusal]);
    }
}

/// One document with every attribute slot filled, `value` in slot `slot`.
const PIECES: &[&str] = &[
    r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version=""#,
    r#"" initial=""#,
    r#"" name=""#,
    r#"" binding=""#,
    r#""><datamodel><data id=""#,
    r#"" expr=""#,
    r#""/></datamodel><state id=""#,
    r#"" initial=""#,
    r#""><onentry><log label=""#,
    r#"" expr=""#,
    r#""/><send event=""#,
    r#"" target=""#,
    r#"" delay=""#,
    r#""/><gnomes:action name=""#,
    r#""><gnomes:param name=""#,
    r#"" value=""#,
    r#""/></gnomes:action></onentry><history id="h" type=""#,
    r#""/><state id="b"><transition event=""#,
    r#"" cond=""#,
    r#"" target=""#,
    r#"" type=""#,
    r#"" gnomes:quorum=""#,
    r#"" delay=""#,
    r#""/></state></state></scxml>"#,
];
const DEFAULTS: &[&str] = &[
    "1.0", "s", "chart", "early", "d", "1", "s", "b", "label", "x", "e", "t", "PT1S", "notify",
    "to", "ops", "shallow", "go", "ok", "b", "external", "2", "PT1M",
];

fn slotted(slot: usize, value: &str) -> String {
    let mut xml = String::new();
    for (i, piece) in PIECES.iter().enumerate() {
        xml.push_str(piece);
        if let Some(default) = DEFAULTS.get(i) {
            xml.push_str(if i == slot { value } else { default });
        }
    }
    xml
}

#[test]
fn every_attribute_slot_returns() {
    let long = straddling_id(4097, '\u{3042}', 32);
    let values = [
        "",
        " ",
        "a b",
        "&#7;",
        "&#x1b;",
        "&lt;&amp;&quot;",
        "\u{e9}\u{3042}",
        "4294967296",
        "-1",
        long.as_str(),
    ];
    for slot in 0..DEFAULTS.len() {
        for value in values {
            xml_parsers_return("one attribute slot", slotted(slot, value));
        }
    }
}

/// `on_entry` of state `a` nests `if` inside `if` `depth` deep, in JSON.
fn nested_ifs(depth: usize) -> String {
    let mut action = String::from(r#"{"kind": {"type": "raise", "event": "deep"}}"#);
    for _ in 0..depth {
        action = format!(r#"{{"kind": {{"type": "if", "cond": "c", "actions": [{action}]}}}}"#);
    }
    format!(
        r#"{{"initial": ["a"], "states": [
  {{"id": "a", "kind": "atomic", "on_entry": [{action}],
    "transitions": [{{"event": "go", "targets": ["b"]}}]}},
  {{"id": "b", "kind": "final"}}
]}}"#
    )
}

#[test]
fn hostile_json_returns() {
    for depth in [32, 33, 40, 1_000] {
        let json = nested_ifs(depth);
        let read = returns("nested <if> in JSON", WALK_STACK, move || {
            parse_everything(&json);
            parse_json_untrusted(&json, &InputLimits::default())
        });
        match depth {
            32 => assert!(read.is_ok(), "{depth} levels: {read:?}"),
            33 => assert_refused(&read, &["action nesting over the limit: 33 (limit: 32)"]),
            // Deeper, serde's own recursion limit may refuse the text first.
            _ => assert!(read.is_err(), "{depth} levels: {read:?}"),
        }
    }
    // 0.2.3: serde's message quoted the input raw and whole.
    let long = format!("\\u001b\\u0007{}", "k".repeat(10_000));
    let kind = format!(r#"{{"initial": ["a"], "states": [{{"id": "a", "kind": "{long}"}}]}}"#);
    let (lenient, strict) = returns("a long unknown kind", WALK_STACK, move || {
        parse_everything(&kind);
        (
            parse_json(&kind),
            parse_json_untrusted(&kind, &InputLimits::default()),
        )
    });
    for result in [lenient, strict] {
        assert_refused(&result, &["unknown variant"]);
        assert_bounded(&result.unwrap_err().to_string());
    }
    let unknown_type =
        format!(r#"{{"id": "m", "initial": "a", "states": {{"a": {{"type": "{long}"}}}}}}"#);
    let not_a_node = format!(r#"{{"id": "m", "initial": "a", "states": {{"a": "{long}"}}}}"#);
    for (what, text, named) in [
        (
            "a long XState type",
            unknown_type,
            Some("at '/states/a/type'"),
        ),
        ("an XState node that is a string", not_a_node, None),
    ] {
        let read = returns(what, WALK_STACK, move || {
            parse_everything(&text);
            #[cfg(feature = "xstate")]
            let read = Some(scxml::parse_xstate(&text));
            #[cfg(not(feature = "xstate"))]
            let read: Option<Result<Statechart, ScxmlError>> = None;
            read
        });
        if let Some(read) = read {
            if let Some(named) = named {
                assert_refused(&read, &[named]);
            }
            assert_bounded(&read.unwrap_err().to_string());
        }
    }
}

#[test]
fn many_rows_return() {
    // 0.2.3: validate_all listed one error per pair of conflicting rows.
    let unknown: Vec<Transition> = (0..1500)
        .map(|i| Transition::new(format!("e{i}"), format!("missing{i}")))
        .collect();
    let unknown = Statechart::new("s", vec![atomic("s", unknown)]);
    let errors = returns("1,500 unknown targets", WALK_STACK, move || {
        walk(&unknown);
        validate_all(&unknown)
    });
    assert_eq!(errors.len(), 1001, "1,000 errors and the count of the rest");
    assert_refused::<()>(
        &Err(errors[1000].clone()),
        &["500 further errors were omitted"],
    );

    let conflicting: Vec<Transition> = (0..1500).map(|_| Transition::new("go", "b")).collect();
    let conflicting = Statechart::new("a", vec![atomic("a", conflicting), State::final_state("b")]);
    let errors = returns("1,500 conflicting rows", WALK_STACK, move || {
        walk(&conflicting);
        validate_all(&conflicting)
    });
    assert_eq!(
        errors.len(),
        1,
        "one conflict per state and event: {errors:?}"
    );
    assert_refused::<()>(
        &Err(errors[0].clone()),
        &["conflicting guardless transitions on event 'go'"],
    );
}

#[test]
fn repeated_ids_in_untrusted_text_return() {
    for text in [
        format!(r#"<scxml xmlns="{NS}" initial="a"><state id="a"><state id="a"><transition event="in" target="a"/></state></state></scxml>"#),
        r#"{"initial": ["a"], "states": [{"id": "a", "kind": "compound", "initial": ["a"], "children": [{"id": "a", "kind": "atomic"}]}]}"#.to_string(),
    ] {
        let (xml, json) = returns("repeated ids in a document", WALK_STACK, move || {
            parse_everything(&text);
            (
                parse_untrusted(&text, &InputLimits::default()),
                parse_json_untrusted(&text, &InputLimits::default()),
            )
        });
        let refused = if xml.is_err() && json.is_err() {
            // One of the two is the document's own format.
            [xml, json]
                .into_iter()
                .find(|r| matches!(r, Err(ScxmlError::DuplicateStateId { .. })))
        } else {
            None
        };
        assert!(
            matches!(refused, Some(Err(ScxmlError::DuplicateStateId { ref id, .. })) if id == "a"),
            "{refused:?}"
        );
    }
}

#[test]
fn hostile_ir_documents_are_refused_by_name() {
    // Each hostile resolved chart, written as JSON, is refused by the checked
    // reader with its row's refusal; the unchecked reader's chart goes
    // through every engine, which must return.
    let rows = hostile_ir::hostile();
    assert!(rows.len() >= 20, "population: {} rows", rows.len());
    for row in rows {
        let what = row.what;
        let refusal = row.refusal.clone();
        let read = returns(what, WALK_STACK, move || {
            let text = row
                .chart
                .to_json_string()
                .unwrap_or_else(|e| panic!("{what}: the hostile chart is not written: {e}"));
            if let Ok(ir) = ResolvedChart::from_json_unchecked(&text) {
                run_engines(&ir);
            }
            ResolvedChart::from_json(&text)
        });
        let expected = if what == hostile_ir::NESTED_PAST_THE_BOUND {
            // The reader refuses the document's action nesting before the
            // check.
            ScxmlError::LimitExceeded {
                what: scxml::Limit::ActionNesting,
                limit: scxml::MAX_ACTION_DEPTH,
                actual: scxml::MAX_ACTION_DEPTH + 1,
            }
        } else {
            ScxmlError::Ir(refusal)
        };
        assert_eq!(read, Err(expected), "{what}: from_json");
    }
}

// ── The kept seeds are read ───────────────────────────────────────────────────

/// The seed tests/never_panic.proptest-regressions keeps for the test below.
/// Every property of this file replays it too, as one more case of its own.
const KEPT_SEED: [u8; 32] = [0x2a; 32];

/// proptest reads the kept seeds of a test file from the file of the same
/// name with the extension `proptest-regressions` beside it, and replays
/// them before it draws a case. It finds that file from `file!()`: by
/// default it looks for a `lib.rs` or `main.rs` above the test file, finds
/// none under tests/, says so on standard error ("failed to find lib.rs or
/// main.rs"), and falls back to the file beside the source. A run that
/// lost the kept seeds would pass every property it can no longer fail, so
/// this test fails unless a run replays the value the kept seed draws. A
/// property that fails in the same run may add its seed before this one.
#[test]
fn the_kept_seed_of_this_file_is_replayed() {
    use proptest::strategy::ValueTree;
    use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
    use std::sync::Mutex;

    let kept = {
        let mut runner = TestRunner::new_with_rng(
            Config::default(),
            TestRng::from_seed(RngAlgorithm::ChaCha, &KEPT_SEED),
        );
        any::<u64>()
            .new_tree(&mut runner)
            .unwrap_or_else(|e| panic!("the kept seed draws no value: {e}"))
            .current()
    };
    let seen: Mutex<Vec<u64>> = Mutex::new(Vec::new());
    let mut runner = TestRunner::new(Config {
        cases: 1,
        source_file: Some(file!()),
        ..Config::default()
    });
    let result = runner.run(&any::<u64>(), |value| {
        if let Ok(mut seen) = seen.lock() {
            seen.push(value);
        }
        Ok(())
    });
    assert!(result.is_ok(), "the run failed: {result:?}");
    let seen = seen.into_inner().unwrap_or_else(|e| e.into_inner());
    assert!(
        seen.contains(&kept),
        "no case is the kept seed's value {kept}: the kept seeds of {} were not read (cases: {seen:?})",
        file!()
    );
}
