//! The W3C SCXML conformance documents of the supported subset, run through the
//! interpreter and through the generated code.
//!
//! `tests/w3c/` holds the manifest of the W3C SCXML 1.0 Implementation Report
//! test suite, the documents it names that are not judged by hand, the suite's
//! licence, and `conformance.tsv`, the table of verdicts: one row for each
//! document the manifest names, with its id, its verdict, the reason, and the
//! text of the assertion it tests.
//!
//! A document is run when the test-side data model of `tests/w3c/model.rs` can
//! stand for the data model it needs: integer and string variables, `+`,
//! comparison and `In()`, assigned by `<assign>` and read by conditions. The
//! document is rewritten as the suite's conformance stylesheet for ECMAScript
//! rewrites it, `conf:targetpass` to a target `pass`, `conf:idVal="1=2"` to
//! the condition `Var1 == 2`, `conf:nonBoolean` to the condition `return`,
//! which the model cannot evaluate, and so on, read with `parse_xml` and
//! resolved, and then run twice to its final state, a condition the model
//! cannot evaluate taken as false with `error.execution` queued, as the
//! standard requires (`Limits::with_guard_errors_as_false` in both engines):
//!
//! - through `Machine::begin_initial`, `begin` and `resume` of the
//!   interpreter, the host answering guards from the model and running each
//!   microstep's actions on it before the next is selected, an event sent with
//!   no target joining an external queue that is read when a macrostep ends;
//! - through the module `codegen::generate` writes, every module of the table
//!   compiled with one driver in one `rustc` run, which runs the same host.
//!
//! A run that reaches the final state `pass` in both gives the verdict pass;
//! any other answer gives fail, with both answers as the reason. A document
//! that needs what this host does not stand for is not applicable, with the
//! first reason in this order: it is judged by hand; it invokes; it sends with
//! a delay or cancels; it reads system variables or event fields; it carries
//! event data or content; it sends to another target or I/O processor; it
//! needs ECMAScript or XPath data; it binds its data late, which the test-side
//! model, binding every item when the document starts, does not.
//!
//! The crate has no data model and runs no executable content: the caller
//! does both. A document whose assertion is from a section of the
//! recommendation on the data model (5.3 data, 5.4 assign, B.2 the ECMAScript
//! data model) or on executable content the caller runs (4.3 if, 4.6 foreach,
//! 5.8 script) is run like any other, but when both runners reach `pass` the
//! test-side model has met the assertion, not the crate: the row is not
//! applicable, with the part the caller decides as the reason. Any other
//! answer still gives fail.
//!
//! The table is regenerated and compared with the file by the rule of
//! every golden file (`tests/common/golden.rs`). It is frozen: a bless
//! (`SCXML_BLESS=1`) refuses to change it. A verdict that moves on purpose
//! puts the marker line back first, in a commit of its own, and the marker
//! is removed again before a release.
#![cfg(all(feature = "codegen", feature = "interpret", feature = "xml"))]

// Public, so that the items a test here does not use are not dead code.
#[path = "common/examples.rs"]
pub mod examples;
#[path = "common/golden.rs"]
pub mod golden;
#[path = "common/codegen_harness.rs"]
pub mod harness;
#[path = "w3c/model.rs"]
pub mod model;

use std::collections::{BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};

use golden::{MARKER, Marker};
use harness::{COMPILE_DEADLINE, output_within, output_within_for, rustc, work_dir, write_into};
use model::{Act, Effects, Model};
use scxml::codegen::{CodegenOptions, generate};
use scxml::interpret::{Env, Event, GuardError, Limits, Machine, Raised, guard_fn};
use scxml::{
    Action, ActionKind, Content, ResolvedChart, SendMessage, State, Statechart, ValueOrExpr,
};

/// The most external events one run takes before its answer says it ran on.
const MAX_EVENTS: usize = 100;

/// The work directory's name, for every test here.
const WORK: &str = "w3c_conformance";

fn folder() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("w3c")
}

// ── The manifest ─────────────────────────────────────────────────────────────

/// One document the manifest names.
#[derive(Debug, Clone)]
struct Doc {
    /// The test's id, with the letter of its document when the test has
    /// several: `403a`.
    id: String,
    /// The document's path under `tests/w3c/`.
    uri: String,
    /// Whether a person judges the test.
    manual: bool,
    /// The section of the recommendation the assertion is from, its
    /// fragment id without the `#`: `if`, `data`, `SelectingTransitions`.
    section: String,
    /// The assertion's text, its white space collapsed.
    assertion: String,
}

/// `text` without its comments, its CDATA sections kept as they are.
fn without_comments(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    loop {
        let comment = rest.find("<!--");
        let cdata = rest.find("<![CDATA[");
        match (comment, cdata) {
            (Some(c), d) if d.is_none_or(|d| c < d) => {
                out.push_str(&rest[..c]);
                let end = rest[c..].find("-->").expect("a comment ends");
                rest = &rest[c + end + 3..];
            }
            (_, Some(d)) => {
                let end = rest[d..].find("]]>").expect("a CDATA section ends");
                out.push_str(&rest[..d + end + 3]);
                rest = &rest[d + end + 3..];
            }
            _ => {
                out.push_str(rest);
                return out;
            }
        }
    }
}

/// The value of the attribute `name` in the start tag `tag`.
fn attr<'t>(tag: &'t str, name: &str) -> Option<&'t str> {
    let at = tag.find(&format!(" {name}=\""))? + name.len() + 3;
    let end = tag[at..].find('"')?;
    Some(&tag[at..at + end])
}

fn collapsed(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// Every document of the manifest, in its order.
fn manifest() -> Vec<Doc> {
    let text = std::fs::read_to_string(folder().join("manifest.xml")).expect("the manifest");
    let text = without_comments(&text);
    let mut docs = Vec::new();
    for block in text.split("<assert ").skip(1) {
        let block = &block[..block.find("</assert>").expect("an assertion ends")];
        let head = &block[..block.find('>').expect("an assertion's tag ends")];
        let section = attr(&format!(" {head}"), "specid")
            .and_then(|s| s.strip_prefix('#'))
            .expect("an assertion's section")
            .to_string();
        let open = block.find("<![CDATA[").expect("an assertion's text") + 9;
        let close = open + block[open..].find("]]>").expect("its text ends");
        let assertion = collapsed(&block[open..close]);
        for test in block.split("<test ").skip(1) {
            let head = &test[..test.find('>').expect("a test tag ends")];
            let manual = attr(&format!(" {head}"), "manual") == Some("true");
            for start in test.split("<start ").skip(1) {
                let tag = format!(" {start}");
                let uri = attr(&tag, "uri").expect("a start uri");
                let stem = uri
                    .rsplit('/')
                    .next()
                    .and_then(|f| f.split('.').next())
                    .expect("a file name");
                let id = stem.strip_prefix("test").expect("a test file").to_string();
                docs.push(Doc {
                    id,
                    uri: uri.to_string(),
                    manual,
                    section: section.clone(),
                    assertion: assertion.clone(),
                });
            }
        }
    }
    docs
}

// ── The rewrite of a document ────────────────────────────────────────────────

/// Why a document is not applicable, in the order the first one is named.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Why {
    Invoke,
    Delayed,
    SystemVariables,
    EventData,
    SendTarget,
    Ecmascript,
    LateBinding,
    Other,
}

impl Why {
    fn text(self) -> &'static str {
        match self {
            Why::Invoke => "invoke",
            Why::Delayed => "a delayed send or cancel",
            Why::SystemVariables => "system variables or event fields",
            Why::EventData => "event data or content",
            Why::SendTarget => "a send to another target or I/O processor",
            Why::Ecmascript => "ECMAScript or XPath data",
            Why::LateBinding => "late data binding",
            Why::Other => "a construct of the conformance stylesheet this host does not write",
        }
    }

    /// The reason a `conf:` attribute or element of this name is not written.
    fn of_conf(name: &str) -> Why {
        const SYSTEM: &[&str] = &[
            "systemVarExpr",
            "systemVarLocation",
            "systemVarIsBound",
            "idSystemVarVal",
            "eventName",
            "eventType",
            "eventSendid",
            "eventField",
            "eventRaw",
            "eventDataFieldValue",
            "eventDataParamValue",
            "eventDataNamelistValue",
            "scxmlEventIOLocation",
            "eventNameVal",
            "eventvarVal",
            "eventdataVal",
            "eventdataSomeVal",
            "emptyEventData",
            "nameVarVal",
            "eventFieldsAreBound",
            "eventDataHasField",
            "eventFieldHasNoValue",
            "eventLanguageMatchesDatamodel",
            "originTypeEq",
            "invalidSessionID",
            "eventNamedParamHasValue",
            "eventIdParamHasValue",
        ];
        const DATA: &[&str] = &[
            "someInlineVal",
            "contentFoo",
            "illegalContent",
            "namelist",
            "invalidNamelist",
            "messageBodyEquals",
        ];
        const SEND: &[&str] = &[
            "targetVar",
            "targetExpr",
            "typeExpr",
            "eventExpr",
            "sendIDExpr",
            "idlocation",
            "illegalTarget",
            "unreachableTarget",
            "invalidSendType",
            "invalidSendTypeExpr",
            "basicHTTPAccessURITarget",
            "methodIsPost",
            "sendToSender",
            "srcExpr",
        ];
        if SYSTEM.contains(&name) {
            Why::SystemVariables
        } else if DATA.contains(&name) {
            Why::EventData
        } else if SEND.contains(&name) {
            Why::SendTarget
        } else if name == "delay" || name == "delayFromVar" {
            Why::Delayed
        } else if [
            "script",
            "scriptBadSrc",
            "array",
            "array123",
            "arrayVar",
            "arrayTextVar",
            "arrayExpr123",
            "illegalArray",
            "extendArray",
            "item",
            "illegalItem",
            "index",
            "illegalExpr",
            "invalidLocation",
            "unboundVar",
            "varNonexistentStruct",
            "VarEqVarStruct",
            "varPrefix",
            "varChildExpr",
            "noValue",
            "compareIDVal",
            "concatVars",
        ]
        .contains(&name)
        {
            Why::Ecmascript
        } else {
            Why::Other
        }
    }
}

/// A node of a document: a start tag with its attributes, values unescaped,
/// an end tag, or text as written.
#[derive(Debug, Clone)]
enum Node {
    Open {
        name: String,
        attrs: Vec<(String, String)>,
        empty: bool,
    },
    Close(String),
    Text(String),
}

fn unescape(text: &str) -> String {
    text.replace("&lt;", "<")
        .replace("&gt;", ">")
        .replace("&quot;", "\"")
        .replace("&apos;", "'")
        .replace("&amp;", "&")
}

fn escape(text: &str) -> String {
    text.replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('>', "&gt;")
        .replace('"', "&quot;")
}

/// The nodes of `text`, its declaration, processing instructions and
/// comments left out.
fn nodes(text: &str) -> Vec<Node> {
    let mut out = Vec::new();
    let mut rest = text;
    while let Some(lt) = rest.find('<') {
        if lt > 0 {
            out.push(Node::Text(rest[..lt].to_string()));
        }
        rest = &rest[lt..];
        let skip = |rest: &str, end: &str| rest.find(end).expect("a markup end") + end.len();
        if rest.starts_with("<!--") {
            rest = &rest[skip(rest, "-->")..];
        } else if rest.starts_with("<?") {
            rest = &rest[skip(rest, "?>")..];
        } else if rest.starts_with("<![CDATA[") {
            let end = skip(rest, "]]>");
            out.push(Node::Text(rest[..end].to_string()));
            rest = &rest[end..];
        } else if let Some(close) = rest.strip_prefix("</") {
            let end = close.find('>').expect("an end tag ends");
            out.push(Node::Close(close[..end].trim().to_string()));
            rest = &close[end + 1..];
        } else {
            // A start tag: its end is the first `>` outside a quoted value.
            let bytes = rest.as_bytes();
            let mut quote = None;
            let mut end = 1;
            while end < bytes.len() {
                match (quote, bytes[end]) {
                    (None, b'"' | b'\'') => quote = Some(bytes[end]),
                    (Some(q), b) if b == q => quote = None,
                    (None, b'>') => break,
                    _ => {}
                }
                end += 1;
            }
            let inner = &rest[1..end];
            let (inner, empty) = match inner.strip_suffix('/') {
                Some(i) => (i, true),
                None => (inner, false),
            };
            let name_end = inner
                .find(|c: char| c.is_whitespace())
                .unwrap_or(inner.len());
            let name = inner[..name_end].to_string();
            let mut attrs = Vec::new();
            let mut tail = inner[name_end..].trim_start();
            while let Some(eq) = tail.find('=') {
                let key = tail[..eq].trim().to_string();
                let after = tail[eq + 1..].trim_start();
                let q = after.chars().next().expect("a quoted value");
                let close = after[1..].find(q).expect("a value ends") + 1;
                attrs.push((key, unescape(&after[1..close])));
                tail = after[close + 1..].trim_start();
            }
            out.push(Node::Open { name, attrs, empty });
            rest = &rest[end + 1..];
        }
    }
    if !rest.is_empty() {
        out.push(Node::Text(rest.to_string()));
    }
    out
}

/// `([0-9]+)([=<>]=?)(.*)`, the form of the stylesheet's comparisons, as the
/// condition `Var<n> <op> <value>`, the value quoted when `quote`.
fn comparison(value: &str, quote: bool) -> Option<String> {
    let digits = value.find(|c: char| !c.is_ascii_digit())?;
    if digits == 0 {
        return None;
    }
    let rest = &value[digits..];
    let first = rest.chars().next().filter(|c| "=<>".contains(*c))?;
    let op_len = if rest[1..].starts_with('=') { 2 } else { 1 };
    let op = if first == '=' && op_len == 1 {
        "==".to_string()
    } else {
        rest[..op_len].to_string()
    };
    let right = &rest[op_len..];
    let right = if quote {
        format!("'{right}'")
    } else {
        right.to_string()
    };
    Some(format!("Var{} {op} {right}", &value[..digits]))
}

/// The attribute `(name, value)` as the stylesheet writes it, or why it is
/// not written.
fn conf_attr(name: &str, value: &str) -> Result<Option<(String, String)>, Why> {
    let var = |v: &str| format!("Var{v}");
    let kept = |n: &str, v: String| Ok(Some((n.to_string(), v)));
    match name {
        "datamodel" => Ok(None),
        "targetpass" => kept("target", "pass".into()),
        "targetfail" => kept("target", "fail".into()),
        "id" => kept("id", var(value)),
        "location" => kept("location", var(value)),
        "expr" => kept("expr", value.into()),
        "quoteExpr" => kept("expr", format!("'{value}'")),
        "varExpr" => kept("expr", var(value)),
        "idVal" => comparison(value, false).map_or(Err(Why::Other), |c| kept("cond", c)),
        "idQuoteVal" => comparison(value, true).map_or(Err(Why::Other), |c| kept("cond", c)),
        "VarEqVar" => match value.split_once(' ') {
            Some((a, b)) => kept("cond", format!("{} === {}", var(a), var(b))),
            None => Err(Why::Other),
        },
        "inState" => kept("cond", format!("In('{value}')")),
        "true" => kept("cond", "true".into()),
        "false" => kept("cond", "false".into()),
        "nonBoolean" => kept("cond", model::NON_BOOLEAN.into()),
        "isBound" => kept("cond", format!("{} !== undefined", var(value))),
        other => Err(Why::of_conf(other)),
    }
}

/// Why the expression `text` is not one the model reads, if it is not.
fn expression(text: &str) -> Option<Why> {
    if model::parse(text).is_ok() {
        return None;
    }
    if text.trim_start().starts_with('_') || text.contains("_event") {
        Some(Why::SystemVariables)
    } else {
        Some(Why::Ecmascript)
    }
}

/// What a document asks of the host.
enum Prepared {
    /// The document as the stylesheet rewrites it, ready to read.
    Run(String),
    /// Why it is not applicable.
    NotApplicable(Why),
}

/// The document `txml` as the stylesheet rewrites it for this host, or the
/// first reason it is not applicable.
fn prepare(txml: &str) -> Prepared {
    let mut why: BTreeSet<Why> = BTreeSet::new();
    let mut out = String::from("<?xml version=\"1.0\"?>\n");
    let mut parents: Vec<String> = Vec::new();
    let tag = |name: &str, attrs: &[(String, String)], empty: bool| {
        let mut t = format!("<{name}");
        for (k, v) in attrs {
            t.push_str(&format!(" {k}=\"{}\"", escape(v)));
        }
        t.push_str(if empty { "/>" } else { ">" });
        t
    };
    for node in nodes(txml) {
        match node {
            Node::Text(text) => {
                if !text.trim().is_empty() && parents.last().is_some_and(|p| p == "data") {
                    why.insert(Why::EventData);
                }
                out.push_str(&text);
            }
            Node::Close(name) => {
                parents.pop();
                if !name.starts_with("conf:") {
                    out.push_str(&format!("</{name}>"));
                }
            }
            Node::Open { name, attrs, empty } => {
                if !empty {
                    parents.push(name.clone());
                }
                let get = |k: &str| attrs.iter().find(|(n, _)| n == k).map(|(_, v)| v.as_str());
                if let Some(conf) = name.strip_prefix("conf:") {
                    match conf {
                        "pass" | "fail" => out.push_str(&format!(
                            "<final id=\"{conf}\"><onentry><log label=\"Outcome\" expr=\"'{conf}'\"/></onentry></final>"
                        )),
                        "incrementID" => {
                            let id = get("id").unwrap_or_default();
                            out.push_str(&format!("<assign location=\"Var{id}\" expr=\"Var{id} + 1\"/>"));
                        }
                        "sumVars" => {
                            let (a, b) = (get("id1").unwrap_or_default(), get("id2").unwrap_or_default());
                            out.push_str(&format!("<assign location=\"Var{a}\" expr=\"Var{a} + Var{b}\"/>"));
                        }
                        other => {
                            why.insert(Why::of_conf(other));
                        }
                    }
                    continue;
                }
                match name.as_str() {
                    "invoke" | "finalize" => {
                        why.insert(Why::Invoke);
                    }
                    "cancel" => {
                        why.insert(Why::Delayed);
                    }
                    "script" | "foreach" => {
                        why.insert(Why::Ecmascript);
                    }
                    "donedata" | "content" | "param" => {
                        why.insert(Why::EventData);
                    }
                    _ => {}
                }
                let mut kept: Vec<(String, String)> = Vec::new();
                for (k, v) in &attrs {
                    if k == "xmlns:conf" {
                        continue;
                    }
                    match k.strip_prefix("conf:") {
                        Some(c) => match conf_attr(c, v) {
                            Ok(Some(pair)) => kept.push(pair),
                            Ok(None) => {}
                            Err(w) => {
                                why.insert(w);
                            }
                        },
                        None => kept.push((k.clone(), v.clone())),
                    }
                }
                let value = |k: &str| kept.iter().find(|(n, _)| n == k).map(|(_, v)| v.clone());
                if name == "scxml"
                    && value("datamodel").is_some_and(|d| d == "ecmascript" || d == "xpath")
                {
                    why.insert(Why::Ecmascript);
                }
                if name == "scxml" && value("binding").is_some_and(|b| b == "late") {
                    why.insert(Why::LateBinding);
                }
                if name == "data" && value("src").is_some() {
                    why.insert(Why::EventData);
                }
                if name == "send" {
                    for (k, v) in &kept {
                        match (k.as_str(), v.as_str()) {
                            ("event", _) | ("target", "#_internal") => {}
                            ("delay" | "delayexpr", _) => {
                                why.insert(Why::Delayed);
                            }
                            ("target", t)
                                if t.starts_with("#_parent")
                                    || t.starts_with("#_child")
                                    || t.starts_with("#_invoke") =>
                            {
                                why.insert(Why::Invoke);
                            }
                            _ => {
                                why.insert(Why::SendTarget);
                            }
                        }
                    }
                    if value("event").is_none() {
                        why.insert(Why::EventData);
                    }
                }
                for k in ["cond", "expr", "location"] {
                    if name == "log" {
                        break;
                    }
                    if let Some(text) = value(k) {
                        if k == "cond" && text == model::NON_BOOLEAN {
                            continue;
                        }
                        let bad = if k == "location" {
                            (!model::is_location(&text))
                                .then(|| expression(&text).unwrap_or(Why::Ecmascript))
                        } else {
                            expression(&text)
                        };
                        if let Some(w) = bad {
                            why.insert(w);
                        }
                    }
                }
                out.push_str(&tag(&name, &kept, empty));
            }
        }
    }
    match why.first() {
        Some(&w) => Prepared::NotApplicable(w),
        None => Prepared::Run(out),
    }
}

/// What the caller of the crate decides in an assertion of the section
/// `section`, when it is the caller's and not the crate's: the crate has no
/// data model and runs no executable content, so a run of such a document
/// reaches its final state through the test-side model alone.
fn host_part(section: &str) -> Option<&'static str> {
    match section {
        "data" | "assign" | "ecma-profile" => Some("the data model, which the caller supplies"),
        "if" | "foreach" | "script" => Some("executable content, which the caller runs"),
        _ => None,
    }
}

// ── The host ─────────────────────────────────────────────────────────────────

/// The data items of `chart` in document order, each with its `expr`.
fn data_of(chart: &Statechart) -> Vec<(String, Option<String>)> {
    fn walk(states: &[State], out: &mut Vec<(String, Option<String>)>) {
        for s in states {
            out.extend(s.datamodel.items.iter().map(item));
            walk(&s.children, out);
        }
    }
    fn item(i: &scxml::DataItem) -> (String, Option<String>) {
        let expr = match &i.value {
            Some(scxml::DataValue::Expr(e)) => Some(e.to_string()),
            _ => None,
        };
        (i.id.to_string(), expr)
    }
    let mut out: Vec<_> = chart.datamodel.items.iter().map(item).collect();
    walk(&chart.states, &mut out);
    out
}

/// What the host runs for the action `a` of the crate's model.
fn act(a: &Action) -> Act {
    match &a.kind {
        ActionKind::Raise { event } => Act::Raise(event.to_string()),
        ActionKind::Send {
            message:
                SendMessage::Event {
                    event: ValueOrExpr::Value(event),
                    namelist,
                    params,
                },
            target,
            send_type: None,
            id: None,
            delay: None,
        } if namelist.is_empty() && params.is_empty() => match target {
            None => Act::External(event.to_string()),
            Some(ValueOrExpr::Value(t)) if t == "#_internal" => Act::Internal(event.to_string()),
            Some(_) => Act::Other("a send to another target".to_string()),
        },
        ActionKind::Assign {
            location,
            value: Content::Expr(expr),
        } => Act::Assign {
            location: location.to_string(),
            expr: expr.to_string(),
        },
        ActionKind::If {
            cond,
            actions,
            else_ifs,
            else_actions,
        } => {
            let mut branches = vec![(cond.to_string(), actions.iter().map(act).collect())];
            branches.extend(
                else_ifs
                    .iter()
                    .map(|b| (b.cond.to_string(), b.actions.iter().map(act).collect())),
            );
            Act::If {
                branches,
                otherwise: else_actions
                    .as_ref()
                    .map_or_else(Vec::new, |l| l.iter().map(act).collect()),
            }
        }
        ActionKind::Log { .. } => Act::Log,
        other => Act::Other(format!("{other:?}")),
    }
}

/// The interpreter's answer on `ir`, whose data items are `data`.
fn interpreter_answer(ir: &ResolvedChart, data: &[(String, Option<String>)]) -> String {
    let machine = Machine::try_new(ir).expect("a resolved chart builds a machine");
    let model = Mutex::new(Model::from_data(data));
    let guards = guard_fn(
        |_, text: &str, cx: &scxml::interpret::GuardContext<'_>| {
            model
                .lock()
                .expect("the model")
                .condition(text, &|id: &str| cx.is_active(id))
                .map_err(GuardError::new)
        },
        |_, _, _| Ok(true),
    );
    let env = Env::new(&guards).with_limits(Limits::default().with_guard_errors_as_false(true));
    let mut external: VecDeque<String> = VecDeque::new();
    let mut micro = match machine.begin_initial(&env) {
        Ok(m) => m,
        Err(e) => return model::refused(&e.to_string()),
    };
    let mut events = 0;
    loop {
        let end = loop {
            let mut raised = Vec::new();
            for (after, a) in micro.actions().iter().enumerate() {
                let action = ir.action(a.id).expect("an action of the chart");
                let mut effects = Effects::default();
                let config = micro.configuration();
                model.lock().expect("the model").run_top(
                    &act(action),
                    &|id: &str| config.is_active(id),
                    &mut effects,
                );
                if let Some(what) = effects.refused {
                    return model::refused(&what);
                }
                raised.extend(effects.raised.into_iter().map(|event| Raised {
                    after,
                    event: Event::new(event),
                }));
                external.extend(effects.external);
            }
            let here = micro.configuration().clone();
            match machine.resume(micro, &raised, &env) {
                Ok(Some(next)) => micro = next,
                Ok(None) => break here,
                Err(e) => return model::refused(&e.to_string()),
            }
        };
        if end.is_halted(&machine) {
            let active: Vec<&str> = end.active.iter().map(|s| s.as_str()).collect();
            return model::halted(end.is_active("pass"), end.is_active("fail"), &active);
        }
        let Some(event) = external.pop_front() else {
            return model::waiting(&end.leaves(&machine).collect::<Vec<_>>());
        };
        events += 1;
        if events > MAX_EVENTS {
            return model::ran_on(MAX_EVENTS);
        }
        micro = match machine.begin(&end, &Event::new(event), &env) {
            Ok(m) => m,
            Err(e) => return model::refused(&e.to_string()),
        };
    }
}

/// The items of the driver for one generated module, the module's own types
/// read through `use super::*`.
const DRIVE: &str = r##"use std::cell::RefCell;
use std::collections::VecDeque;

use crate::model::{self, Act, Effects, Model};

struct Host<'m> {
    model: &'m RefCell<Model>,
}

impl Guards for Host<'_> {
    type Error = String;

    fn holds(&self, guard: Guard, cx: &Context<'_>) -> Result<bool, Self::Error> {
        self.model.borrow().condition(guard.text(), &|id: &str| cx.config.is_active(id))
    }

    fn quorum_met(&self, _: Transition, _: u32, _: &Context<'_>) -> Result<bool, Self::Error> {
        Ok(true)
    }
}

fn act(a: &ActionKind) -> Act {
    match a {
        ActionKind::Raise { event } => Act::Raise(event.to_string()),
        ActionKind::Send {
            message: SendMessage::Event { event: ValueOrExpr::Value(event), namelist: [], params: [] },
            target,
            send_type: None,
            id: None,
            delay: None,
        } => match target {
            None => Act::External(event.to_string()),
            Some(ValueOrExpr::Value("#_internal")) => Act::Internal(event.to_string()),
            Some(_) => Act::Other("a send to another target".to_string()),
        },
        ActionKind::Assign { location, value: Content::Expr(expr) } => Act::Assign {
            location: location.to_string(),
            expr: expr.to_string(),
        },
        ActionKind::If { cond, actions, else_ifs, else_actions, .. } => {
            let mut branches = vec![(cond.to_string(), actions.iter().map(act).collect())];
            branches.extend(else_ifs.iter().map(|b| (b.cond.to_string(), b.actions.iter().map(act).collect())));
            Act::If {
                branches,
                otherwise: else_actions.map_or_else(Vec::new, |l| l.iter().map(act).collect()),
            }
        }
        ActionKind::Log { .. } => Act::Log,
        other => Act::Other(format!("{other:?}")),
    }
}

pub fn run(data: &[(String, Option<String>)]) -> String {
    let model = RefCell::new(Model::from_data(data));
    let host = Host { model: &model };
    let limits = Limits::default().with_guard_errors_as_false(true);
    let mut external: VecDeque<String> = VecDeque::new();
    let mut micro = match Config::begin_initial_with(&host, &limits) {
        Ok(m) => m,
        Err(e) => return model::refused(&e.to_string()),
    };
    let mut events = 0;
    loop {
        let end = loop {
            let mut raised = Vec::new();
            for (after, a) in micro.actions().iter().enumerate() {
                let mut effects = Effects::default();
                let config = micro.config();
                model
                    .borrow_mut()
                    .run_top(&act(a.action), &|id: &str| config.is_active(id), &mut effects);
                if let Some(what) = effects.refused {
                    return model::refused(&what);
                }
                raised.extend(effects.raised.into_iter().map(|event| Raised { after, event }));
                external.extend(effects.external);
            }
            let here = micro.config().clone();
            match Config::resume(micro, &raised, &host) {
                Ok(Some(next)) => micro = next,
                Ok(None) => break here,
                Err(e) => return model::refused(&e.to_string()),
            }
        };
        if end.is_halted() {
            return model::halted(end.is_active("pass"), end.is_active("fail"), &end.active_ids());
        }
        let Some(event) = external.pop_front() else {
            let leaves: Vec<&str> = end.leaves().iter().map(|s| s.id()).collect();
            return model::waiting(&leaves);
        };
        events += 1;
        if events > MAX_EVENTS {
            return model::ran_on(MAX_EVENTS);
        }
        micro = match end.begin_with(&event, &host, &limits) {
            Ok(m) => m,
            Err(e) => return model::refused(&e.to_string()),
        };
    }
}
"##;

/// The driver of `n` generated modules, `c0.rs` to `c<n-1>.rs`, beside the
/// model: its first argument names the module, its second the file of the
/// data items, one per line, the id and the `expr` after a tab.
fn driver_source(n: usize) -> String {
    let mut out = format!("mod model;\n\nconst MAX_EVENTS: usize = {MAX_EVENTS};\n\n");
    for c in 0..n {
        out.push_str(&format!(
            "mod c{c} {{\n    include!(\"c{c}.rs\");\n\n    pub mod drive {{\n        use super::*;\n        use crate::MAX_EVENTS;\n{DRIVE}\n    }}\n}}\n\n"
        ));
    }
    out.push_str(
        "fn main() {\n    let mut args = std::env::args().skip(1);\n    \
         let chart: usize = args.next().expect(\"chart\").parse().expect(\"chart\");\n    \
         let path = args.next().expect(\"data path\");\n    \
         let text = std::fs::read_to_string(path).expect(\"data readable\");\n    \
         let data: Vec<(String, Option<String>)> = text\n        .lines()\n        \
         .map(|l| match l.split_once('\\t') {\n            \
         Some((id, expr)) => (id.to_string(), Some(expr.to_string())),\n            \
         None => (l.to_string(), None),\n        })\n        .collect();\n    \
         let answer = match chart {\n",
    );
    for c in 0..n {
        out.push_str(&format!("        {c} => c{c}::drive::run(&data),\n"));
    }
    out.push_str(
        "        _ => panic!(\"no chart {chart}\"),\n    };\n    println!(\"{answer}\");\n}\n",
    );
    out
}

// ── The runs ─────────────────────────────────────────────────────────────────

/// A document read and resolved, ready for both runners.
struct Ready {
    ir: ResolvedChart,
    data: Vec<(String, Option<String>)>,
    source: String,
}

/// What a document of the manifest gave.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    NotApplicable(&'static str),
    /// The crate refused the document before any run: the reader, resolve or
    /// the generator, with its message.
    Refused(String),
    /// The interpreter's answer and the generated code's.
    Ran {
        interpreter: String,
        generated: String,
    },
}

/// One row of the table.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Row {
    id: String,
    verdict: &'static str,
    reason: String,
    assertion: String,
}

const HEADER: &str = "id\tverdict\treason\tassertion";

fn row(doc: &Doc, outcome: &Outcome) -> Row {
    let (verdict, reason) = match outcome {
        Outcome::NotApplicable(why) => ("not applicable", (*why).to_string()),
        Outcome::Refused(e) => ("fail", format!("refused before any run: {e}")),
        Outcome::Ran {
            interpreter,
            generated,
        } if interpreter == "pass" && generated == "pass" => match host_part(&doc.section) {
            Some(part) => (
                "not applicable",
                format!(
                    "{part}: both runners reach the final state pass through the test-side model"
                ),
            ),
            None => (
                "pass",
                "both runners reach the final state pass".to_string(),
            ),
        },
        Outcome::Ran {
            interpreter,
            generated,
        } => (
            "fail",
            format!("the interpreter: {interpreter}; the generated code: {generated}"),
        ),
    };
    Row {
        id: doc.id.clone(),
        verdict,
        reason: collapsed(&reason),
        assertion: doc.assertion.clone(),
    }
}

/// The table's text.
fn table_text(rows: &[Row]) -> String {
    let mut out = format!("{HEADER}\n");
    for r in rows {
        out.push_str(&format!(
            "{}\t{}\t{}\t{}\n",
            r.id, r.verdict, r.reason, r.assertion
        ));
    }
    out
}

/// The outcome of every document of the manifest, computed once for every
/// test of this file.
fn outcomes() -> &'static Vec<(Doc, Outcome)> {
    static OUTCOMES: OnceLock<Vec<(Doc, Outcome)>> = OnceLock::new();
    OUTCOMES.get_or_init(run_all)
}

fn run_all() -> Vec<(Doc, Outcome)> {
    let docs = manifest();
    let mut outcomes: Vec<Option<Outcome>> = Vec::new();
    let mut ready: Vec<(usize, Ready)> = Vec::new();
    for (at, doc) in docs.iter().enumerate() {
        if doc.manual {
            outcomes.push(Some(Outcome::NotApplicable("judged by hand")));
            continue;
        }
        let path = folder().join(&doc.uri);
        let txml =
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let text = match prepare(&txml) {
            Prepared::NotApplicable(why) => {
                outcomes.push(Some(Outcome::NotApplicable(why.text())));
                continue;
            }
            Prepared::Run(text) => text,
        };
        let refused =
            |what: &str, e: &dyn std::fmt::Display| Some(Outcome::Refused(format!("{what}: {e}")));
        let chart = match scxml::parse_xml(&text) {
            Ok(c) => c,
            Err(e) => {
                outcomes.push(refused("parse_xml", &e));
                continue;
            }
        };
        let ir = match scxml::resolve(&chart) {
            Ok(ir) => ir,
            Err(e) => {
                outcomes.push(refused("resolve", &e));
                continue;
            }
        };
        let options = CodegenOptions::default().with_source(format!("{}.scxml", doc.id));
        let source = match generate(&ir, &options) {
            Ok(s) => s,
            Err(e) => {
                outcomes.push(refused("generate", &e));
                continue;
            }
        };
        outcomes.push(None);
        ready.push((
            at,
            Ready {
                data: data_of(&chart),
                ir,
                source,
            },
        ));
    }
    let generated = generated_answers(&ready);
    for ((at, r), generated) in ready.iter().zip(generated) {
        outcomes[*at] = Some(Outcome::Ran {
            interpreter: interpreter_answer(&r.ir, &r.data),
            generated,
        });
    }
    docs.into_iter()
        .zip(outcomes)
        .map(|(d, o)| (d, o.expect("every document has an outcome")))
        .collect()
}

/// The generated code's answer on each ready document, all modules built in
/// one `rustc` run.
fn generated_answers(ready: &[(usize, Ready)]) -> Vec<String> {
    let dir = work_dir(WORK, "documents");
    for (c, (_, r)) in ready.iter().enumerate() {
        write_into(&dir, &format!("c{c}.rs"), &r.source);
    }
    write_into(&dir, "model.rs", include_str!("w3c/model.rs"));
    let driver = write_into(&dir, "driver.rs", &driver_source(ready.len()));
    let exe = dir.join(format!("driver{}", std::env::consts::EXE_SUFFIX));
    let started = std::time::Instant::now();
    let built = output_within_for(
        rustc()
            .args(["--edition=2024", "-D", "warnings", "-A", "dead_code", "-o"])
            .arg(&exe)
            .arg(&driver),
        "the conformance documents: rustc of the driver",
        COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "the driver of the conformance documents does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    println!(
        "{} generated modules built by one rustc in {:?}",
        ready.len(),
        started.elapsed()
    );
    ready
        .iter()
        .enumerate()
        .map(|(c, (_, r))| {
            let lines: Vec<String> = r
                .data
                .iter()
                .map(|(id, expr)| match expr {
                    Some(e) => format!("{id}\t{e}"),
                    None => id.clone(),
                })
                .collect();
            let path = write_into(&dir, &format!("c{c}.data"), &lines.join("\n"));
            let run = output_within(
                std::process::Command::new(&exe)
                    .arg(c.to_string())
                    .arg(&path),
                &format!("module c{c}: the driver"),
            )
            .unwrap_or_else(|e| panic!("{e}"));
            assert!(
                run.status.success(),
                "module c{c}: the driver failed:\n{}",
                String::from_utf8_lossy(&run.stderr)
            );
            String::from_utf8(run.stdout)
                .expect("utf-8")
                .trim_end()
                .to_string()
        })
        .collect()
}

/// The rows of every document, in the manifest's order.
fn rows() -> Vec<Row> {
    outcomes().iter().map(|(d, o)| row(d, o)).collect()
}

/// Compare the table `written` with `rows`: `Err` names each row that
/// differs, is missing or is not the manifest's.
fn compare(rows: &[Row], written: &str) -> Result<(), Vec<String>> {
    let mut problems = Vec::new();
    let mut lines = written.lines();
    if lines.next() != Some(HEADER) {
        problems.push(format!("the header is not {HEADER:?}"));
    }
    let written: Vec<&str> = lines.collect();
    let expected = table_text(rows);
    let expected: Vec<&str> = expected.lines().skip(1).collect();
    for r in rows {
        let line = expected
            .iter()
            .find(|l| l.split('\t').next() == Some(r.id.as_str()))
            .expect("a row of its own");
        let found: Vec<&str> = written
            .iter()
            .copied()
            .filter(|l| l.split('\t').next() == Some(r.id.as_str()))
            .collect();
        match found.as_slice() {
            [] => problems.push(format!("{}: no row", r.id)),
            [one] if one == line => {}
            [one] => problems.push(format!(
                "{}: the table says\n  {one}\nthe runs give\n  {line}",
                r.id
            )),
            _ => problems.push(format!("{}: {} rows", r.id, found.len())),
        }
    }
    for l in &written {
        let id = l.split('\t').next().unwrap_or_default();
        if !rows.iter().any(|r| r.id == id) {
            problems.push(format!("{id}: a row for no document of the manifest"));
        }
    }
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems)
    }
}

fn table_path() -> PathBuf {
    folder().join("conformance.tsv")
}

/// Compare the table at `path` with `generated`, the text the runs give,
/// and bless it when `bless` is set, by the rule of every golden file: the
/// one way the table test compares and blesses the table, so that a test of
/// this function holds what a bless does to the table.
fn compare_table(path: &Path, generated: &str, bless: bool) -> Result<(), String> {
    golden::compare(path, generated, Marker::FirstLine, bless)
}

/// The table as `written`, without the marker line when it is back on top,
/// read as the golden rule reads it: so that every test reads the same rows
/// while a verdict moves on purpose.
fn without_marker(written: &str) -> &str {
    match written.split_once('\n') {
        Some((first, rest)) if first == MARKER => rest,
        _ => written,
    }
}

// ── The tests ────────────────────────────────────────────────────────────────

#[test]
fn every_document_of_the_manifest_has_one_row() {
    let docs = manifest();
    assert!(
        docs.len() >= 200,
        "{} documents in the manifest",
        docs.len()
    );
    let written = std::fs::read_to_string(table_path()).expect("the table");
    let mut lines = without_marker(&written).lines();
    assert_eq!(lines.next(), Some(HEADER));
    let rows: Vec<Vec<&str>> = lines.map(|l| l.split('\t').collect()).collect();
    assert_eq!(rows.len(), docs.len(), "one row for each document");
    for (doc, r) in docs.iter().zip(&rows) {
        assert_eq!(r.len(), 4, "{}: four columns", doc.id);
        assert_eq!(r[0], doc.id, "the rows follow the manifest's order");
        assert!(
            ["pass", "fail", "not applicable"].contains(&r[1]),
            "{}: the verdict {:?}",
            doc.id,
            r[1]
        );
        assert!(!r[2].is_empty() || r[1] == "pass", "{}: a reason", doc.id);
        assert_eq!(r[3], doc.assertion, "{}: the assertion's text", doc.id);
    }
    let ids: BTreeSet<&str> = rows.iter().map(|r| r[0]).collect();
    assert_eq!(ids.len(), rows.len(), "an id twice");
}

#[test]
fn the_conformance_table_is_what_the_runs_give() {
    let rows = rows();
    let text = table_text(&rows);
    let bless = std::env::var_os("SCXML_BLESS").is_some();
    if let Err(e) = compare_table(&table_path(), &text, bless) {
        // The rows that differ, read from the table without a marker line.
        let written = std::fs::read_to_string(table_path()).expect("the table");
        let problems = compare(&rows, without_marker(&written))
            .err()
            .unwrap_or_default();
        panic!("{e}\n{}", problems.join("\n"));
    }
    let count = |v: &str| rows.iter().filter(|r| r.verdict == v).count();
    println!(
        "conformance table: {} documents, {} pass, {} fail, {} not applicable",
        rows.len(),
        count("pass"),
        count("fail"),
        count("not applicable")
    );
    // The population the table is about: documents of every verdict but
    // fail run, and most of the suite needs what this host leaves out.
    assert!(count("pass") >= 15, "{} documents pass", count("pass"));
    assert!(count("not applicable") >= 100);
}

/// A bless through the table test's own comparison, on a copy of the table
/// with one verdict changed, is refused and leaves the copy as it is.
#[test]
fn a_bless_refuses_to_change_the_conformance_table() {
    // The table as frozen: without a marker line, should one be back.
    let written = std::fs::read_to_string(table_path()).expect("the table");
    let table = without_marker(&written);
    assert!(
        table.starts_with(&format!("{HEADER}\n")),
        "the table starts with a line other than its header"
    );
    let folder = std::env::temp_dir().join(format!(
        "a_bless_refuses_to_change_the_conformance_table-{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&folder).expect("a temporary folder");
    let copy = folder.join("conformance.tsv");
    let changed = table.replacen("\tpass\t", "\tfail\t", 1);
    assert_ne!(changed, table, "the change did not apply");
    std::fs::write(&copy, &changed).expect("written");

    let refused = compare_table(&copy, table, true);
    let left = std::fs::read_to_string(&copy).expect("readable");

    std::fs::remove_file(&copy).unwrap_or_else(|e| panic!("{}: {e}", copy.display()));
    std::fs::remove_dir(&folder).expect("the temporary folder is empty");

    assert!(
        refused.as_ref().is_err_and(|e| e.contains("is frozen")),
        "{refused:?}"
    );
    assert_eq!(left, changed, "a bless changed a frozen table");
}

#[test]
fn a_row_marked_fail_that_passes_fails_the_table() {
    let rows = rows();
    let text = table_text(&rows);
    assert_eq!(compare(&rows, &text), Ok(()));
    // A passing row marked fail.
    let passing = rows
        .iter()
        .find(|r| r.verdict == "pass")
        .expect("a passing row");
    let wrong = text.replacen(
        &format!("{}\tpass\t{}", passing.id, passing.reason),
        &format!("{}\tfail\tmarked by hand", passing.id),
        1,
    );
    assert_ne!(wrong, text, "the mutation did not apply");
    let problems = compare(&rows, &wrong).expect_err("a wrong verdict went unnoticed");
    assert_eq!(problems.len(), 1, "{problems:?}");
    assert!(
        problems[0].starts_with(&format!("{}:", passing.id)),
        "{problems:?}"
    );
    // An empty table: every row is unaccounted for.
    let problems = compare(&rows, &format!("{HEADER}\n")).expect_err("an empty table passed");
    assert_eq!(problems.len(), rows.len(), "{problems:?}");
}

#[test]
fn a_condition_that_cannot_be_evaluated_counts_as_false_in_both_runners() {
    // 309: the condition is false and the next transition is taken. 344:
    // error.execution is queued at that selection, ahead of the event the
    // next state raises on entry, and is taken in the same macrostep.
    for id in ["309", "344"] {
        let (_, outcome) = outcomes()
            .iter()
            .find(|(d, _)| d.id == id)
            .expect("a document of the manifest");
        assert_eq!(
            outcome,
            &Outcome::Ran {
                interpreter: "pass".to_string(),
                generated: "pass".to_string(),
            },
            "{id}"
        );
    }
}

#[test]
fn the_interpreter_and_the_generated_code_give_one_verdict_per_document() {
    let mut ran = 0;
    let mut differ = Vec::new();
    for (doc, outcome) in outcomes() {
        if let Outcome::Ran {
            interpreter,
            generated,
        } = outcome
        {
            ran += 1;
            if interpreter != generated {
                differ.push(format!(
                    "{}: the interpreter: {interpreter}; the generated code: {generated}",
                    doc.id
                ));
            }
        }
    }
    println!("{ran} documents ran through both runners");
    assert!(ran >= 20, "only {ran} documents ran");
    assert!(
        differ.is_empty(),
        "the runners differ:\n{}",
        differ.join("\n")
    );
}

#[test]
fn no_requirement_the_caller_decides_counts_as_a_pass() {
    let mut ran = 0;
    let mut passed = Vec::new();
    for (doc, outcome) in outcomes() {
        if host_part(&doc.section).is_none() {
            continue;
        }
        if matches!(outcome, Outcome::Ran { .. }) {
            ran += 1;
        }
        if row(doc, outcome).verdict == "pass" {
            passed.push(format!("{} ({})", doc.id, doc.section));
        }
    }
    assert!(
        passed.is_empty(),
        "rows the test-side model decides are counted as passes: {}",
        passed.join(", ")
    );
    // The population: such documents run, so the rule has rows to judge.
    assert!(ran > 0, "no document of those sections ran");
}

/// A document the host runs but for its `binding`.
const LATE: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0" binding="late"><state id="s0"><datamodel><data id="Var1" expr="1"/></datamodel><transition cond="Var1 == 1" target="pass"/><transition target="fail"/></state><final id="pass"/><final id="fail"/></scxml>"#;

#[test]
fn a_document_that_binds_its_data_late_is_not_run() {
    assert!(
        matches!(prepare(LATE), Prepared::NotApplicable(Why::LateBinding)),
        "a document with late binding would run with every item bound at the start"
    );
    let early = LATE.replace("binding=\"late\"", "binding=\"early\"");
    assert!(matches!(prepare(&early), Prepared::Run(_)));
}

#[test]
fn a_variable_bound_to_a_value_that_is_false_counts_as_bound() {
    let (attr, cond) = conf_attr("isBound", "1")
        .expect("isBound is written")
        .expect("as a condition");
    assert_eq!(attr, "cond");
    let model =
        |expr: Option<&str>| Model::from_data(&[("Var1".to_string(), expr.map(str::to_string))]);
    let none = |_: &str| false;
    for value in ["0", "''", "false", "1", "'a'"] {
        assert!(
            model(Some(value)).holds(&cond, &none),
            "{cond}: Var1 bound to {value} reads as unbound"
        );
    }
    assert!(
        !model(None).holds(&cond, &none),
        "{cond}: Var1 declared without a value reads as bound"
    );
    assert!(
        !Model::default().holds(&cond, &none),
        "{cond}: Var1 never declared reads as bound"
    );
}
