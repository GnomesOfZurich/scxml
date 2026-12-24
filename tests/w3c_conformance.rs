//! The W3C SCXML conformance documents of the supported subset, run through the
//! interpreter and through the generated code.
//!
//! `tests/w3c/` holds the manifest of the W3C SCXML 1.0 Implementation Report
//! test suite, the documents it names that are not judged by hand, the suite's
//! licence, and `conformance.tsv`, the table of verdicts: one row for each
//! document the manifest names, with its id, its verdict, the reason, and the
//! text of the assertion it tests.
//!
//! A document is run when the caller written in `tests/w3c/model.rs` can stand
//! for what it asks of its platform: a data model of integer, string and list
//! variables with `+`, comparison, `In()` and the system variables, the
//! executable content but for `<script>`, the external queue, sends with a
//! delay on a clock that never waits, and a session for each `<invoke>` of a
//! chart, its document written inline or beside the test's. The document is
//! rewritten as the suite's conformance stylesheet for ECMAScript rewrites it,
//! `conf:targetpass` to a target `pass`, `conf:idVal="1=2"` to the condition
//! `Var1 == 2`, `conf:nonBoolean` to the condition `return`, which the model
//! cannot evaluate, and so on, a few written in the model's own words (`Var1
//! === undefined` for `typeof Var1 === 'undefined'`). It is read with
//! `parse_xml` and resolved, and then run twice to its final state, a
//! condition the model cannot evaluate taken as false with `error.execution`
//! queued, as the standard requires (`Limits::with_guard_errors_as_false` in
//! both engines):
//!
//! - through `Machine::begin_initial`, `begin` and `resume` of the
//!   interpreter, the host answering guards from the model and running each
//!   microstep's actions on it before the next is selected, a failed action
//!   ending its block;
//! - through the module `codegen::generate` writes, every module of the table
//!   compiled with one driver in one `rustc` run, which runs the same host.
//!
//! A run that reaches the final state `pass` in both gives the verdict pass;
//! any other answer gives fail, with both answers as the reason, and so does a
//! document the crate refuses. Every document that fails is one of
//! [`DEPARTURES`], which the README states. A document that needs what this
//! host does not stand for is not applicable, with the first reason in the
//! order of [`Why`].
//!
//! The crate has no data model, runs no executable content and sends nothing:
//! the caller does. A document whose assertion is about one of these is run
//! like any other, but when both runners reach `pass` the test-side host has
//! met the assertion, not the crate: the row is not applicable, with the part
//! the caller decides as the reason ([`host_part`]). It says that the crate
//! gives a caller what the requirement needs. Any other answer still gives
//! fail.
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

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use golden::{MARKER, Marker};
use harness::{COMPILE_DEADLINE, output_within, output_within_for, rustc, work_dir, write_into};
use model::{
    Act, Arg, Document, Engine, Invocation, Microstep, Payload, Phase, Rest, Run, Send, Shared,
    Source, Step,
};
use scxml::codegen::{CodegenOptions, generate};
use scxml::interpret::{
    self, Configuration, Env, Event, GuardError, Limits, Machine, Micro, Raised, guard_fn,
};
use scxml::sanitize::{InputLimits, check};
use scxml::{
    Action, ActionKind, Content, DoneData, InvokeData, InvokeSource, ParamValue, ResolvedChart,
    ScxmlError, SendMessage, State, Statechart, ValueOrExpr,
};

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
    Http,
    Ecmascript,
    Outside,
    EventAndContent,
    Other,
}

impl Why {
    fn text(self) -> &'static str {
        match self {
            Why::Http => "the Basic HTTP Event I/O Processor",
            Why::Ecmascript => "ECMAScript or XPath data",
            Why::Outside => "data read from another document",
            Why::EventAndContent => {
                "a send with both an event and a content, which section 6.2.3 forbids"
            }
            Why::Other => "a construct of the conformance stylesheet this host does not write",
        }
    }

    /// The reason a `conf:` attribute or element of this name is not written.
    fn of_conf(name: &str) -> Why {
        const HTTP: &[&str] = &[
            "basicHTTPAccessURITarget",
            "methodIsPost",
            "eventRaw",
            "eventNamedParamHasValue",
            "eventIdParamHasValue",
            "messageBodyEquals",
        ];
        const ECMASCRIPT: &[&str] = &["script", "scriptBadSrc", "varNonexistentStruct"];
        if HTTP.contains(&name) {
            Why::Http
        } else if ECMASCRIPT.contains(&name) {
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
        "varExpr" | "varChildExpr" => kept("expr", var(value)),
        "srcExpr" => kept("srcexpr", var(value)),
        "arrayVar" | "arrayTextVar" => kept("array", var(value)),
        "illegalArray" => kept("expr", "7".into()),
        "item" => kept("item", var(value)),
        "illegalItem" => kept("item", "'continue'".into()),
        "index" => kept("index", var(value)),
        "compareIDVal" => match value.split_once('<') {
            Some((a, b)) => kept("cond", format!("{} < {}", var(a), var(b))),
            None => Err(Why::Other),
        },
        "idVal" | "namelistIdVal" => {
            comparison(value, false).map_or(Err(Why::Other), |c| kept("cond", c))
        }
        "idQuoteVal" => comparison(value, true).map_or(Err(Why::Other), |c| kept("cond", c)),
        "VarEqVar" | "VarEqVarStruct" => match value.split_once(' ') {
            Some((a, b)) => kept("cond", format!("{} === {}", var(a), var(b))),
            None => Err(Why::Other),
        },
        "varPrefix" => match value.split_once(' ') {
            Some((a, b)) => kept("cond", format!("StartsWith({}, {})", var(b), var(a))),
            None => Err(Why::Other),
        },
        "inState" => kept("cond", format!("In('{value}')")),
        "true" => kept("cond", "true".into()),
        "false" => kept("cond", "false".into()),
        "nonBoolean" => kept("cond", model::NO_VALUE.into()),
        "isBound" => kept("cond", format!("{} !== undefined", var(value))),
        "unboundVar" => kept("cond", format!("{} === undefined", var(value))),
        "noValue" => kept("cond", format!("!{}", var(value))),
        "name" => kept("name", var(value)),
        // Expressions and locations that fail.
        "illegalExpr" => kept("expr", model::NO_VALUE.into()),
        "invalidLocation" => kept("location", "foo.bar.baz".into()),
        "invalidNamelist" => kept("namelist", "\"foo".into()),
        // The arguments of a send and a cancel.
        "delay" => kept("delayexpr", format!("'{value}s'")),
        "delayFromVar" => kept("delayexpr", var(value)),
        "eventExpr" => kept("eventexpr", var(value)),
        "targetExpr" | "targetVar" => kept("targetexpr", var(value)),
        "typeExpr" => kept("typeexpr", var(value)),
        "sendIDExpr" => kept("sendidexpr", var(value)),
        "idlocation" => kept("idlocation", var(value)),
        "namelist" => kept("namelist", var(value)),
        "illegalTarget" => kept("target", "baz".into()),
        "unreachableTarget" => kept("target", "#_scxml_foo".into()),
        "invalidSendType" => kept("type", "27".into()),
        "invalidSendTypeExpr" | "invalidSessionID" => kept("expr", "27".into()),
        // The system variables.
        "systemVarExpr" => kept("expr", value.into()),
        "systemVarLocation" => kept("location", value.into()),
        "systemVarIsBound" => kept("cond", format!("{value} !== undefined")),
        "idSystemVarVal" => comparison(value, false).map_or(Err(Why::Other), |c| kept("cond", c)),
        "nameVarVal" => kept("cond", format!("_name === '{value}'")),
        "scxmlEventIOLocation" => kept("expr", "_ioprocessors.scxml.location".into()),
        "eventName" => kept("expr", "_event.name".into()),
        "eventType" => kept("expr", "_event.type".into()),
        "eventSendid" => kept("expr", "_event.sendid".into()),
        "eventField" => kept("expr", format!("_event.{value}")),
        "eventDataFieldValue" | "eventDataParamValue" => {
            kept("expr", format!("_event.data.{value}"))
        }
        "eventDataNamelistValue" => kept("expr", format!("_event.data.{}", var(value))),
        "eventNameVal" => kept("cond", format!("_event.name == '{value}'")),
        "eventvarVal" => comparison(value, false).map_or(Err(Why::Other), |c| {
            kept("cond", format!("_event.data.{c}"))
        }),
        "eventdataVal" => kept("cond", format!("_event.data == {value}")),
        "eventdataSomeVal" => kept("cond", "_event.data == 123".into()),
        "emptyEventData" => kept("cond", "_event.data === undefined".into()),
        "eventFieldHasNoValue" => kept("cond", format!("_event.{value} === undefined")),
        "originTypeEq" => kept("cond", format!("_event.origintype == '{value}'")),
        other => Err(Why::of_conf(other)),
    }
}

/// Whether the model reads the expression `text`, or knows it as one that
/// has no value.
fn expression(text: &str) -> bool {
    text == model::NO_VALUE || model::parse(text).is_ok()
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
                if !text.trim().is_empty()
                    && parents.last().is_some_and(|p| p == "data" || p == "assign")
                {
                    why.insert(Why::Ecmascript);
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
                        "sumVars" | "concatVars" => {
                            let (a, b) = (get("id1").unwrap_or_default(), get("id2").unwrap_or_default());
                            out.push_str(&format!("<assign location=\"Var{a}\" expr=\"Var{a} + Var{b}\"/>"));
                        }
                        "contentFoo" => out.push_str("<content>foo</content>"),
                        "array123" => out.push_str("[1,2,3]"),
                        "extendArray" => {
                            let id = get("id").unwrap_or_default();
                            out.push_str(&format!("<assign location=\"Var{id}\" expr=\"Var{id} + [4]\"/>"));
                        }
                        "someInlineVal" => out.push_str("123"),
                        "sendToSender" => {
                            let event = get("name").unwrap_or_default();
                            out.push_str(&format!("<send event=\"{event}\" targetexpr=\"_event.origin\" typeexpr=\"_event.origintype\"/>"));
                        }
                        other => {
                            why.insert(Why::of_conf(other));
                        }
                    }
                    continue;
                }
                match name.as_str() {
                    "script" => {
                        why.insert(Why::Ecmascript);
                    }
                    "content"
                        if parents
                            .iter()
                            .rev()
                            .nth(1)
                            .is_some_and(|p| p == "send+event") =>
                    {
                        why.insert(Why::EventAndContent);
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
                if (name == "data" || name == "script") && value("src").is_some() {
                    why.insert(Why::Outside);
                }
                if name == "send" {
                    if value("type").is_some_and(|t| t.contains("BasicHTTP")) {
                        why.insert(Why::Http);
                    }
                    if let Some(open) = parents.last_mut()
                        && !empty
                        && (value("event").is_some() || value("eventexpr").is_some())
                    {
                        *open = "send+event".to_string();
                    }
                }
                for k in ["cond", "expr", "location"] {
                    if name == "log" {
                        break;
                    }
                    if value(k).is_some_and(|text| !expression(&text)) {
                        why.insert(Why::Ecmascript);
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

/// What the caller of the crate decides in the assertion of `doc`, when it is
/// the caller's and not the crate's: the crate has no data model, runs no
/// executable content and sends nothing, so a run of such a document reaches
/// its final state through the test-side host.
fn host_part(doc: &Doc) -> Option<&'static str> {
    const DATA: &str = "the data model, which the caller supplies";
    const CONTENT: &str = "executable content, which the caller runs";
    const SENDING: &str = "sends and cancels, which the caller carries out";
    const EVENT: &str = "the system variables and the data of events, which the caller keeps";
    const INVOKING: &str = "invocations, which the caller carries out";
    match (doc.section.as_str(), doc.id.as_str()) {
        // A send to `#_internal` of a named event: the engine queues it.
        ("SCXMLEventProcessor", "189") => None,
        // A guard that fails: the engine raises the error.
        ("Expressions", "311" | "312") => Some(DATA),
        // An error of content: the caller raises it and ends the block.
        ("events", "401") | ("EvaluationofExecutableContent", "159") => Some(CONTENT),
        // `In()` in content, answered from the order of the exits and entries.
        ("SelectingTransitions", "409" | "411") => Some(CONTENT),
        ("data" | "assign" | "ecma-profile", _) => Some(DATA),
        ("if" | "foreach" | "script", _) => Some(CONTENT),
        ("send" | "cancel" | "SCXMLEventProcessor" | "BasicHTTPEventProcessor", _) => Some(SENDING),
        // The microsteps name the states entered and exited; the caller holds
        // its invocations back until the macrostep ends.
        (_, "422") => Some(INVOKING),
        ("invoke" | "finalize", _) => Some(INVOKING),
        ("SystemVariables" | "donedata" | "param" | "content", _) => Some(EVENT),
        _ => None,
    }
}

// ── The host ─────────────────────────────────────────────────────────────────

/// What the host reads of `chart` before it starts.
fn document_of(chart: &Statechart) -> Document {
    fn items(owner: &str, model: &scxml::DataModel, doc: &mut Document) {
        for i in &model.items {
            let expr = match &i.value {
                Some(scxml::DataValue::Expr(e) | scxml::DataValue::Content(e)) => {
                    Some(e.to_string())
                }
                _ => None,
            };
            doc.data.push((owner.to_string(), i.id.to_string(), expr));
        }
    }
    fn walk(parent: Option<&State>, states: &[State], doc: &mut Document) {
        for s in states {
            items(&s.id, &s.datamodel, doc);
            if let Some(parent) = parent
                && s.donedata != DoneData::default()
            {
                let payload = match &s.donedata {
                    DoneData::Params(params) => Payload::Fields(params.iter().map(field).collect()),
                    DoneData::Content(content) => whole(content),
                };
                let event = format!("done.state.{}", parent.id);
                doc.done.push((s.id.to_string(), event, payload));
            }
            doc.invokes
                .extend(s.invokes.iter().map(|i| invocation(&s.id, i)));
            walk(Some(s), &s.children, doc);
        }
    }
    let mut doc = Document {
        late: chart.binding == scxml::Binding::Late,
        name: chart.name.as_deref().unwrap_or_default().to_string(),
        ..Document::default()
    };
    items("", &chart.datamodel, &mut doc);
    walk(None, &chart.states, &mut doc);
    doc
}

/// What the host reads of an `<invoke>` of the state `state`.
fn invocation(state: &str, invoke: &scxml::Invoke) -> Invocation {
    Invocation {
        state: state.to_string(),
        invoke_type: invoke.invoke_type.as_ref().map(arg),
        source: match invoke.source.as_ref().expect("a document to invoke") {
            InvokeSource::Src(src) => Source::Uri(arg(src)),
            InvokeSource::Content(Content::Inline(t)) => Source::Markup(Arg::Value(t.to_string())),
            InvokeSource::Content(Content::Expr(e)) => Source::Markup(Arg::Expr(e.to_string())),
        },
        id: invoke.id.as_ref().map(arg),
        autoforward: invoke.autoforward,
        fields: match &invoke.data {
            InvokeData::Namelist(names) => names
                .iter()
                .map(|n| (n.to_string(), n.to_string()))
                .collect(),
            InvokeData::Params(params) => params.iter().map(field).collect(),
        },
        finalize: invoke
            .finalize
            .iter()
            .filter_map(|a| match act(a) {
                Act::Assign { location, expr } => Some((location, expr)),
                Act::Log => None,
                other => panic!("a finalize holds {other:?}"),
            })
            .collect(),
    }
}

/// The name of a `<param>` and its expression, or its location, which reads
/// as one.
fn field(p: &scxml::Param) -> (String, String) {
    let (ParamValue::Expr(value) | ParamValue::Location(value)) = &p.value;
    (p.name.to_string(), value.to_string())
}

/// What a `<content>` carries.
fn whole(content: &Content) -> Payload {
    match content {
        Content::Expr(e) => Payload::Expr(e.to_string()),
        Content::Inline(t) => Payload::Inline(t.to_string()),
    }
}

fn arg(a: &ValueOrExpr) -> Arg {
    match a {
        ValueOrExpr::Value(v) => Arg::Value(v.to_string()),
        ValueOrExpr::Expr(e) => Arg::Expr(e.to_string()),
    }
}

/// What the host runs for the action `a` of the crate's model.
fn act(a: &Action) -> Act {
    match &a.kind {
        ActionKind::Raise { event } => Act::Raise(event.to_string()),
        ActionKind::Send {
            message:
                SendMessage::Event {
                    event,
                    namelist,
                    params,
                },
            target,
            send_type,
            id,
            delay,
        } => Act::Send(Send {
            event: arg(event),
            target: target.as_ref().map(arg),
            send_type: send_type.as_ref().map(arg),
            id: id.as_ref().map(arg),
            delay: delay.as_ref().map(arg),
            payload: Payload::Fields(
                namelist
                    .iter()
                    .map(|n| (n.to_string(), n.to_string()))
                    .chain(params.iter().map(field))
                    .collect(),
            ),
        }),
        ActionKind::Cancel { sendid } => Act::Cancel(arg(sendid)),
        ActionKind::Assign {
            location,
            value: Content::Expr(expr),
        } => Act::Assign {
            location: location.to_string(),
            expr: expr.to_string(),
        },
        ActionKind::Assign {
            location,
            value: Content::Inline(text),
        } => Act::AssignInline {
            location: location.to_string(),
            text: text.to_string(),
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
        ActionKind::Foreach {
            array,
            item,
            index,
            actions,
        } => Act::Foreach {
            array: array.to_string(),
            item: item.to_string(),
            index: index.as_ref().map(ToString::to_string),
            actions: actions.iter().map(act).collect(),
        },
        ActionKind::Log { .. } => Act::Log,
        other => Act::Other(format!("{other:?}")),
    }
}

/// The microstep `micro` as the host reads it.
fn microstep(ir: &ResolvedChart, micro: &Micro) -> Microstep {
    let id = |s: &scxml::StateId| ir.state(*s).expect("a state of the chart").id.to_string();
    let steps = micro.actions().iter().map(|a| Step {
        act: act(ir.action(a.id).expect("an action of the chart")),
        phase: match a.phase {
            interpret::Phase::Exit => Phase::Exit,
            interpret::Phase::Transition => Phase::Transition,
            interpret::Phase::Entry => Phase::Entry,
        },
        state: a.state.to_string(),
    });
    micro
        .microstep()
        .map_or_else(Microstep::default, |m| Microstep {
            active: micro
                .configuration()
                .active
                .iter()
                .map(ToString::to_string)
                .collect(),
            event: m.event.as_ref().map(|e| e.name.to_string()),
            sources: m
                .transitions
                .iter()
                .map(|t| id(&ir.transition(*t).expect("a row of the chart").source))
                .collect(),
            exited: m.exited.iter().map(id).collect(),
            entered: m.entered.iter().map(id).collect(),
            steps: steps.collect(),
        })
}

/// The interpreter as the engine of a session.
struct Interpreted<'a> {
    ir: &'a ResolvedChart,
    machine: Machine<&'a ResolvedChart>,
    host: Shared,
    at: Option<Configuration>,
}

impl<'a> Interpreted<'a> {
    fn new(ir: &'a ResolvedChart, host: Shared) -> Self {
        Interpreted {
            ir,
            machine: Machine::try_new(ir).expect("a resolved chart builds a machine"),
            host,
            at: None,
        }
    }
}

impl Engine for Interpreted<'_> {
    fn macrostep(&mut self, event: Option<&str>) -> Result<Rest, String> {
        let host = &self.host;
        let guards = guard_fn(
            |_, text: &str, cx: &scxml::interpret::GuardContext<'_>| {
                let event = cx.event.map(|e| e.name.as_str());
                model::lock(host)
                    .guard(text, event, &|id: &str| cx.is_active(id))
                    .map_err(GuardError::new)
            },
            |_, _, _| Ok(true),
        );
        let env = Env::new(&guards).with_limits(Limits::default().with_guard_errors_as_false(true));
        let begun = match (&self.at, event) {
            (Some(at), Some(event)) => self.machine.begin(at, &Event::new(event), &env),
            _ => self.machine.begin_initial(&env),
        };
        let mut micro = begun.map_err(|e| e.to_string())?;
        let end = loop {
            let told = model::lock(host).run(&microstep(self.ir, &micro));
            if let Some(what) = told.refused {
                return Err(what);
            }
            for index in told.skipped {
                micro.skip(index);
            }
            for (index, event) in told.between {
                micro.raise_before(index, Event::new(event));
            }
            let raised: Vec<Raised> = told
                .raised
                .into_iter()
                .map(|(after, event)| Raised {
                    after,
                    event: Event::new(event),
                })
                .collect();
            let here = micro.configuration().clone();
            match self.machine.resume(micro, &raised, &env) {
                Ok(Some(next)) => micro = next,
                Ok(None) => break here,
                Err(e) => return Err(e.to_string()),
            }
        };
        let rest = Rest {
            halted: end.is_halted(&self.machine),
            active: end.active.iter().map(ToString::to_string).collect(),
            leaves: end.leaves(&self.machine).map(str::to_string).collect(),
        };
        self.at = Some(end);
        Ok(rest)
    }
}

/// The interpreter's run of the documents of `ready`.
fn interpreter_run(ready: &Ready) -> Run {
    model::drive(&ready.text, &|at, host| {
        Box::new(Interpreted::new(&ready.charts[at].0, host))
    })
}

/// The items of the driver for one generated module, the module's own types
/// read through `use super::*`.
const DRIVE: &str = r##"use crate::model::{self, Act, Arg, Payload, Rest, Shared};

struct Caller {
    host: Shared,
}

impl Guards for Caller {
    type Error = String;

    fn holds(&self, guard: Guard, cx: &Context<'_>) -> Result<bool, Self::Error> {
        model::lock(&self.host)
            .guard(guard.text(), cx.event, &|id: &str| cx.config.is_active(id))
    }

    fn quorum_met(&self, _: Transition, _: u32, _: &Context<'_>) -> Result<bool, Self::Error> {
        Ok(true)
    }
}

fn arg(a: &ValueOrExpr) -> Arg {
    match a {
        ValueOrExpr::Value(v) => Arg::Value(v.to_string()),
        ValueOrExpr::Expr(e) => Arg::Expr(e.to_string()),
    }
}

fn field(p: &Param) -> (String, String) {
    let (ParamValue::Expr(value) | ParamValue::Location(value)) = p.value;
    (p.name.to_string(), value.to_string())
}

fn act(a: &ActionKind) -> Act {
    match a {
        ActionKind::Raise { event } => Act::Raise(event.to_string()),
        ActionKind::Send {
            message: SendMessage::Event { event, namelist, params },
            target,
            send_type,
            id,
            delay,
        } => Act::Send(model::Send {
            event: arg(event),
            target: target.as_ref().map(arg),
            send_type: send_type.as_ref().map(arg),
            id: id.as_ref().map(arg),
            delay: delay.as_ref().map(arg),
            payload: Payload::Fields(
                namelist
                    .iter()
                    .map(|n| (n.to_string(), n.to_string()))
                    .chain(params.iter().map(field))
                    .collect(),
            ),
        }),
        ActionKind::Cancel { sendid } => Act::Cancel(arg(sendid)),
        ActionKind::Assign { location, value: Content::Expr(expr) } => Act::Assign {
            location: location.to_string(),
            expr: expr.to_string(),
        },
        ActionKind::Assign { location, value: Content::Inline(text) } => Act::AssignInline {
            location: location.to_string(),
            text: text.to_string(),
        },
        ActionKind::If { cond, actions, else_ifs, else_actions, .. } => {
            let mut branches = vec![(cond.to_string(), actions.iter().map(act).collect())];
            branches.extend(else_ifs.iter().map(|b| (b.cond.to_string(), b.actions.iter().map(act).collect())));
            Act::If {
                branches,
                otherwise: else_actions.map_or_else(Vec::new, |l| l.iter().map(act).collect()),
            }
        }
        ActionKind::Foreach { array, item, index, actions } => Act::Foreach {
            array: array.to_string(),
            item: item.to_string(),
            index: index.map(|i| i.to_string()),
            actions: actions.iter().map(act).collect(),
        },
        ActionKind::Log { .. } => Act::Log,
        other => Act::Other(format!("{other:?}")),
    }
}

fn microstep(micro: &Micro) -> model::Microstep {
    let ids = |list: &[&'static str]| list.iter().map(|s| s.to_string()).collect();
    let steps = micro.actions().iter().map(|a| model::Step {
        act: act(a.action),
        phase: match a.phase {
            Phase::Exit => model::Phase::Exit,
            Phase::Transition => model::Phase::Transition,
            Phase::Entry => model::Phase::Entry,
        },
        state: a.state.to_string(),
    });
    micro.microstep().map_or_else(model::Microstep::default, |m| model::Microstep {
        active: ids(&micro.config().active_ids()),
        event: m.event.clone(),
        sources: m.transitions.iter().map(|t| t.source_id().to_string()).collect(),
        exited: ids(&m.exited),
        entered: ids(&m.entered),
        steps: steps.collect(),
    })
}

/// The module as the engine of a session.
pub struct Engine {
    caller: Caller,
    at: Option<Config>,
}

impl Engine {
    pub fn new(host: Shared) -> Engine {
        Engine { caller: Caller { host }, at: None }
    }
}

impl model::Engine for Engine {
    fn macrostep(&mut self, event: Option<&str>) -> Result<Rest, String> {
        let limits = Limits::default().with_guard_errors_as_false(true);
        let begun = match (&self.at, event) {
            (Some(at), Some(event)) => at.begin_with(event, &self.caller, &limits),
            _ => Config::begin_initial_with(&self.caller, &limits),
        };
        let mut micro = begun.map_err(|e| e.to_string())?;
        let end = loop {
            let told = model::lock(&self.caller.host).run(&microstep(&micro));
            if let Some(what) = told.refused {
                return Err(what);
            }
            for index in told.skipped {
                micro.skip(index);
            }
            for (index, event) in told.between {
                micro.raise_before(index, &event);
            }
            let raised: Vec<Raised> = told.raised.into_iter()
                .map(|(after, event)| Raised { after, event })
                .collect();
            let here = micro.config().clone();
            match Config::resume(micro, &raised, &self.caller) {
                Ok(Some(next)) => micro = next,
                Ok(None) => break here,
                Err(e) => return Err(e.to_string()),
            }
        };
        let rest = Rest {
            halted: end.is_halted(),
            active: end.active_ids().iter().map(|s| s.to_string()).collect(),
            leaves: end.leaves().iter().map(|s| s.id().to_string()).collect(),
        };
        self.at = Some(end);
        Ok(rest)
    }
}
"##;

/// The driver of `n` generated modules, `c0.rs` to `c<n-1>.rs`, beside the
/// model: its first argument names the module of the document that is run,
/// which those it invokes follow, its second the file that
/// [`model::sources_text`] wrote of them.
fn driver_source(n: usize) -> String {
    let mut out = String::from("mod model;\n\n");
    for c in 0..n {
        out.push_str(&format!(
            "mod c{c} {{\n    include!(\"c{c}.rs\");\n\n    pub mod drive {{\n        use super::*;\n{DRIVE}\n    }}\n}}\n\n"
        ));
    }
    out.push_str(
        "fn engine(module: usize, host: model::Shared) -> Box<dyn model::Engine> {\n    \
         match module {\n",
    );
    for c in 0..n {
        out.push_str(&format!(
            "        {c} => Box::new(c{c}::drive::Engine::new(host)),\n"
        ));
    }
    out.push_str(
        "        _ => panic!(\"no module {module}\"),\n    }\n}\n\n\
         fn main() {\n    let mut args = std::env::args().skip(1);\n    \
         let first: usize = args.next().expect(\"module\").parse().expect(\"module\");\n    \
         let path = args.next().expect(\"document path\");\n    \
         let text = std::fs::read_to_string(path).expect(\"document readable\");\n    \
         print!(\"{}\", model::drive(&text, &|at, host| engine(first + at, host)).text());\n}\n",
    );
    out
}

// ── The runs ─────────────────────────────────────────────────────────────────

/// A document and those it invokes, read and resolved, ready for both
/// runners.
struct Ready {
    /// Each document's chart and generated module, the one to run first.
    charts: Vec<(ResolvedChart, String)>,
    /// What the host reads of them, as [`model::sources_text`] writes it.
    text: String,
}

/// The document `txml`, whose files lie in `folder`, ready to run, or its
/// outcome without a run.
///
/// The documents it may invoke are the files beside it, each under the
/// `file:` URI with the ending the suite gives a rewritten document, and the
/// markup its `<invoke>` and `<assign>` elements hold, each prepared and
/// read as it is.
fn ready(id: &str, folder: &Path, txml: &str) -> Result<Ready, Outcome> {
    let prepared = |txml: &str| match prepare(txml) {
        Prepared::NotApplicable(why) => Err(Outcome::NotApplicable(why.text())),
        Prepared::Run(text) => Ok(text),
    };
    let mut texts = vec![(String::new(), prepared(txml)?)];
    let beside = std::fs::read_dir(folder).expect("the document's folder");
    let mut names: Vec<String> = beside
        .map(|f| f.expect("a file").file_name().to_string_lossy().to_string())
        .filter(|n| n.contains("sub"))
        .collect();
    names.sort();
    for name in names {
        let txml = std::fs::read_to_string(folder.join(&name)).expect("a document beside it");
        let uri = format!("file:{}", name.replace(".txml", ".scxml"));
        texts.push((uri, prepared(&txml)?));
    }
    let mut charts = Vec::new();
    let mut sources: Vec<(String, Document)> = Vec::new();
    let mut at = 0;
    while let Some((name, text)) = texts.get(at).cloned() {
        let refused =
            |what: &str, e: &dyn std::fmt::Display| Outcome::Refused(format!("{what}: {e}"));
        let chart = scxml::parse_xml(&text).map_err(|e| refused("parse_xml", &e))?;
        let ir = scxml::resolve(&chart).map_err(|e| refused("resolve", &e))?;
        // Far below the default bound on the steps through history defaults.
        let few = InputLimits::default().with_max_history_steps(100);
        if let Err(e @ ScxmlError::LimitExceeded { .. }) = check(&chart, &few) {
            return Err(refused("check", &e));
        }
        let options = CodegenOptions::default().with_source(format!("{id}.scxml"));
        let source = generate(&ir, &options).map_err(|e| refused("generate", &e))?;
        let document = document_of(&chart);
        let assigned = ir.actions.iter().filter_map(|a| match act(a) {
            Act::AssignInline { text, .. } => Some(text),
            _ => None,
        });
        let invoked = document.invokes.iter().filter_map(|i| match &i.source {
            Source::Markup(Arg::Value(text)) => Some(text.clone()),
            _ => None,
        });
        for text in invoked.chain(assigned) {
            let name = model::collapsed(&text);
            if texts.iter().all(|(n, _)| *n != name) {
                texts.push((name, text));
            }
        }
        charts.push((ir, source));
        sources.push((name, document));
        at += 1;
    }
    Ok(Ready {
        charts,
        text: model::sources_text(&sources),
    })
}

/// What a document of the manifest gave.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    NotApplicable(&'static str),
    /// The crate refused the document before any run: the reader, resolve or
    /// the generator, with its message.
    Refused(String),
    /// The interpreter's run and the generated code's.
    Ran {
        interpreter: Run,
        generated: Run,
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
        } if interpreter.answer == "pass" && generated.answer == "pass" => match host_part(doc) {
            Some(part) => (
                "not applicable",
                format!(
                    "{part}: both runners reach the final state pass through the test-side host"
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
            format!(
                "the interpreter: {}; the generated code: {}",
                interpreter.answer, generated.answer
            ),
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
    let mut documents: Vec<(usize, Ready)> = Vec::new();
    for (at, doc) in docs.iter().enumerate() {
        if doc.manual {
            outcomes.push(Some(Outcome::NotApplicable("judged by hand")));
            continue;
        }
        let path = folder().join(&doc.uri);
        let txml =
            std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let folder = path.parent().expect("a document lies in a folder");
        match ready(&doc.id, folder, &txml) {
            Ok(document) => {
                outcomes.push(None);
                documents.push((at, document));
            }
            Err(outcome) => outcomes.push(Some(outcome)),
        }
    }
    let generated = generated_runs(&documents);
    for ((at, r), generated) in documents.iter().zip(generated) {
        outcomes[*at] = Some(Outcome::Ran {
            interpreter: interpreter_run(r),
            generated,
        });
    }
    docs.into_iter()
        .zip(outcomes)
        .map(|(d, o)| (d, o.expect("every document has an outcome")))
        .collect()
}

/// The generated code's run of each ready document, all modules built in
/// one `rustc` run.
fn generated_runs(ready: &[(usize, Ready)]) -> Vec<Run> {
    let dir = work_dir(WORK, "documents");
    let modules: Vec<&String> = ready
        .iter()
        .flat_map(|(_, r)| r.charts.iter().map(|(_, source)| source))
        .collect();
    for (c, source) in modules.iter().enumerate() {
        write_into(&dir, &format!("c{c}.rs"), source);
    }
    write_into(&dir, "model.rs", include_str!("w3c/model.rs"));
    let driver = write_into(&dir, "driver.rs", &driver_source(modules.len()));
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
        modules.len(),
        started.elapsed()
    );
    let mut next = 0;
    ready
        .iter()
        .map(|(_, r)| {
            let c = next;
            next += r.charts.len();
            let path = write_into(&dir, &format!("c{c}.document"), &r.text);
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
            Run::read(std::str::from_utf8(&run.stdout).expect("utf-8"))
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
    // The population the table is about.
    assert!(count("pass") >= 35, "{} documents pass", count("pass"));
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
        let Outcome::Ran {
            interpreter,
            generated,
        } = outcome
        else {
            panic!("{id}: {outcome:?}");
        };
        assert_eq!(
            (&*interpreter.answer, &*generated.answer),
            ("pass", "pass"),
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
            if interpreter.answer != generated.answer {
                differ.push(format!(
                    "{}: the interpreter: {}; the generated code: {}",
                    doc.id, interpreter.answer, generated.answer
                ));
            }
        }
    }
    println!("{ran} documents ran through both runners");
    assert!(ran >= 100, "only {ran} documents ran");
    assert!(
        differ.is_empty(),
        "the runners differ:\n{}",
        differ.join("\n")
    );
}

/// Every condition asked, microstep and configuration, of the document and of
/// each session it invokes, is the same in both engines: the events, the
/// states exited and entered and the actions, each in order.
#[test]
fn the_interpreter_and_the_generated_code_take_the_same_microsteps_in_every_document() {
    let (mut microsteps, mut asked, mut sessions) = (0, 0, 0);
    let mut differ = Vec::new();
    for (doc, outcome) in outcomes() {
        let Outcome::Ran {
            interpreter,
            generated,
        } = outcome
        else {
            continue;
        };
        let (a, b) = (&interpreter.trace, &generated.trace);
        let count = |what: &str| a.iter().filter(|line| line.contains(what)).count();
        microsteps += count(" Microstep {");
        asked += count(" asks ");
        sessions += count(" takes None");
        if let Some(at) = (0..a.len().max(b.len())).find(|&i| a.get(i) != b.get(i)) {
            differ.push(format!(
                "{}: line {at}\n  interpreter: {:?}\n  generated:   {:?}",
                doc.id,
                a.get(at),
                b.get(at)
            ));
        }
    }
    println!("{microsteps} microsteps, {asked} conditions and {sessions} sessions compared");
    assert!(differ.is_empty(), "{}", differ.join("\n"));
    assert!(microsteps > 500 && asked > 100 && sessions > 155);
}

/// The documents that fail, each for a departure the README states.
const DEPARTURES: &[(&str, &str)] = &[
    ("376", "the handlers of one state are read into one list"),
    ("378", "the handlers of one state are read into one list"),
    ("311", "an `event` of `.*` is refused"),
    ("312", "an `event` of `.*` is refused"),
];

#[test]
fn every_document_that_fails_is_a_departure_the_readme_states() {
    let failed: Vec<&str> = outcomes()
        .iter()
        .filter(|(doc, outcome)| row(doc, outcome).verdict == "fail")
        .map(|(doc, _)| doc.id.as_str())
        .collect();
    let stated: Vec<&str> = DEPARTURES.iter().map(|(id, _)| *id).collect();
    assert_eq!(failed, stated);
}

#[test]
fn no_requirement_the_caller_decides_counts_as_a_pass() {
    let mut ran = 0;
    let mut passed = Vec::new();
    for (doc, outcome) in outcomes() {
        if host_part(doc).is_none() {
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

/// A document whose state `s1` declares `Var1`, which the state before it
/// reads.
const LATE: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0" binding="late"><state id="s0"><transition cond="Var1 === undefined" target="s1"/><transition target="fail"/></state><state id="s1"><datamodel><data id="Var1" expr="1"/></datamodel><transition cond="Var1 == 1" target="pass"/><transition target="fail"/></state><final id="pass"/><final id="fail"/></scxml>"#;

/// The interpreter's answer on the document `text`.
fn answer(text: &str) -> String {
    let Prepared::Run(text) = prepare(text) else {
        panic!("not applicable: {text}")
    };
    let chart = scxml::parse_xml(&text).expect("the document is read");
    let ir = scxml::resolve(&chart).expect("the document resolves");
    let text = model::sources_text(&[(String::new(), document_of(&chart))]);
    let ready = Ready {
        charts: vec![(ir, String::new())],
        text,
    };
    interpreter_run(&ready).answer
}

#[test]
fn data_is_bound_when_its_state_is_entered_only_in_a_document_that_binds_late() {
    assert_eq!(answer(LATE), "pass");
    assert_eq!(answer(&LATE.replace("late", "early")), "fail");
}

#[test]
fn a_variable_bound_to_a_value_that_is_false_counts_as_bound() {
    let (attr, cond) = conf_attr("isBound", "1")
        .expect("isBound is written")
        .expect("as a condition");
    assert_eq!(attr, "cond");
    let bound = |data: &str| {
        answer(&format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0"><datamodel>{data}</datamodel><state id="s0"><transition cond="{cond}" target="pass"/><transition target="fail"/></state><final id="pass"/><final id="fail"/></scxml>"#
        ))
    };
    for value in ["0", "''", "false", "1", "'a'"] {
        assert_eq!(
            bound(&format!(r#"<data id="Var1" expr="{value}"/>"#)),
            "pass",
            "{cond}: Var1 bound to {value} reads as unbound"
        );
    }
    assert_eq!(bound(r#"<data id="Var1"/>"#), "fail", "declared, no value");
    assert_eq!(bound(r#"<data id="Var2" expr="1"/>"#), "fail", "undeclared");
}

#[test]
fn a_delay_is_read_as_a_css2_time() {
    for (text, expected) in [
        ("1s", Some(1_000)),
        ("0s", Some(0)),
        ("1.5s", Some(1_500)),
        (".5s", Some(500)),
        ("250ms", Some(250)),
        ("PT1S", None),
        ("1", None),
        ("s", None),
    ] {
        assert_eq!(model::milliseconds(text), expected, "{text}");
    }
}
