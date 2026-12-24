//! Random sessions: documents opened, changed, renamed in and closed in any
//! order, with requests between, against a new server that is given the last
//! text of each document alone. The case count comes from `PROPTEST_CASES`
//! (256 when unset).

#[path = "../../../tests/common/damaged.rs"]
mod damaged;
#[path = "../../../tests/common/near_xml.rs"]
mod near_xml;

use super::*;
use crate::text::{Position, Text};
use crate::wire::Incoming;
use damaged::arb_damaged;
use near_xml::arb_near_xml;
use proptest::prelude::*;
use proptest::sample::{Index, select};
use scxml::model::{State, Statechart};
use scxml::{ParsedXml, StateId, XmlOptions, parse_xml_with};
use std::collections::BTreeMap;

const URIS: [&str; 3] = ["file:///a.scxml", "file:///é b.scxml", "untitled:1"];
/// The new names of a rename. The last ones are no ids.
const NAMES: &[&str] = &["n", "b", "漢", "𐐀", "a.b", "n-1", "a", "", "a b", "1", "<"];
const REQUESTS: &[&str] = &[
    "textDocument/completion",
    "textDocument/definition",
    "textDocument/references",
    "textDocument/documentSymbol",
    "textDocument/hover",
    "textDocument/prepareRename",
];

#[derive(Debug, Clone)]
enum Step {
    Open(usize, String),
    /// A change with one text after another, the last of which stands.
    Change(usize, Vec<String>),
    /// A change of a part, which the server does not ask for.
    ChangePart(usize),
    Close(usize),
    /// A rename at a place, whose edits the client applies or not.
    Rename(usize, Index, &'static str, bool),
    Ask(usize, &'static str, Index),
    /// The server has no more messages to read.
    Rest,
}

fn step() -> impl Strategy<Value = Step> {
    let which = 0..URIS.len();
    let damaged = arb_damaged("..").boxed();
    let text = || prop_oneof![3 => arb_near_xml(2), 1 => damaged.clone()];
    prop_oneof![
        3 => (which.clone(), text()).prop_map(|(at, text)| Step::Open(at, text)),
        3 => (which.clone(), prop::collection::vec(text(), 0..3))
            .prop_map(|(at, texts)| Step::Change(at, texts)),
        1 => which.clone().prop_map(Step::ChangePart),
        1 => which.clone().prop_map(Step::Close),
        6 => (which.clone(), any::<Index>(), select(NAMES), any::<bool>())
            .prop_map(|(at, place, name, applied)| Step::Rename(at, place, name, applied)),
        4 => (which, select(REQUESTS), any::<Index>())
            .prop_map(|(at, what, place)| Step::Ask(at, what, place)),
        3 => Just(Step::Rest),
    ]
}

/// A server with what it sent since it was last read.
struct Session {
    server: Server<Vec<u8>>,
    /// The last diagnostics of each document, with their version.
    shown: BTreeMap<String, Value>,
    id: i64,
}

impl Session {
    fn new() -> Self {
        let mut session = Self {
            server: Server::new(Vec::new()),
            shown: BTreeMap::new(),
            id: 0,
        };
        let capabilities = json!({
            "textDocument": {"documentSymbol": {"hierarchicalDocumentSymbolSupport": true}},
        });
        session
            .ask("initialize", json!({"capabilities": capabilities}))
            .expect("the session starts");
        session
    }

    /// The messages the server sent, its diagnostics taken note of.
    fn sent(&mut self) -> Vec<Value> {
        let output = std::mem::take(&mut self.server.output);
        let mut input = output.as_slice();
        let mut messages = Vec::new();
        while let Incoming::Body(body) = wire::read(&mut input).expect("a message") {
            let message: Value = serde_json::from_slice(&body).expect("JSON");
            if message["method"] == "textDocument/publishDiagnostics" {
                let params = &message["params"];
                let uri = params["uri"].as_str().expect("a URI").to_string();
                self.shown.insert(uri, params.clone());
            }
            messages.push(message);
        }
        messages
    }

    fn handle(&mut self, message: &Value) {
        let body = serde_json::to_vec(message).expect("JSON");
        self.server.handle(&body).expect("the output takes it");
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.handle(&json!({"jsonrpc": "2.0", "method": method, "params": params}));
        self.sent();
    }

    fn ask(&mut self, method: &str, params: Value) -> Result<Value, Value> {
        self.id += 1;
        let id = self.id;
        self.handle(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}));
        let mut answers: Vec<_> = self
            .sent()
            .into_iter()
            .filter(|message| message["id"] == id)
            .collect();
        assert_eq!(answers.len(), 1, "{method}: {answers:?}");
        let mut answer = answers.remove(0);
        match answer.get("error") {
            Some(error) => Err(error.clone()),
            None => Ok(answer["result"].take()),
        }
    }

    fn open(&mut self, uri: &str, version: i64, text: &str) {
        let document = json!({"uri": uri, "languageId": "scxml", "version": version, "text": text});
        self.notify("textDocument/didOpen", json!({"textDocument": document}));
    }

    fn rest(&mut self) {
        self.server.publish().expect("the output takes it");
        self.sent();
    }
}

/// The position of a byte offset, counted from the start of the text.
fn place_of(text: &str, offset: usize) -> Value {
    let (mut line, mut character) = (0, 0);
    let mut before = '\0';
    for c in text[..offset].chars() {
        if c == '\n' && before == '\r' {
            // The second half of a line end.
        } else if matches!(c, '\n' | '\r') {
            (line, character) = (line + 1, 0);
        } else {
            character += c.len_utf16();
        }
        before = c;
    }
    json!({"line": line, "character": character})
}

/// Every border of a character of `text` by its position. That between the
/// two halves of a line end is the end of the line.
fn borders(text: &str) -> BTreeMap<(u64, u64), usize> {
    let mut borders = BTreeMap::new();
    let (mut line, mut character) = (0, 0);
    let mut chars = text.char_indices().peekable();
    while let Some((at, c)) = chars.next() {
        borders.entry((line, character)).or_insert(at);
        match c {
            '\r' if chars.peek().is_some_and(|(_, next)| *next == '\n') => {}
            '\n' | '\r' => (line, character) = (line + 1, 0),
            _ => character += c.len_utf16() as u64,
        }
    }
    borders.entry((line, character)).or_insert(text.len());
    borders
}

fn offset_of(borders: &BTreeMap<(u64, u64), usize>, at: &Value) -> Option<usize> {
    let number = |name: &str| at[name].as_u64();
    borders
        .get(&(number("line")?, number("character")?))
        .copied()
}

/// Whether the range `inner` lies in `outer`.
fn is_inside(inner: &Value, outer: &Value) -> bool {
    let place = |at: &Value| (at["line"].as_u64(), at["character"].as_u64());
    place(&outer["start"]) <= place(&inner["start"]) && place(&inner["end"]) <= place(&outer["end"])
}

/// Every range in an answer is one of the text.
fn ranges_in_text(text: &str, answer: &Value) -> Result<(), TestCaseError> {
    let borders = borders(text);
    let mut open = vec![answer];
    while let Some(value) = open.pop() {
        match value {
            Value::Object(fields) => {
                if let (Some(start), Some(end)) = (fields.get("start"), fields.get("end")) {
                    let (from, to) = (offset_of(&borders, start), offset_of(&borders, end));
                    prop_assert!(from.is_some() && to.is_some() && from <= to, "{value}");
                }
                // An editor drops an outline whose name is not inside its
                // state, and shows a state below the one it stands in.
                if let Some(name) = fields.get("selectionRange") {
                    prop_assert!(is_inside(name, &fields["range"]), "{value}");
                    for below in fields
                        .get("children")
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                    {
                        prop_assert!(is_inside(&below["range"], &fields["range"]), "{value}");
                    }
                }
                open.extend(fields.values());
            }
            Value::Array(list) => open.extend(list),
            _ => {}
        }
    }
    Ok(())
}

/// The text after the edits of a rename, none of which overlap.
fn edited(text: &str, edits: &Value) -> String {
    let borders = borders(text);
    let edits = edits.as_array().expect("a list of edits");
    let mut edits: Vec<_> = edits
        .iter()
        .map(|edit| {
            let place = |end: &str| offset_of(&borders, &edit["range"][end]).expect("a border");
            let new = edit["newText"].as_str().expect("a text");
            (place("start"), place("end"), new)
        })
        .collect();
    edits.sort_unstable();
    let (mut out, mut from) = (String::new(), 0);
    for (start, end, new) in edits {
        assert!(from <= start, "two edits overlap");
        out.push_str(&text[from..start]);
        out.push_str(new);
        from = end;
    }
    out + &text[from..]
}

/// The chart of a text that reads, its states written without an id with an
/// empty one: that the reader makes for them depends on the ids written.
fn read(text: &str) -> Option<Statechart> {
    let ParsedXml {
        mut chart, spans, ..
    } = parse_xml_with(text, &XmlOptions::default()).ok()?;
    let mut open: Vec<&mut State> = chart.states.iter_mut().rev().collect();
    let mut at = 0;
    while let Some(state) = open.pop() {
        if spans.state_name(StateId::new(at)).is_none() {
            state.id = "".into();
        }
        at += 1;
        open.extend(state.children.iter_mut().rev());
    }
    Some(chart)
}

/// `chart` with the state `old` named `new` wherever it is named, and its
/// event descriptors a space apart.
fn renamed(mut chart: Statechart, old: &str, new: &str) -> Statechart {
    let id = |id: &mut _| {
        if *id == old {
            *id = new.into();
        }
    };
    chart.initial.iter_mut().for_each(id);
    let mut open: Vec<&mut State> = chart.states.iter_mut().collect();
    while let Some(state) = open.pop() {
        id(&mut state.id);
        state.initial.iter_mut().for_each(id);
        for transition in &mut state.transitions {
            transition.targets.iter_mut().for_each(id);
            if let Some(event) = &mut transition.event {
                let words = event.split_whitespace().map(|word| {
                    let own = word.strip_prefix("done.state.").and_then(|rest| {
                        let after = rest.strip_prefix(old)?;
                        matches!(after, "" | "." | ".*").then_some(after)
                    });
                    own.map_or_else(
                        || word.to_string(),
                        |after| format!("done.state.{new}{after}"),
                    )
                });
                *event = words.collect::<Vec<_>>().join(" ").into();
            }
        }
        open.extend(&mut state.children);
    }
    chart
}

/// A rename that is answered gives the chart that has the new id wherever it
/// had the old one, and nothing else is another.
fn renames_the_state(text: &str, after: &str, old: &str, new: &str) -> Result<(), TestCaseError> {
    let (Some(before), Some(chart)) = (read(text), read(after)) else {
        return Ok(());
    };
    prop_assert_eq!(renamed(chart, "\0", ""), renamed(before, old, new));
    Ok(())
}

/// Every request at the place, of the document `uri` with the text `text`.
fn requests(uri: &str, text: &str, offset: usize) -> Vec<(&'static str, Value)> {
    let place = place_of(text, offset);
    let params = json!({
        "textDocument": {"uri": uri},
        "position": place,
        "context": {"includeDeclaration": true},
        "newName": "n",
    });
    let each = REQUESTS.iter().chain(&["textDocument/rename"]);
    each.map(|method| (*method, params.clone())).collect()
}

fn border(text: &str, at: &Index) -> usize {
    let mut offset = at.index(text.len() + 1);
    while !text.is_char_boundary(offset) {
        offset -= 1;
    }
    offset
}

fn runs(steps: &[Step], places: &[Index]) -> Result<(), TestCaseError> {
    let mut session = Session::new();
    let mut texts: BTreeMap<&str, (i64, String)> = BTreeMap::new();
    let mut version = 0;
    for step in steps {
        version += 1;
        match step {
            Step::Open(at, text) => {
                session.open(URIS[*at], version, text);
                texts.insert(URIS[*at], (version, text.clone()));
            }
            Step::Change(at, new) => {
                let uri = URIS[*at];
                let changes: Vec<_> = new.iter().map(|text| json!({"text": text})).collect();
                let of = json!({"uri": uri, "version": version});
                let params = json!({"textDocument": of, "contentChanges": changes});
                session.notify("textDocument/didChange", params);
                if let Some((known, text)) = texts.get_mut(uri) {
                    *known = version;
                    if let Some(new) = new.last() {
                        text.clone_from(new);
                    }
                }
            }
            Step::ChangePart(at) => {
                let start = json!({"line": 0, "character": 0});
                let change = json!({"range": {"start": start, "end": start}, "text": "x"});
                let of = json!({"uri": URIS[*at], "version": version});
                let params = json!({"textDocument": of, "contentChanges": [change]});
                session.notify("textDocument/didChange", params);
            }
            Step::Close(at) => {
                let of = json!({"uri": URIS[*at]});
                session.notify("textDocument/didClose", json!({"textDocument": of}));
                texts.remove(URIS[*at]);
            }
            Step::Rename(at, place, name, applied) => {
                let uri = URIS[*at];
                let text = texts.get(uri).map(|(_, text)| text.clone());
                // At one of the places that name a state, when there is one.
                let known = crate::document::Document::new(text.clone().unwrap_or_default());
                let named = known.mentions();
                let text = text.as_deref().unwrap_or_default();
                let offset = if named.is_empty() {
                    border(text, place)
                } else {
                    named[place.index(named.len())].range.start
                };
                let mut params = requests(uri, text, offset).pop().expect("a rename").1;
                let old = session.ask("textDocument/prepareRename", params.clone());
                params["newName"] = (*name).into();
                let answer = session.ask("textDocument/rename", params);
                let Ok(answer) = answer else { continue };
                ranges_in_text(text, &answer)?;
                let after = edited(text, &answer["changes"][uri]);
                let old = old.expect("a state to rename");
                let old = old["placeholder"].as_str().expect("the id");
                renames_the_state(text, &after, old, name)?;
                if *applied {
                    let of = json!({"uri": uri, "version": version});
                    let changes = json!([{"text": after}]);
                    let params = json!({"textDocument": of, "contentChanges": changes});
                    session.notify("textDocument/didChange", params);
                    texts.insert(uri, (version, after));
                }
            }
            Step::Ask(at, method, place) => {
                let uri = URIS[*at];
                let text = texts.get(uri).map(|(_, text)| text.as_str());
                let written = text.unwrap_or_default();
                let mut asked = requests(uri, written, border(written, place));
                asked.retain(|(name, _)| name == method);
                let (method, params) = asked.pop().expect("a request");
                let answer = session.ask(method, params);
                prop_assert_eq!(answer.is_ok(), text.is_some(), "{} {:?}", method, answer);
                if let Ok(answer) = answer {
                    ranges_in_text(written, &answer)?;
                }
            }
            Step::Rest => session.rest(),
        }
    }
    session.rest();
    let mut fresh = Session::new();
    for (uri, (version, text)) in &texts {
        fresh.open(uri, *version, text);
    }
    fresh.rest();
    for uri in URIS {
        let shown = session.shown.get(uri);
        match texts.get(uri) {
            Some((_, text)) => {
                let shown = shown.expect("its diagnostics are sent");
                prop_assert_eq!(Some(shown), fresh.shown.get(uri));
                ranges_in_text(text, shown)?;
                for place in places {
                    for (method, params) in requests(uri, text, border(text, place)) {
                        let answer = session.ask(method, params.clone());
                        let asked = json!({"start": params["position"], "end": params["position"]});
                        prop_assert_eq!(&answer, &fresh.ask(method, params), "{}", method);
                        if let Ok(answer) = answer {
                            let about = answer.get("range");
                            prop_assert!(
                                about.is_none_or(|about| is_inside(&asked, about)),
                                "{method} {answer}"
                            );
                            ranges_in_text(text, &answer)?;
                        }
                    }
                }
            }
            // Those of a closed document are taken back.
            None => {
                let left = shown.map(|shown| &shown["diagnostics"]);
                prop_assert!(left.is_none_or(|left| *left == json!([])), "{left:?}");
            }
        }
    }
    Ok(())
}

/// `value` with `new` in place of one of its parts, or of itself.
fn with_another(mut value: Value, at: &Index, new: Value) -> Value {
    fn parts(value: &Value, at: &str, all: &mut Vec<String>) {
        all.push(at.to_string());
        match value {
            Value::Object(fields) => {
                for (name, part) in fields {
                    parts(part, &format!("{at}/{name}"), all);
                }
            }
            Value::Array(list) => {
                for (index, part) in list.iter().enumerate() {
                    parts(part, &format!("{at}/{index}"), all);
                }
            }
            _ => {}
        }
    }
    let mut all = Vec::new();
    parts(&value, "", &mut all);
    if let Some(part) = value.pointer_mut(&all[at.index(all.len())]) {
        *part = new;
    }
    value
}

/// What stands where a client is to write something else.
fn arb_wrong() -> impl Strategy<Value = Value> {
    prop_oneof![
        select(vec![
            json!(null),
            json!(true),
            json!(-1),
            json!(0.5),
            json!(u64::MAX),
            json!([]),
            json!({}),
            json!([[]]),
            json!("é"),
            json!(""),
            json!({"line": u64::MAX, "character": u64::MAX}),
            json!({"line": 0, "character": u64::MAX}),
        ]),
        select(&URIS[..]).prop_map(Value::from),
    ]
}

/// The elements of the vocabulary the generator writes. An editor's typing
/// error makes another one of a name, which is no element to offer.
const ELEMENTS: &[&str] = &[
    "scxml",
    "state",
    "parallel",
    "final",
    "history",
    "initial",
    "transition",
    "onentry",
    "onexit",
    "datamodel",
    "data",
    "donedata",
    "content",
    "invoke",
    "finalize",
    "raise",
    "send",
    "assign",
    "log",
    "cancel",
    "script",
    "if",
    "elseif",
    "else",
    "foreach",
];

/// The places of the names of elements and of attributes without a prefix in
/// a text that reads, those of inline content and foreign elements left out.
fn names(text: &str) -> Vec<(usize, &str)> {
    let mut names = Vec::new();
    let mut at = 0;
    while let Some(start) = text[at..].find('<').map(|found| at + found) {
        let rest = &text[start..];
        let past = |close: &str| start + rest.find(close).expect("it ends") + close.len();
        at = if rest.starts_with("<!--") {
            past("-->")
        } else if rest.starts_with("<![CDATA[") {
            past("]]>")
        } else if rest.starts_with("<?") {
            past("?>")
        } else if rest.starts_with("<!") {
            past(">")
        } else if rest.starts_with("<content") || rest.starts_with("<p:q") {
            let end = if rest.starts_with("<p") {
                "</p:q>"
            } else {
                "</content>"
            };
            // What stands after an element without content is passed over.
            rest.find(end).map_or(text.len(), |found| start + found)
        } else {
            let mut quote = None;
            let mut before = '<';
            let mut from = start + 1;
            let mut end = text.len();
            let first = names.len();
            for (offset, c) in rest.char_indices().skip(1) {
                let place = start + offset;
                // A character beyond ASCII, such as 😀, can stand in a name.
                let in_name = |c: char| {
                    c.is_ascii_alphanumeric() || matches!(c, ':' | '_' | '-' | '.') || !c.is_ascii()
                };
                let (word, was_word) = (in_name(c), in_name(before));
                if quote.is_none() && word && !was_word {
                    from = place;
                }
                if quote.is_none() && !word && was_word {
                    names.push((from, &text[from..place]));
                }
                match quote {
                    Some(open) if open == c => quote = None,
                    None if matches!(c, '"' | '\'') => quote = Some(c),
                    None if c == '>' => {
                        end = place + 1;
                        break;
                    }
                    _ => {}
                }
                before = c;
            }
            // A tag's own name is its first one.
            if names
                .get(first)
                .is_some_and(|(_, name)| !ELEMENTS.contains(name))
            {
                names.truncate(first);
            }
            end
        };
    }
    names
}

/// In a document without an error, what stands at a place is among what the
/// server offers there.
fn offers_what_stands(text: &str) -> Result<usize, TestCaseError> {
    let found = scxml::diagnose(text, &XmlOptions::default());
    if !found.complete || !found.errors.is_empty() {
        return Ok(0);
    }
    let mut asked = 0;
    let offered = |at: usize, name: &str| {
        let offer = complete::offer(text, at);
        offer.is_some_and(|offer| {
            text[offer.word] == *name && offer.entries.iter().any(|entry| entry == name)
        })
    };
    for (at, name) in names(text) {
        // A declaration of a namespace is offered for the root alone.
        if name != "xmlns" && !name.contains(':') && !text[..at].ends_with("</") {
            asked += 1;
            prop_assert!(
                offered(at, name),
                "{name} at {at}: {:?}",
                complete::offer(text, at)
            );
        }
    }
    // The server reads an id and a list as they are written, without the
    // references, and bars a name that the list holds a second time.
    let unread = |at: usize, id: &str| {
        let quotes = |c| c == '"' || c == '\'';
        let start = text[..at].rfind(quotes).map_or(0, |quote| quote + 1);
        let end = text[at..].find(quotes).map_or(text.len(), |len| at + len);
        let same = text[start..end]
            .split_whitespace()
            .filter(|word| *word == id);
        text[start..end].contains('&') || same.count() > 1
    };
    let written = |id: &str| {
        let state = found
            .spans
            .state_id(id)
            .and_then(|state| found.spans.state_name(state));
        state.is_some_and(|name| text[name.range()] == *id && !unread(name.offset, id))
    };
    for reference in found.spans.references() {
        if text[reference.span.range()] == *reference.id
            && written(reference.id)
            && !unread(reference.span.offset, reference.id)
        {
            asked += 1;
            let at = reference.span.offset;
            prop_assert!(
                offered(at, reference.id),
                "{reference:?}: {:?}",
                complete::offer(text, at)
            );
        }
    }
    Ok(asked)
}

proptest! {
    #[test]
    fn a_session_answers_as_a_new_server_does_on_the_last_texts(
        steps in prop::collection::vec(step(), 1..12),
        places in prop::collection::vec(any::<Index>(), 1..6),
    ) {
        runs(&steps, &places)?;
    }

    /// A message with a part of another kind than it is to have gets the one
    /// answer a request is due, and the session goes on.
    #[test]
    fn a_message_of_the_wrong_shape_does_not_end_the_session(
        text in arb_near_xml(1),
        wrong in prop::collection::vec((0..13usize, any::<Index>(), any::<Index>(), arb_wrong()), 1..12),
    ) {
        let uri = URIS[0];
        let mut session = Session::new();
        session.open(uri, 1, &text);
        for (which, place, part, new) in wrong {
            let mut all = requests(uri, &text, border(&text, &place));
            all.extend(["initialize", "x", "exit"].map(|method| (method, json!({"capabilities": {}}))));
            if let Some((method, params)) = all.get(which) {
                // The answer is the only one, which `ask` sees to.
                let _ = session.ask(method, with_another(params.clone(), &part, new));
                continue;
            }
            let of = json!({"uri": uri, "version": 2, "text": text});
            let params = json!({"textDocument": of, "contentChanges": [{"text": text}]});
            let methods = ["textDocument/didOpen", "textDocument/didChange", "textDocument/didClose"];
            session.notify(methods[which % 3], with_another(params, &part, new));
            session.rest();
        }
        session.open(uri, 3, &text);
        session.rest();
        let mut fresh = Session::new();
        fresh.open(uri, 3, &text);
        fresh.rest();
        prop_assert_eq!(session.shown.get(uri), fresh.shown.get(uri));
    }

    /// A position between characters converts there and back; any other is
    /// the last one before it on its line, or the end of the text.
    #[test]
    fn positions_convert_there_and_back(
        text in arb_near_xml(4),
        others in prop::collection::vec((0u64..60, prop_oneof![0u64..300, any::<u64>()]), 8),
    ) {
        let borders = borders(&text);
        let counted = Text::new(text);
        let position = |(line, character): (u64, u64)| Position {
            line: line as usize,
            character: character as usize,
        };
        for (at, offset) in &borders {
            prop_assert_eq!(counted.offset(position(*at)), *offset);
            prop_assert_eq!(counted.position(*offset), position(*at));
        }
        let last = borders.keys().next_back().map_or(0, |(line, _)| *line);
        for at in others {
            let before = borders.range(..=at).next_back().map(|(_, offset)| *offset);
            let expected = if at.0 > last { Some(counted.as_str().len()) } else { before };
            prop_assert_eq!(Some(counted.offset(position(at))), expected);
        }
    }

    #[test]
    fn what_stands_in_a_document_without_an_error_is_offered_there(
        text in prop_oneof![arb_near_xml(1), arb_damaged("..")],
    ) {
        offers_what_stands(&text)?;
    }
}
