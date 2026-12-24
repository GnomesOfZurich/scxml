//! The session: the order the protocol asks for, the open documents, and
//! the answer to each message.

use crate::complete::{self, What};
use crate::document::{Document, Entry, Finding, kind, shown};
use crate::protocol::{
    ERROR, EVENT, Failure, INVALID_PARAMS, INVALID_REQUEST, KEYWORD, METHOD_NOT_FOUND, PARSE_ERROR,
    PROPERTY, REFERENCE, SERVER_NOT_INITIALIZED, WARNING, position_of, range, text_at,
};
use crate::wire;
use scxml::model::{State, StateKind};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use std::io::{self, Write};
use std::process::ExitCode;

/// What the server does after a message.
pub enum Flow {
    Continue,
    Exit(ExitCode),
}

/// Where the session stands.
#[derive(PartialEq, Eq)]
enum Phase {
    /// Before `initialize`.
    New,
    Running,
    /// After `shutdown`.
    Ended,
}

/// What the client takes beyond what every client does.
#[derive(Default)]
struct Client {
    nested_symbols: bool,
    versioned_edits: bool,
}

/// A document the client has opened.
struct Open {
    version: Value,
    document: Document,
    /// Whether its diagnostics are still to be sent.
    unpublished: bool,
}

/// The newest text of a document that is not read yet.
struct Waiting {
    version: Value,
    text: String,
}

pub struct Server<W> {
    output: W,
    phase: Phase,
    client: Client,
    /// By URI, which the server compares and never opens.
    open: BTreeMap<String, Open>,
    waiting: BTreeMap<String, Waiting>,
}

impl<W: Write> Server<W> {
    pub fn new(output: W) -> Self {
        Self {
            output,
            phase: Phase::New,
            client: Client::default(),
            open: BTreeMap::new(),
            waiting: BTreeMap::new(),
        }
    }

    /// Handles the message `body`. An error is one of the output.
    pub fn handle(&mut self, body: &[u8]) -> io::Result<Flow> {
        let mut message: Value = match wire::parse(body) {
            Ok(message) => message,
            Err(error) => {
                let failure = Failure::new(PARSE_ERROR, error.to_string());
                self.respond(Value::Null, Err(failure))?;
                return Ok(Flow::Continue);
            }
        };
        let id = message.get("id").cloned();
        let params = message
            .get_mut("params")
            .map(Value::take)
            .unwrap_or_default();
        let method = message.get("method").and_then(Value::as_str);
        match (method, id) {
            (Some("exit"), None) => {
                return Ok(Flow::Exit(if self.phase == Phase::Ended {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::FAILURE
                }));
            }
            (Some(method), None) => {
                if self.phase == Phase::Running {
                    self.notified(method, params)?;
                }
            }
            (Some(method), Some(id @ (Value::Number(_) | Value::String(_)))) => {
                let answer = self.answer(method, &params);
                self.respond(id, answer)?;
            }
            // The server asks the client nothing, so a response is a stray.
            (None, Some(_)) if message.get("result").or(message.get("error")).is_some() => {}
            _ => {
                let failure = Failure::new(INVALID_REQUEST, "no request and no notification");
                self.respond(Value::Null, Err(failure))?;
            }
        }
        Ok(Flow::Continue)
    }

    /// Says that a message over the bound was skipped.
    pub fn skipped(&mut self, length: u64) -> io::Result<()> {
        let message = format!(
            "scxml-lsp skipped a message of {length} bytes: it reads messages of at most {} bytes. A document in it is not diagnosed.",
            wire::MAX_BODY
        );
        self.notify(
            "window/showMessage",
            json!({"type": ERROR, "message": message}),
        )
    }

    /// Reads the texts that wait and sends the diagnostics not sent yet.
    pub fn publish(&mut self) -> io::Result<()> {
        for uri in self.waiting.keys().cloned().collect::<Vec<_>>() {
            self.read(&uri);
        }
        let mut messages = Vec::new();
        for (uri, open) in self.open.iter_mut().filter(|(_, open)| open.unpublished) {
            open.unpublished = false;
            let states = open.document.states();
            let found = open.document.findings();
            let list: Vec<_> = found
                .iter()
                .map(|one| diagnostic(open, &states, one))
                .collect();
            messages.push(json!({"uri": uri, "version": open.version, "diagnostics": list}));
        }
        for params in messages {
            self.notify("textDocument/publishDiagnostics", params)?;
        }
        Ok(())
    }

    /// Reads the newest text of the document `uri`, if it is not read yet.
    fn read(&mut self, uri: &str) {
        if let Some(Waiting { version, text }) = self.waiting.remove(uri) {
            let open = Open {
                version,
                document: Document::new(text),
                unpublished: true,
            };
            self.open.insert(uri.to_string(), open);
        }
    }

    fn notified(&mut self, method: &str, params: Value) -> io::Result<()> {
        match method {
            "textDocument/didOpen" | "textDocument/didChange" => {
                if let Err(failure) = self.take_text(method, params) {
                    let message = format!("{method}: {}", failure.message);
                    self.notify(
                        "window/logMessage",
                        json!({"type": ERROR, "message": message}),
                    )?;
                }
            }
            "textDocument/didClose" => {
                if let Ok(uri) = text_at(&params, "/textDocument/uri") {
                    self.waiting.remove(uri);
                    self.open.remove(uri);
                    let none = json!({"uri": uri, "diagnostics": []});
                    self.notify("textDocument/publishDiagnostics", none)?;
                }
            }
            // The others say nothing the server acts on.
            _ => {}
        }
        Ok(())
    }

    /// Takes the text of an opened or changed document. The server asks for
    /// the whole text with each change, so the last change is the text.
    fn take_text(&mut self, method: &str, mut params: Value) -> Result<(), Failure> {
        let uri = text_at(&params, "/textDocument/uri")?.to_string();
        let version = params.pointer("/textDocument/version").cloned();
        let text = if method == "textDocument/didOpen" {
            params.pointer_mut("/textDocument/text")
        } else {
            if !self.open.contains_key(&uri) && !self.waiting.contains_key(&uri) {
                return Err(not_open(&uri));
            }
            let changes = params
                .get_mut("contentChanges")
                .and_then(Value::as_array_mut);
            if changes.as_ref().is_some_and(|changes| changes.is_empty()) {
                self.take_version(&uri, version.unwrap_or_default());
                return Ok(());
            }
            let last = changes.and_then(|changes| changes.last_mut());
            last.filter(|change| change.get("range").is_none())
                .and_then(|change| change.get_mut("text"))
        };
        let Some(Value::String(text)) = text.map(Value::take) else {
            return Err(Failure::new(
                INVALID_PARAMS,
                "no whole text, which the server asks for; the document stays as it was",
            ));
        };
        let version = version.unwrap_or_default();
        self.waiting.insert(uri, Waiting { version, text });
        Ok(())
    }

    /// Takes a change that changes nothing: the text is that of `version`.
    fn take_version(&mut self, uri: &str, version: Value) {
        if let Some(waiting) = self.waiting.get_mut(uri) {
            waiting.version = version;
        } else if let Some(open) = self.open.get_mut(uri) {
            open.version = version;
            open.unpublished = true;
        }
    }

    fn answer(&mut self, method: &str, params: &Value) -> Result<Value, Failure> {
        match (&self.phase, method) {
            (Phase::New, "initialize") => {
                self.phase = Phase::Running;
                let can =
                    |pointer: &str| params.pointer(pointer).and_then(Value::as_bool) == Some(true);
                self.client = Client {
                    nested_symbols: can(
                        "/capabilities/textDocument/documentSymbol/hierarchicalDocumentSymbolSupport",
                    ),
                    versioned_edits: can("/capabilities/workspace/workspaceEdit/documentChanges"),
                };
                return Ok(capabilities());
            }
            (Phase::New, _) => {
                return Err(Failure::new(SERVER_NOT_INITIALIZED, "no initialize yet"));
            }
            (Phase::Ended, _) => {
                return Err(Failure::new(INVALID_REQUEST, "the session is shut down"));
            }
            (Phase::Running, "initialize") => {
                return Err(Failure::new(INVALID_REQUEST, "initialize a second time"));
            }
            (Phase::Running, "shutdown") => {
                self.phase = Phase::Ended;
                return Ok(Value::Null);
            }
            (Phase::Running, _) => {}
        }
        let respond = match method {
            "textDocument/completion" => completion,
            "textDocument/definition" => definition,
            "textDocument/references" => references,
            "textDocument/documentSymbol" => symbols,
            "textDocument/hover" => hover,
            "textDocument/prepareRename" => prepare_rename,
            "textDocument/rename" => return self.rename(params),
            _ => {
                let message = format!("no method {}", shown(method));
                return Err(Failure::new(METHOD_NOT_FOUND, message));
            }
        };
        let uri = self.document_of(params)?;
        let open = self.open.get(&uri).ok_or_else(|| not_open(&uri))?;
        respond(&self.client, &uri, open, params)
    }

    /// The URI of the document a request is about, its newest text read.
    fn document_of(&mut self, params: &Value) -> Result<String, Failure> {
        let uri = text_at(params, "/textDocument/uri")?.to_string();
        self.read(&uri);
        Ok(uri)
    }

    fn rename(&mut self, params: &Value) -> Result<Value, Failure> {
        let uri = self.document_of(params)?;
        let open = self.open.get(&uri).ok_or_else(|| not_open(&uri))?;
        let new = text_at(params, "/newName")?;
        let document = &open.document;
        let offset = document.text.offset(position_of(params)?);
        let mention = document
            .mention_at(offset)
            .ok_or_else(|| Failure::refused("no id of a state stands here"))?;
        let rename = document.rename(&mention.id, new)?;
        let edits: Vec<_> = rename
            .edits
            .into_iter()
            .map(|(bytes, text)| json!({"range": range(&document.text, bytes), "newText": text}))
            .collect();
        let edit = if self.client.versioned_edits {
            let of = json!({"uri": uri, "version": open.version});
            json!({"documentChanges": [{"textDocument": of, "edits": edits}]})
        } else {
            json!({"changes": {uri: edits}})
        };
        if !rename.unread.is_empty() {
            let lines: Vec<_> = rename
                .unread
                .iter()
                .take(10)
                .map(usize::to_string)
                .collect();
            let more = if rename.unread.len() > 10 {
                " and more"
            } else {
                ""
            };
            let message = format!(
                "The state '{}' is still named in line {}{more}, in the predicate In() or in an event of its completion that no transition takes. The server does not change these; change them by hand.",
                shown(&mention.id),
                lines.join(", ")
            );
            let params = json!({"type": WARNING, "message": message});
            self.notify("window/showMessage", params)
                .map_err(|error| Failure::refused(error.to_string()))?;
        }
        Ok(edit)
    }

    fn notify(&mut self, method: &str, params: Value) -> io::Result<()> {
        let message = json!({"jsonrpc": "2.0", "method": method, "params": params});
        wire::write(&mut self.output, &message)
    }

    fn respond(&mut self, id: Value, answer: Result<Value, Failure>) -> io::Result<()> {
        let message = match answer {
            Ok(result) => json!({"jsonrpc": "2.0", "id": id, "result": result}),
            Err(Failure { code, message }) => {
                json!({"jsonrpc": "2.0", "id": id, "error": {"code": code, "message": message}})
            }
        };
        wire::write(&mut self.output, &message)
    }
}

fn not_open(uri: &str) -> Failure {
    Failure::new(
        INVALID_PARAMS,
        format!("no document {} is open", shown(uri)),
    )
}

fn capabilities() -> Value {
    json!({
        "capabilities": {
            "positionEncoding": "utf-16",
            // 1: the whole text with each change.
            "textDocumentSync": {"openClose": true, "change": 1},
            "completionProvider": {"triggerCharacters": ["<", "/", " ", "\"", "'"]},
            "definitionProvider": true,
            "referencesProvider": true,
            "documentSymbolProvider": true,
            "hoverProvider": true,
            "renameProvider": {"prepareProvider": true},
        },
        "serverInfo": {"name": "scxml-lsp", "version": env!("CARGO_PKG_VERSION")},
    })
}

/// A diagnostic, whose `data` names the innermost state around it, as the
/// outline names it.
fn diagnostic(open: &Open, states: &[Entry<'_>], found: &Finding) -> Value {
    let state = found.state.and_then(|state| states.get(state));
    json!({
        "range": range(&open.document.text, found.range.clone()),
        "severity": found.severity,
        "code": found.code,
        "source": "scxml",
        "message": found.message,
        "data": {"state": state.map(symbol_name)},
    })
}

/// What can be written at the position. Each entry takes the place of the
/// whole word there.
fn completion(_: &Client, _: &str, open: &Open, params: &Value) -> Result<Value, Failure> {
    let text = &open.document.text;
    let offset = text.offset(position_of(params)?);
    let Some(offer) = complete::offer(text.as_str(), offset) else {
        return Ok(json!({"isIncomplete": false, "items": []}));
    };
    let kind = match offer.what {
        What::State => REFERENCE,
        What::Event => EVENT,
        What::Element => KEYWORD,
        What::Attribute => PROPERTY,
    };
    let range = range(text, offer.word);
    let items: Vec<_> = offer
        .entries
        .into_iter()
        .map(|entry| {
            let edit = json!({"range": range, "newText": entry});
            json!({"label": entry, "kind": kind, "textEdit": edit})
        })
        .collect();
    Ok(json!({"isIncomplete": offer.cut, "items": items}))
}

/// The states whose id the position names, every one of a repeated id.
fn definition(_: &Client, uri: &str, open: &Open, params: &Value) -> Result<Value, Failure> {
    mentioned(uri, open, params, |defines| defines)
}

/// The places that name the state the position names.
fn references(_: &Client, uri: &str, open: &Open, params: &Value) -> Result<Value, Failure> {
    let declared = params.pointer("/context/includeDeclaration");
    let declared = declared.and_then(Value::as_bool) == Some(true);
    mentioned(uri, open, params, |defines| declared || !defines)
}

/// The places that write the id at the position, of those `wanted` takes.
fn mentioned(
    uri: &str,
    open: &Open,
    params: &Value,
    wanted: impl Fn(bool) -> bool,
) -> Result<Value, Failure> {
    let document = &open.document;
    let offset = document.text.offset(position_of(params)?);
    let Some(at) = document.mention_at(offset) else {
        return Ok(Value::Null);
    };
    let found = document.mentions().into_iter();
    Ok(found
        .filter(|mention| mention.id == at.id && wanted(mention.defines))
        .map(|mention| json!({"uri": uri, "range": range(&document.text, mention.range)}))
        .collect())
}

fn hover(_: &Client, _: &str, open: &Open, params: &Value) -> Result<Value, Failure> {
    let document = &open.document;
    let offset = document.text.offset(position_of(params)?);
    Ok(document.describe(offset).map_or(Value::Null, |(at, text)| {
        // Plain text: a document's words are not to be read as Markdown,
        // where they could be a link or a picture to fetch.
        json!({
            "contents": {"kind": "plaintext", "value": text},
            "range": range(&document.text, at),
        })
    }))
}

fn prepare_rename(_: &Client, _: &str, open: &Open, params: &Value) -> Result<Value, Failure> {
    let document = &open.document;
    let offset = document.text.offset(position_of(params)?);
    Ok(document.mention_at(offset).map_or(
        Value::Null,
        |mention| json!({"range": range(&document.text, mention.range), "placeholder": mention.id}),
    ))
}

/// The outline: the states, nested as in the chart, or in one list for a
/// client that takes no nested one.
fn symbols(client: &Client, uri: &str, open: &Open, _: &Value) -> Result<Value, Failure> {
    let document = &open.document;
    let states = document.states();
    let ranges = |index| {
        let (element, name) = document.state_ranges(index)?;
        let text = &document.text;
        Some((range(text, element), range(text, name)))
    };
    if !client.nested_symbols {
        let list = states.iter().enumerate().filter_map(|(index, entry)| {
            let (element, _) = ranges(index)?;
            let mut symbol = json!({
                "name": symbol_name(entry),
                "kind": symbol_kind(entry.state),
                "location": {"uri": uri, "range": element},
            });
            // A state at the top has none: the protocol takes no null here.
            if let Some(holder) = entry.parent.and_then(|parent| states.get(parent)) {
                symbol["containerName"] = symbol_name(holder).into();
            }
            Some(symbol)
        });
        return Ok(list.collect());
    }
    // From the last state to the first, so that each one's children are made
    // when it is.
    let mut children: Vec<Vec<Value>> = vec![Vec::new(); states.len()];
    let mut top = Vec::new();
    let tallies = document.tallies(&states);
    for (index, entry) in states.iter().enumerate().rev() {
        let mut inside = children
            .get_mut(index)
            .map(std::mem::take)
            .unwrap_or_default();
        inside.reverse();
        let Some((element, name)) = ranges(index) else {
            continue;
        };
        let found = tallies.get(index).and_then(|tally| tally.text());
        let kind = kind(entry.state);
        let symbol = json!({
            "name": symbol_name(entry),
            "detail": found.map_or_else(|| kind.to_string(), |found| format!("{kind}: {found}")),
            "kind": symbol_kind(entry.state),
            "range": element,
            "selectionRange": name,
            "children": inside,
        });
        let holder = entry.parent.and_then(|parent| children.get_mut(parent));
        holder.unwrap_or(&mut top).push(symbol);
    }
    top.reverse();
    Ok(Value::Array(top))
}

/// The id of the state. A client may refuse an empty name.
fn symbol_name(entry: &Entry<'_>) -> String {
    if entry.state.id.trim().is_empty() {
        return "(no id)".to_string();
    }
    shown(&entry.state.id)
}

/// The symbol kinds of the protocol a client draws apart: class for a
/// compound state, struct for a parallel one, constant for a final one, key
/// for a history and enum member for the rest.
fn symbol_kind(state: &State) -> u8 {
    match state.kind {
        StateKind::Compound => 5,
        StateKind::Parallel => 23,
        StateKind::Final => 14,
        StateKind::History(_) => 20,
        StateKind::Atomic => 22,
    }
}

#[cfg(test)]
mod sessions;
