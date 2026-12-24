//! The server driven as an editor drives it: the built binary, over its
//! standard input and output, with protocol messages.

use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, Command, ExitStatus, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::time::Duration;

const URI: &str = "file:///charts/order.scxml";
const HEAD: &str = "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\"";
/// How long a message may take before a test calls it missing.
const PATIENCE: Duration = Duration::from_secs(60);

struct Editor {
    server: Child,
    input: Option<ChildStdin>,
    messages: Receiver<Value>,
    /// Notifications read while waiting for a response.
    kept: Vec<Value>,
    next_id: i64,
}

impl Editor {
    /// The server started, before `initialize`.
    fn start() -> Self {
        let mut server = Command::new(env!("CARGO_BIN_EXE_scxml-lsp"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("the server starts");
        let input = server.stdin.take();
        let mut output = BufReader::new(server.stdout.take().expect("an output"));
        let (sender, messages) = channel();
        std::thread::spawn(move || {
            while let Some(message) = read_message(&mut output) {
                if sender.send(message).is_err() {
                    break;
                }
            }
        });
        Self {
            server,
            input,
            messages,
            kept: Vec::new(),
            next_id: 0,
        }
    }

    /// The server after the handshake, for a client that takes `capabilities`.
    fn with_capabilities(capabilities: Value) -> Self {
        let mut editor = Self::start();
        let params = json!({"processId": null, "rootUri": null, "capabilities": capabilities});
        editor.request("initialize", params).expect("a result");
        editor.notify("initialized", json!({}));
        editor
    }

    fn new() -> Self {
        Self::with_capabilities(json!({
            "textDocument": {"documentSymbol": {"hierarchicalDocumentSymbolSupport": true}},
            "workspace": {"workspaceEdit": {"documentChanges": true}},
        }))
    }

    fn write(&mut self, bytes: &[u8]) {
        let input = self.input.as_mut().expect("the input is open");
        input.write_all(bytes).expect("the server reads");
        input.flush().expect("the server reads");
    }

    fn send(&mut self, message: &Value) {
        let body = message.to_string();
        self.write(format!("Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes());
    }

    fn notify(&mut self, method: &str, params: Value) {
        self.send(&json!({"jsonrpc": "2.0", "method": method, "params": params}));
    }

    fn receive(&self) -> Value {
        self.messages
            .recv_timeout(PATIENCE)
            .expect("a message of the server")
    }

    /// The result of a request, or its error.
    fn request(&mut self, method: &str, params: Value) -> Result<Value, Value> {
        self.next_id += 1;
        let id = self.next_id;
        self.send(&json!({"jsonrpc": "2.0", "id": id, "method": method, "params": params}));
        self.response(&json!(id))
    }

    fn response(&mut self, id: &Value) -> Result<Value, Value> {
        loop {
            let mut message = self.receive();
            if message.get("id") == Some(id) && message.get("method").is_none() {
                return match message.get("error") {
                    Some(error) => Err(error.clone()),
                    None => Ok(message["result"].take()),
                };
            }
            self.kept.push(message);
        }
    }

    /// The next notification `method`, those of other methods kept.
    fn notification(&mut self, method: &str) -> Value {
        let at = self.kept.iter().position(|kept| kept["method"] == method);
        if let Some(at) = at {
            return self.kept.remove(at)["params"].take();
        }
        loop {
            let mut message = self.receive();
            if message["method"] == method {
                return message["params"].take();
            }
            self.kept.push(message);
        }
    }

    /// The diagnostics published for `version` of the document at [`URI`].
    fn diagnostics(&mut self, version: i64) -> Vec<Value> {
        loop {
            let mut params = self.notification("textDocument/publishDiagnostics");
            assert_eq!(params["uri"], URI);
            if params["version"] == version {
                let Value::Array(list) = params["diagnostics"].take() else {
                    panic!("no list of diagnostics: {params}");
                };
                return list;
            }
        }
    }

    fn open(&mut self, text: &str) -> Vec<Value> {
        let document = json!({"uri": URI, "languageId": "scxml", "version": 1, "text": text});
        self.notify("textDocument/didOpen", json!({"textDocument": document}));
        self.diagnostics(1)
    }

    fn change(&mut self, version: i64, text: &str) {
        self.notify(
            "textDocument/didChange",
            json!({
                "textDocument": {"uri": URI, "version": version},
                "contentChanges": [{"text": text}],
            }),
        );
    }

    /// A request about the position `at` of the document at [`URI`].
    fn ask(&mut self, method: &str, at: &Value, more: Value) -> Result<Value, Value> {
        let mut params = json!({"textDocument": {"uri": URI}, "position": at});
        if let (Some(params), Value::Object(more)) = (params.as_object_mut(), more) {
            params.extend(more);
        }
        self.request(method, params)
    }

    /// Ends the session as the protocol asks and gives the exit status.
    fn stop(mut self) -> ExitStatus {
        assert_eq!(self.request("shutdown", Value::Null), Ok(Value::Null));
        self.notify("exit", Value::Null);
        self.server.wait().expect("the server ends")
    }
}

impl Drop for Editor {
    fn drop(&mut self) {
        // The input closed ends a server that a failed test left running.
        self.input = None;
        let ended = self.server.wait();
        assert!(std::thread::panicking() || ended.is_ok());
    }
}

fn read_message(output: &mut impl BufRead) -> Option<Value> {
    let mut length = 0;
    loop {
        let mut line = String::new();
        if output.read_line(&mut line).ok()? == 0 {
            return None;
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some(value) = line.strip_prefix("Content-Length: ") {
            length = value.parse().ok()?;
        }
    }
    let mut body = vec![0; length];
    output.read_exact(&mut body).ok()?;
    serde_json::from_slice(&body).ok()
}

/// The position of byte `offset` of `text`, counted the slow way.
fn position(text: &str, offset: usize) -> Value {
    let before = &text[..offset];
    let line = before.matches('\n').count();
    let start = before.rfind('\n').map_or(0, |at| at + 1);
    json!({"line": line, "character": before[start..].encode_utf16().count()})
}

/// `text` without its `«»` marks, and the range each pair marks.
fn unmark(text: &str) -> (String, Vec<Value>) {
    let text = text.replace("<scxml", HEAD);
    let (mut plain, mut opened, mut marks) = (String::new(), Vec::new(), Vec::new());
    for c in text.chars() {
        match c {
            '«' => {
                opened.push((plain.len(), marks.len()));
                marks.push((0, 0));
            }
            '»' => {
                let (start, at) = opened.pop().expect("an opened mark");
                marks[at] = (start, plain.len());
            }
            _ => plain.push(c),
        }
    }
    let ranges = marks
        .iter()
        .map(|(start, end)| json!({"start": position(&plain, *start), "end": position(&plain, *end)}))
        .collect();
    (plain, ranges)
}

fn codes(diagnostics: &[Value]) -> Vec<&str> {
    let code = |found: &Value| found["code"].as_str().map(str::to_string);
    assert!(diagnostics.iter().all(|found| code(found).is_some()));
    diagnostics
        .iter()
        .filter_map(|found| found["code"].as_str())
        .collect()
}

fn ranges(found: &[Value]) -> Vec<Value> {
    found.iter().map(|found| found["range"].clone()).collect()
}

/// `text` with the edits of a WorkspaceEdit made.
fn edited(text: &str, edit: &Value) -> String {
    let edits = &edit["documentChanges"][0]["edits"];
    let at = |place: &Value| {
        (0..=text.len())
            .filter(|at| text.is_char_boundary(*at))
            .find(|at| position(text, *at) == *place)
            .expect("a position of the text")
    };
    let mut edits: Vec<_> = edits
        .as_array()
        .expect("edits")
        .iter()
        .map(|edit| {
            let range = &edit["range"];
            (at(&range["start"]), at(&range["end"]), &edit["newText"])
        })
        .collect();
    edits.sort_by_key(|(start, ..)| *start);
    let mut out = text.to_string();
    for (start, end, new) in edits.into_iter().rev() {
        out.replace_range(start..end, new.as_str().expect("a text"));
    }
    out
}

// ── The session ────────────────────────────────────────────────────────

#[test]
fn a_session_from_open_to_shutdown() {
    let mut editor = Editor::new();
    let (text, marks) = unmark(
        "<scxml initial=\"a\">\n  <state id=\"a\">\n    <transition event=\"go\" target=\"«nowhere»\"/>\n  </state>\n</scxml>",
    );
    let found = editor.open(&text);
    assert_eq!(codes(&found), ["unknown-target"]);
    assert_eq!(ranges(&found), marks);
    assert_eq!(found[0]["severity"], 1);
    assert_eq!(found[0]["source"], "scxml");
    assert!(
        found[0]["message"]
            .as_str()
            .is_some_and(|m| m.contains("nowhere"))
    );

    editor.change(2, &text.replace("nowhere", "a"));
    assert_eq!(editor.diagnostics(2), Vec::<Value>::new());

    editor.notify(
        "textDocument/didClose",
        json!({"textDocument": {"uri": URI}}),
    );
    let closed = editor.notification("textDocument/publishDiagnostics");
    assert_eq!(closed["diagnostics"], json!([]));
    assert!(editor.stop().success());
}

#[test]
fn the_server_says_what_it_can_do() {
    let mut editor = Editor::start();
    let result = editor
        .request(
            "initialize",
            json!({"processId": null, "rootUri": null, "capabilities": {}}),
        )
        .expect("a result");
    let can = &result["capabilities"];
    assert_eq!(can["positionEncoding"], "utf-16");
    // The whole text with each change.
    assert_eq!(
        can["textDocumentSync"],
        json!({"openClose": true, "change": 1})
    );
    for provider in [
        "definitionProvider",
        "referencesProvider",
        "documentSymbolProvider",
        "hoverProvider",
    ] {
        assert_eq!(can[provider], true, "{provider}");
    }
    assert_eq!(can["renameProvider"], json!({"prepareProvider": true}));
    assert_eq!(result["serverInfo"]["name"], "scxml-lsp");
    assert!(editor.stop().success());
}

#[test]
fn the_order_of_the_protocol_is_kept() {
    let mut editor = Editor::start();
    let early = editor
        .request("textDocument/hover", json!({}))
        .expect_err("an error");
    assert_eq!(early["code"], -32002);
    editor
        .request("initialize", json!({"capabilities": {}}))
        .expect("a result");
    let twice = editor
        .request("initialize", json!({"capabilities": {}}))
        .expect_err("an error");
    assert_eq!(twice["code"], -32600);
    let unknown = editor
        .request("textDocument/none", json!({}))
        .expect_err("an error");
    assert_eq!(unknown["code"], -32601);
    let bad = editor
        .request("textDocument/hover", json!({"position": 3}))
        .expect_err("an error");
    assert_eq!(bad["code"], -32602);
    // A notification nobody knows is no error, and one with `$/` may be ignored.
    editor.notify("$/setTrace", json!({"value": "off"}));
    assert_eq!(editor.request("shutdown", Value::Null), Ok(Value::Null));
    let late = editor
        .request("textDocument/hover", json!({}))
        .expect_err("an error");
    assert_eq!(late["code"], -32600);
    editor.notify("exit", Value::Null);
    assert!(editor.server.wait().expect("an exit").success());

    // An exit without a shutdown, and an input that ends, are failures.
    let mut editor = Editor::new();
    editor.notify("exit", Value::Null);
    assert_eq!(editor.server.wait().expect("an exit").code(), Some(1));
    let mut editor = Editor::new();
    editor.input = None;
    assert_eq!(editor.server.wait().expect("an exit").code(), Some(1));
}

#[test]
fn messages_that_are_no_messages_do_not_end_the_server() {
    let mut editor = Editor::new();
    editor.write(b"Content-Length: 3\r\n\r\n{x}");
    let error = editor.response(&Value::Null).expect_err("an error");
    assert_eq!(error["code"], -32700);
    editor.write(
        b"content-length:2\r\nContent-Type: application/vscode-jsonrpc; charset=utf-8\r\n\r\n[]",
    );
    let error = editor.response(&Value::Null).expect_err("an error");
    assert_eq!(error["code"], -32600);
    // Deeper than any JSON reader goes.
    let deep = "[".repeat(100_000);
    editor.write(format!("Content-Length: {}\r\n\r\n{deep}", deep.len()).as_bytes());
    let error = editor.response(&Value::Null).expect_err("an error");
    assert_eq!(error["code"], -32700);
    assert!(editor.stop().success());

    // Without a length there is no next message to find.
    let mut editor = Editor::new();
    editor.write(b"Content-Type: text\r\n\r\n");
    assert_eq!(editor.server.wait().expect("an exit").code(), Some(1));
}

// ── Diagnostics ────────────────────────────────────────────────────────

#[test]
fn one_broken_construct_does_not_hide_the_others() {
    let mut editor = Editor::new();
    let (text, marks) = unmark(
        "<scxml>\n<state id=\"a\" «colour»=\"red\"><onentry>«<raise/>»</onentry>\n<transition event=\"e\" target=\"b\"/>«<transition event=\"f\"»\n</state>\n<state id=\"b\"><transition event=\"g\" target=\"«gone»\"/></state></scxml>",
    );
    let found = editor.open(&text);
    assert_eq!(
        codes(&found),
        [
            "unexpected-attribute",
            "missing-attribute",
            "xml",
            "unknown-target"
        ]
    );
    assert_eq!(ranges(&found), marks);
    assert!(editor.stop().success());
}

#[test]
fn a_warning_is_a_warning() {
    let mut editor = Editor::new();
    let (text, marks) = unmark(
        "<scxml><state id=\"a\"><history id=\"h\"><transition target=\"b\"/></history><transition event=\"«e f»\" target=\"b\"/><state id=\"b\"/></state><x:note xmlns:x=\"urn:x\"/></scxml>",
    );
    let found = editor.open(&text);
    let severity = |code: &str| {
        let found = found.iter().find(|found| found["code"] == code);
        found.unwrap_or_else(|| panic!("no {code}: {found:?}"))
    };
    assert_eq!(severity("several-event-descriptors")["severity"], 2);
    assert_eq!(severity("several-event-descriptors")["range"], marks[0]);
    assert_eq!(severity("skipped-element")["severity"], 2);
    assert!(editor.stop().success());
}

#[test]
fn positions_count_utf_16_units() {
    let mut editor = Editor::new();
    // Before the word on its line: one unit, two units, one unit of two and
    // one of three bytes; and a state whose id is outside the basic plane.
    let (text, marks) = unmark(
        "<scxml>\r\n<!-- 𝒳😀 -->\n<state id=\"𐐀\"><!-- a😀é漢 --><transition event=\"e\" target=\"«gone»\"/><transition event=\"f\" target=\"«𐐀»\"/></state></scxml>",
    );
    let found = editor.open(&text);
    assert_eq!(ranges(&found), marks[..1]);
    // The second mark, asked for from between the units of its character's
    // place, and the edit an editor makes with the answer.
    let inside = json!({"line": marks[1]["start"]["line"], "character": marks[1]["start"]["character"].as_u64().map(|c| c + 1)});
    let edit = editor
        .ask("textDocument/rename", &inside, json!({"newName": "z"}))
        .expect("an edit");
    assert_eq!(edited(&text, &edit), text.replace('𐐀', "z"));
    assert!(editor.stop().success());
}

#[test]
fn the_newest_text_is_the_one_diagnosed() {
    let mut editor = Editor::new();
    editor.open(&unmark("<scxml><state id=\"a\"/></scxml>").0);
    for version in 2..=40 {
        let (text, _) = unmark(&format!(
            "<scxml><state id=\"a\"><transition event=\"e\" target=\"t{version}\"/></state></scxml>"
        ));
        editor.change(version, &text);
    }
    let found = editor.diagnostics(40);
    assert!(
        found[0]["message"]
            .as_str()
            .is_some_and(|m| m.contains("t40")),
        "{found:?}"
    );
    // A change that is not the whole text is not the one the server asked for.
    editor.notify(
        "textDocument/didChange",
        json!({
            "textDocument": {"uri": URI, "version": 41},
            "contentChanges": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}, "text": ""}],
        }),
    );
    assert!(editor.notification("window/logMessage")["message"].is_string());
    assert!(editor.stop().success());
}

#[test]
fn a_change_that_changes_nothing_is_the_new_version() {
    let mut editor = Editor::new();
    let (text, marks) = unmark("<scxml><state id=\"«a»\"/></scxml>");
    let first = editor.open(&text);
    let empty = json!({"textDocument": {"uri": URI, "version": 5}, "contentChanges": []});
    editor.notify("textDocument/didChange", empty);
    assert_eq!(editor.diagnostics(5), first);
    let edit = editor
        .ask(
            "textDocument/rename",
            &marks[0]["start"],
            json!({"newName": "z"}),
        )
        .expect("an edit");
    assert_eq!(edit["documentChanges"][0]["textDocument"]["version"], 5);

    // One that comes with a text not read yet, and one for no document.
    editor.change(6, &text.replace("\"a\"", "\"b\""));
    let empty = json!({"textDocument": {"uri": URI, "version": 7}, "contentChanges": []});
    editor.notify("textDocument/didChange", empty);
    editor.diagnostics(7);
    let hover = editor.ask("textDocument/hover", &marks[0]["start"], json!({}));
    assert!(
        hover.expect("a hover")["contents"]["value"]
            .to_string()
            .contains("state b")
    );
    let other = json!({"textDocument": {"uri": "file:///x", "version": 1}, "contentChanges": []});
    editor.notify("textDocument/didChange", other);
    assert!(editor.notification("window/logMessage")["message"].is_string());
    assert!(editor.stop().success());
}

/// An editor that keeps UTF-16 may send half of a pair, which JSON writes
/// and no UTF-8 text holds.
#[test]
fn a_text_with_half_a_character_is_read() {
    let mut editor = Editor::new();
    editor.open("<scxml/>");
    for (version, half) in (2..).zip(["\\ud83d", "\\uDE00", "\\ud83d\\ud83d", "\\ud83dx\\\\ud83d"])
    {
        let text = format!("{HEAD}><!-- {half} --><state id=\\\"a\\\" x=\\\"1\\\"/></scxml>");
        let text = text.replace("xmlns=\"http://www.w3.org/2005/07/scxml\"", "");
        let body = format!(
            "{{\"jsonrpc\":\"2.0\",\"method\":\"textDocument/didChange\",\"params\":{{\"textDocument\":{{\"uri\":\"{URI}\",\"version\":{version}}},\"contentChanges\":[{{\"text\":\"{text}\"}}]}}}}"
        );
        editor.write(format!("Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes());
        assert_eq!(
            codes(&editor.diagnostics(version))[0],
            "unexpected-attribute",
            "{half}"
        );
    }
    assert!(editor.stop().success());
}

// ── Hostile documents ──────────────────────────────────────────────────

#[test]
fn a_hostile_document_gets_a_diagnostic() {
    let mut editor = Editor::new();
    let nested = format!("{HEAD}>{}", "<state id=\"a\">".repeat(50_000));
    let long = format!("{HEAD}><!--{}--></scxml>", "x".repeat(3 << 20));
    let many = format!("{HEAD}>{}</scxml>", "<state id=\"a\"/>".repeat(20_000));
    let unclosed = format!("{HEAD}><state id=\"a\" {}", "b c ".repeat(200_000));
    let entities =
        "<!DOCTYPE x [<!ENTITY a \"aaaaaaaaaa\"><!ENTITY b \"&a;&a;&a;&a;\">]><scxml>&b;</scxml>";
    let file = format!("<!DOCTYPE scxml SYSTEM \"file:///etc/passwd\">{HEAD}/>");
    let cases = [
        (nested.as_str(), "depth-limit-exceeded"),
        (&long, "limit-exceeded"),
        (&many, "limit-exceeded"),
        (&unclosed, "xml"),
        (entities, "forbidden-declaration"),
        (&file, "forbidden-declaration"),
        ("", "xml"),
        ("\0\u{1}\u{feff}", "xml"),
        ("<html/>", "unexpected-element"),
    ];
    editor.open("");
    for (version, (text, code)) in (2..).zip(cases) {
        editor.change(version, text);
        let found = editor.diagnostics(version);
        assert!(codes(&found).contains(&code), "{code}: {:?}", codes(&found));
        // Every request answers for it too.
        let start = json!({"line": 0, "character": 5});
        for method in ["definition", "references", "hover", "prepareRename"] {
            let more = json!({"context": {"includeDeclaration": true}});
            let answer = editor.ask(&format!("textDocument/{method}"), &start, more);
            assert!(answer.is_ok(), "{method}: {answer:?}");
        }
        editor
            .request(
                "textDocument/documentSymbol",
                json!({"textDocument": {"uri": URI}}),
            )
            .expect("an answer");
    }
    assert!(editor.stop().success());
}

#[test]
fn the_diagnostics_of_a_document_have_a_bound() {
    let mut editor = Editor::new();
    let states: String = (0..5_000)
        .map(|n| {
            format!(
                "<state id=\"s{n}\"><transition event=\"a b\" target=\"s{}\"/></state>",
                (n + 1) % 5_000
            )
        })
        .collect();
    let found = editor.open(&format!("{HEAD}>{states}</scxml>"));
    assert_eq!(found.len(), 1_001);
    assert_eq!(found[1_000]["code"], "diagnostics-omitted");
    assert!(
        found[1_000]["message"]
            .as_str()
            .is_some_and(|m| m.contains("4000"))
    );
    assert!(editor.stop().success());
}

#[test]
fn a_message_over_the_bound_is_skipped() {
    let mut editor = Editor::new();
    let length = (128 << 20) + 1;
    editor.write(format!("Content-Length: {length}\r\n\r\n").as_bytes());
    let block = vec![b' '; 1 << 20];
    for _ in 0..128 {
        editor.write(&block);
    }
    editor.write(b" ");
    let shown = editor.notification("window/showMessage");
    assert_eq!(shown["type"], 1);
    // The next one is read.
    assert_eq!(
        editor
            .open(&unmark("<scxml><state id=\"a\"/></scxml>").0)
            .len(),
        1
    );
    assert!(editor.stop().success());
}

// ── Moving around ──────────────────────────────────────────────────────

/// A chart that names the state `work` in every place a chart can: the
/// marks are its id, then the ids that refer to it.
const NAMED: &str = "<scxml initial=\"«work»\">
  <state id=\"«work»\" initial=\"one\">
    <state id=\"one\"><transition event=\"next\" target=\"two\"/></state>
    <state id=\"two\"/>
    <transition event=\"done.state.«work»\" target=\"rest\"/>
  </state>
  <parallel id=\"rest\">
    <state id=\"left\"><transition event=\"stop\" cond=\"In('work')\" target=\"«work»\"/></state>
    <state id=\"right\"/>
  </parallel>
  <state id=\"other\">
    <initial><transition target=\"past\"/></initial>
    <history id=\"past\"><transition target=\"deep\"/></history>
    <state id=\"deep\"><transition event=\"up\" target=\"«work»\"/></state>
  </state>
</scxml>";

#[test]
fn a_reference_leads_to_the_state_and_back() {
    let mut editor = Editor::new();
    let (text, marks) = unmark(NAMED);
    editor.open(&text);
    let named = json!([{"uri": URI, "range": marks[1]}]);
    for mark in &marks {
        for end in ["start", "end"] {
            let found = editor.ask("textDocument/definition", &mark[end], json!({}));
            assert_eq!(found.as_ref(), Ok(&named), "{mark}");
            let all = editor
                .ask(
                    "textDocument/references",
                    &mark[end],
                    json!({"context": {"includeDeclaration": true}}),
                )
                .expect("references");
            assert_eq!(ranges(all.as_array().expect("a list")), marks);
        }
    }
    let uses = editor
        .ask(
            "textDocument/references",
            &marks[0]["start"],
            json!({"context": {"includeDeclaration": false}}),
        )
        .expect("references");
    let mut others = marks.clone();
    others.remove(1);
    assert_eq!(ranges(uses.as_array().expect("a list")), others);

    // The initial, the <initial> element and the default of a history.
    for (id, uses) in [("one", 1), ("past", 1), ("deep", 1), ("two", 1)] {
        let at = position(
            &text,
            text.find(&format!("id=\"{id}\"")).expect("the state") + 4,
        );
        let found = editor
            .ask(
                "textDocument/references",
                &at,
                json!({"context": {"includeDeclaration": false}}),
            )
            .expect("references");
        assert_eq!(found.as_array().map(Vec::len), Some(uses), "{id}");
    }
    // Nothing is named here.
    let nothing = json!({"line": 0, "character": 2});
    assert_eq!(
        editor.ask("textDocument/definition", &nothing, json!({})),
        Ok(Value::Null)
    );
    // And past the end of a line, and of the document.
    let past = json!({"line": 900, "character": 9000});
    assert_eq!(
        editor.ask("textDocument/definition", &past, json!({})),
        Ok(Value::Null)
    );
    assert!(editor.stop().success());
}

#[test]
fn each_state_with_a_repeated_id_is_a_definition() {
    let mut editor = Editor::new();
    let (text, marks) = unmark(
        "<scxml><state id=\"«a»\"/><state id=\"«a»\"><transition event=\"e\" target=\"«a»\"/></state></scxml>",
    );
    assert_eq!(codes(&editor.open(&text))[0], "duplicate-state-id");
    let found = editor
        .ask("textDocument/definition", &marks[2]["start"], json!({}))
        .expect("definitions");
    assert_eq!(ranges(found.as_array().expect("a list")), marks[..2]);
    assert!(editor.stop().success());
}

#[test]
fn a_rename_changes_every_reference() {
    let mut editor = Editor::new();
    let (text, marks) = unmark(NAMED);
    let before = editor.open(&text);
    assert_eq!(
        editor.ask("textDocument/prepareRename", &marks[3]["start"], json!({})),
        Ok(json!({"range": marks[3], "placeholder": "work"}))
    );
    let edit = editor
        .ask(
            "textDocument/rename",
            &marks[3]["start"],
            json!({"newName": "labour"}),
        )
        .expect("an edit");
    assert_eq!(
        edit["documentChanges"][0]["textDocument"],
        json!({"uri": URI, "version": 1})
    );
    let after = edited(&text, &edit);
    let expected = text
        .replace("work", "labour")
        .replace("In('labour')", "In('work')");
    assert_eq!(after, expected);
    // An expression is not read, so its author is told.
    let shown = editor.notification("window/showMessage");
    assert_eq!(shown["type"], 2);
    assert!(
        shown["message"]
            .as_str()
            .is_some_and(|m| m.contains("line 8")),
        "{shown}"
    );
    editor.change(2, &after);
    assert_eq!(codes(&editor.diagnostics(2)), codes(&before));
    assert!(editor.stop().success());

    // A client without versioned edits.
    let mut editor = Editor::with_capabilities(json!({}));
    editor.open(&text);
    let edit = editor
        .ask(
            "textDocument/rename",
            &marks[3]["start"],
            json!({"newName": "labour"}),
        )
        .expect("an edit");
    assert_eq!(
        edit["changes"][URI].as_array().map(Vec::len),
        Some(marks.len())
    );
    assert!(editor.stop().success());
}

#[test]
fn a_rename_that_would_break_the_chart_is_refused() {
    let mut editor = Editor::new();
    let (text, marks) = unmark(NAMED);
    editor.open(&text);
    for (name, reason) in [
        ("two", "already"),
        ("a b", "' '"),
        ("1st", "'1'"),
        ("a:b", "':'"),
        ("", "empty"),
        (" work2", "' '"),
        ("x\"y=\"", "'\\\"'"),
        ("&#97;", "'&'"),
    ] {
        let error = editor
            .ask(
                "textDocument/rename",
                &marks[0]["start"],
                json!({"newName": name}),
            )
            .expect_err(name);
        assert_eq!(error["code"], -32803, "{name}: {error}");
        assert!(
            error["message"]
                .as_str()
                .is_some_and(|m| m.contains(reason)),
            "{name}: {error}"
        );
    }
    let same = editor
        .ask(
            "textDocument/rename",
            &marks[0]["start"],
            json!({"newName": "work"}),
        )
        .expect("an edit");
    assert_eq!(edited(&text, &same), text);
    let nothing = json!({"line": 0, "character": 2});
    assert_eq!(
        editor.ask("textDocument/prepareRename", &nothing, json!({})),
        Ok(Value::Null)
    );
    let error = editor
        .ask("textDocument/rename", &nothing, json!({"newName": "z"}))
        .expect_err("an error");
    assert_eq!(error["code"], -32803);

    // An id that names no state, two states of one id, and a document with a
    // part that is not read, where a reference may stand.
    for (version, (document, reason)) in (2..).zip([
        ("<scxml><state id=\"a\"><transition event=\"e\" target=\"«gone»\"/></state></scxml>", "no state"),
        ("<scxml><state id=\"«a»\"/><state id=\"a\"/></scxml>", "2 states"),
        ("<scxml><state id=\"«a»\"/><state id=\"b\"><transition target=\"a\" event=\n</state></scxml>", "not read"),
    ]) {
        let (text, marks) = unmark(document);
        editor.change(version, &text);
        editor.diagnostics(version);
        let error = editor
            .ask("textDocument/rename", &marks[0]["start"], json!({"newName": "z"}))
            .expect_err(document);
        assert!(error["message"].as_str().is_some_and(|m| m.contains(reason)), "{error}");
    }
    assert!(editor.stop().success());
}

#[test]
fn the_outline_nests_as_the_states_do() {
    let mut editor = Editor::new();
    let (text, _) = unmark(NAMED);
    editor.open(&text);
    let params = json!({"textDocument": {"uri": URI}});
    let outline = editor
        .request("textDocument/documentSymbol", params.clone())
        .expect("an outline");
    fn names(symbols: &Value) -> Value {
        let list = symbols.as_array().expect("a list");
        list.iter()
            .map(|symbol| json!([symbol["name"], symbol["detail"], names(&symbol["children"])]))
            .collect()
    }
    assert_eq!(
        names(&outline),
        json!([
            [
                "work",
                "compound state",
                [["one", "state", []], ["two", "state", []]]
            ],
            [
                "rest",
                "parallel state",
                [["left", "state", []], ["right", "state", []]]
            ],
            [
                "other",
                "compound state: 2 errors",
                [
                    ["past", "shallow history", []],
                    ["deep", "state: 1 error", []]
                ]
            ],
        ])
    );
    let work = &outline[0];
    let from = text.find("<state id=\"work\"").expect("the state");
    let to = text.find("</state>\n  <parallel").expect("its end") + "</state>".len();
    assert_eq!(
        work["range"],
        json!({"start": position(&text, from), "end": position(&text, to)})
    );
    assert_eq!(
        work["selectionRange"]["start"],
        position(&text, from + "<state id=\"".len())
    );

    // While a tag is being typed the outline stays, but for the findings.
    fn nesting(symbols: &Value) -> Vec<Value> {
        let each = symbols.as_array().into_iter().flatten();
        each.map(|one| {
            let kind = one["detail"]
                .as_str()
                .and_then(|text| text.split(':').next());
            json!([one["name"], kind, nesting(&one["children"])])
        })
        .collect()
    }
    editor.change(
        2,
        &text.replace("<state id=\"two\"/>", "<state id=\"two\"/><trans"),
    );
    editor.diagnostics(2);
    let typing = editor
        .request("textDocument/documentSymbol", params.clone())
        .expect("an outline");
    assert_eq!(nesting(&typing), nesting(&outline));
    assert!(editor.stop().success());

    // A client that takes a flat list alone.
    let mut editor = Editor::with_capabilities(json!({}));
    editor.open(&text);
    let flat = editor
        .request("textDocument/documentSymbol", params)
        .expect("a list");
    assert_eq!(flat.as_array().map(Vec::len), Some(9));
    assert_eq!(flat[1]["name"], "one");
    assert_eq!(flat[0].get("containerName"), None);
    assert_eq!(flat[1]["containerName"], "work");
    assert_eq!(flat[1]["location"]["uri"], URI);
    assert!(editor.stop().success());
}

/// Each diagnostic names the innermost state around it, and the outline says
/// of each state how many findings stand in it or below it, and how grave.
#[test]
fn the_outline_leads_to_the_state_with_the_findings() {
    let mut editor = Editor::new();
    let text = format!(
        "{HEAD}><state id=\"a\"><transition event=\"e\" target=\"none\"/><state id=\"b\"><state id=\"c\">\
<transition event=\"x y\" target=\"c\"/><transition event=\"x\" delay=\"soon\"/></state></state>\
<state id=\"d\"/></state><state id=\"clean\"><transition event=\"e\" target=\"a\"/></state></scxml>"
    );
    let found = editor.open(&text);
    let named: Vec<_> = found
        .iter()
        .map(|one| json!([one["code"], one["data"]["state"]]))
        .collect();
    assert_eq!(
        json!(named),
        json!([
            ["unknown-target", "a"],
            ["unreachable", "d"],
            ["unreachable", "clean"],
            ["invalid-delay", "c"],
            ["several-event-descriptors", "c"],
        ])
    );
    let params = json!({"textDocument": {"uri": URI}});
    let outline = editor.request("textDocument/documentSymbol", params);
    fn details(symbols: &Value) -> Vec<Value> {
        let each = symbols.as_array().into_iter().flatten();
        each.flat_map(|one| {
            let mut own = vec![json!([one["name"], one["detail"]])];
            own.extend(details(&one["children"]));
            own
        })
        .collect()
    }
    assert_eq!(
        json!(details(&outline.expect("an outline"))),
        json!([
            ["a", "compound state: 3 errors, 1 warning"],
            ["b", "compound state: 1 error, 1 warning"],
            ["c", "state: 1 error, 1 warning"],
            ["d", "state: 1 error"],
            ["clean", "state: 1 error"],
        ])
    );
}

#[test]
fn hover_tells_the_kind_the_default_entry_and_the_events() {
    let mut editor = Editor::new();
    let (text, marks) = unmark(
        "<scxml><state id=\"outer\" initial=\"«a»\"><transition event=\"quit\" cond=\"sure\" target=\"end\"/><transition event=\"tick\"/>\
<state id=\"«a»\"><transition event=\"go now\" target=\"end\"/><transition target=\"«b»\"/></state>\
<parallel id=\"b\"><state id=\"b1\"/><state id=\"b2\"><transition event=\"quit\" target=\"end\"/></state></parallel>\
<history id=\"«h»\" type=\"deep\"><transition target=\"a\"/></history></state><final id=\"«end»\"/></scxml>",
    );
    editor.open(&text);
    let mut hover = |mark: &Value| {
        let found = editor
            .ask("textDocument/hover", &mark["start"], json!({}))
            .expect("a hover");
        assert_eq!(found["range"], *mark);
        // Plain text: what a document says is not formatted, so it holds no link or picture.
        assert_eq!(found["contents"]["kind"], "plaintext");
        found["contents"]["value"]
            .as_str()
            .expect("a text")
            .to_string()
    };
    let a = "state a, in outer\nEvents:\n  go now → end\n  (no event) → b\n  quit [sure] → end (from outer)\n  tick (from outer)";
    assert_eq!(hover(&marks[0]), a);
    assert_eq!(hover(&marks[1]), a);
    assert_eq!(
        hover(&marks[2]),
        "parallel state b, in outer\nDefault entry: b1, b2\nEvents:\n  quit [sure] → end (from outer)\n  tick (from outer)"
    );
    assert_eq!(
        hover(&marks[3]),
        "deep history h, in outer\nDefault entry: a"
    );
    assert_eq!(hover(&marks[4]), "final state end\nEvents: none");
    // On the tag of a state, where no id is.
    let tag = position(
        &text,
        text.find("<state id=\"outer\"").expect("the tag") + 2,
    );
    let outer = editor
        .ask("textDocument/hover", &tag, json!({}))
        .expect("a hover");
    assert_eq!(
        outer["contents"]["value"],
        "compound state outer\nDefault entry: a\nEvents:\n  quit [sure] → end\n  tick"
    );
    assert_eq!(
        editor.ask(
            "textDocument/hover",
            &json!({"line": 0, "character": 0}),
            json!({})
        ),
        Ok(Value::Null)
    );
    assert!(editor.stop().success());
}

// ── Completion ─────────────────────────────────────────────────────────

/// The labels offered at the `|` of `text`, and the text with the last of
/// them taken.
fn offered(editor: &mut Editor, version: i64, text: &str) -> (Vec<String>, String) {
    let text = text.replace("<scxml", HEAD);
    let at = text.find('|').expect("a place");
    let text = text.replacen('|', "", 1);
    editor.change(version, &text);
    let params = json!({"textDocument": {"uri": URI}, "position": position(&text, at)});
    let list = editor
        .request("textDocument/completion", params)
        .expect("a list");
    assert_eq!(list["isIncomplete"], false);
    let items = list["items"].as_array().expect("items");
    let labels = items.iter().map(|item| {
        assert_eq!(item["label"], item["textEdit"]["newText"]);
        item["label"].as_str().expect("a label").to_string()
    });
    let taken = items.last().map_or_else(
        || text.clone(),
        |item| {
            edited(
                &text,
                &json!({"documentChanges": [{"edits": [item["textEdit"]]}]}),
            )
        },
    );
    (labels.collect(), taken)
}

#[test]
fn completion_offers_what_can_stand_at_the_place() {
    let mut editor = Editor::new();
    editor.open("<scxml/>");
    let chart = |inside: &str| {
        format!(
            "<scxml initial=\"a\"><state id=\"a\"><state id=\"b\"/><state id=\"b2\"><state id=\"b3\"/></state>{inside}</state>\
<parallel id=\"p\"><state id=\"é😀q\"><transition event=\"x.y z.*\" target=\"a\"/><onentry><raise event=\"in\"/>\
<send event=\"out\"/></onentry></state></parallel></scxml>"
        )
    };
    let cases: [(&str, &[&str]); 21] = [
        // Ids: every state for a target, but those the list has; those
        // below the state for a default.
        (
            "<transition target=\"|\"/>",
            &["a", "b", "b2", "b3", "p", "é😀q"],
        ),
        (
            "<transition target=\"b2 b| p\"/>",
            &["a", "b", "b3", "é😀q"],
        ),
        (
            "<initial><transition target='|'/></initial>",
            &["b", "b2", "b3"],
        ),
        (
            "<history id=\"h\"><transition target=\"|\"/></history>",
            &["b", "b2"],
        ),
        (
            "<history id=\"h\" type=\"deep\"><transition target=\"|\"/></history>",
            &["b", "b2", "b3"],
        ),
        // A history state too, but the one whose default it is.
        (
            "<history id=\"g\"/><history id=\"h\"><transition target=\"|\"/></history>",
            &["b", "b2", "g"],
        ),
        (
            "<history id=\"h\" type=\"deep\"><transition target=\"|\"/></history><state id=\"c\"><history id=\"g\"/><state id=\"d\"/></state>",
            &["b", "b2", "b3", "c", "g", "d"],
        ),
        (
            "<state id=\"c\" initial=\"|\"><state id=\"d\"/></state>",
            &["d"],
        ),
        // Events: a transition's descriptors, and names for what is raised.
        ("<transition event=\"|\"/>", &["in", "out", "x.y", "z.*"]),
        ("<transition event=\"in o|\"/>", &["out", "x.y", "z.*"]),
        (
            "<onexit><raise event=\"|\"/></onexit>",
            &["in", "out", "x.y"],
        ),
        // Attributes: those of the element that the tag has not.
        (
            "<transition cond=\"c\" | target=\"b\"/>",
            &["event", "type", "delay"],
        ),
        ("<initial><transition |/></initial>", &["target"]),
        ("<onexit><raise ev|/></onexit>", &["event"]),
        // Elements: those of the element around, not a second of one kind.
        ("<initial><|</initial>", &["transition"]),
        (
            "<invoke type=\"t\"><finalize/><p|</invoke>",
            &["param", "content"],
        ),
        (
            "<transition><if cond=\"c\"><else/><|</if></transition>",
            &[
                "raise", "send", "assign", "log", "cancel", "if", "foreach", "script",
            ],
        ),
        ("<onexit><log/></|</onexit>", &["onexit"]),
        // Nothing in a text, a comment, an expression or foreign markup.
        ("| <!-- <| -->", &[]),
        ("<transition cond=\"|\"/>", &[]),
        ("<invoke><content><state |/></content></invoke>", &[]),
    ];
    for (version, (inside, wanted)) in (2..).zip(cases) {
        let (labels, _) = offered(&mut editor, version, &chart(inside));
        assert_eq!(labels, wanted, "{inside}");
    }
    let (_, taken) = offered(
        &mut editor,
        100,
        &chart("<transition event=\"😀\" target=\"b2 é|x p\"/>"),
    );
    assert!(taken.contains("target=\"b2 é😀q p\""), "{taken}");
    let (_, taken) = offered(
        &mut editor,
        101,
        "<scxml><state id=\"a\"><transition target=\"|/>\n</state></scxml>",
    );
    assert!(taken.contains("target=\"a/>"), "{taken}");
    assert!(editor.stop().success());
}

/// The elements of a document that writes them with a prefix are offered
/// with it.
#[test]
fn completion_writes_the_prefix_of_the_document() {
    let mut editor = Editor::new();
    editor.open("<scxml/>");
    let text =
        "<s:scxml xmlns:s=\"http://www.w3.org/2005/07/scxml\"><s:state id=\"a\"><s:initial><s:t|";
    let (labels, taken) = offered(&mut editor, 2, text);
    assert_eq!(labels, ["s:transition"]);
    assert!(taken.ends_with("<s:initial><s:transition"), "{taken}");
    assert!(editor.stop().success());
}

/// A list too long for a message has the entries that start as the word
/// does, and says that it is not whole.
#[test]
fn a_long_completion_is_cut_and_says_so() {
    let mut editor = Editor::new();
    let states: String = (0..3_000)
        .map(|i| format!("<state id=\"s{i}\"/>"))
        .collect();
    let text =
        format!("{HEAD}><state id=\"s\"><transition target=\"s29\"/></state>{states}</scxml>");
    editor.open(&text);
    let mut at = |end: &str| {
        let at = text.find(end).expect("the place") + end.len();
        let params = json!({"textDocument": {"uri": URI}, "position": position(&text, at)});
        let list = editor.request("textDocument/completion", params);
        let list = list.expect("a list");
        let count = list["items"].as_array().map(Vec::len);
        (count, list["isIncomplete"] == true)
    };
    assert_eq!(at("target=\"s"), (Some(1_000), true));
    // s29, s290 to s299 and s2900 to s2999.
    assert_eq!(at("target=\"s29"), (Some(111), true));
    assert!(editor.stop().success());
}
