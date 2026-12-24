//! The caller on the test side of the conformance runs: a data model of
//! integer, string and list variables, `+`, comparison, `In('id')`, `true`,
//! `false`, `undefined` and the system variables, which are the expressions
//! the suite's conformance stylesheet writes for the documents this crate
//! runs; the external queue; a clock that never waits, for the sends with a
//! delay; and a session for each `<invoke>`. The crate evaluates nothing,
//! sends nothing and invokes nothing itself; both runners answer guards and
//! run actions through this one [`Host`], and [`drive`] runs the sessions of
//! both, each behind an [`Engine`], so that a verdict that differs between
//! them comes from the engines and not from two hosts.
//!
//! The file is included by `tests/w3c_conformance.rs` and copied beside the
//! driver of the generated modules, which declares it as its module `model`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};

/// The most external events one run takes before its answer says it ran on.
pub const MAX_EVENTS: usize = 100;

/// A value of a variable or an expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Int(i64),
    Str(String),
    Bool(bool),
    List(Vec<Value>),
    /// A system variable read as a whole, `_event` or `_ioprocessors`, which
    /// a document only compares with a copy of itself.
    Object(String),
    /// A variable declared without a value, or the value of a variable
    /// never declared.
    Undefined,
}

impl Value {
    /// Whether the value counts as true in a condition.
    pub fn truthy(&self) -> bool {
        match self {
            Value::Int(n) => *n != 0,
            Value::Str(s) => !s.is_empty(),
            Value::Bool(b) => *b,
            Value::List(_) | Value::Object(_) => true,
            Value::Undefined => false,
        }
    }
}

/// A parsed expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expr {
    Lit(Value),
    Var(String),
    In(String),
    List(Vec<Expr>),
    Not(Box<Expr>),
    Sum(Box<Expr>, Box<Expr>),
    Cmp(Box<Expr>, Op, Box<Expr>),
    /// `StartsWith(a, b)`: whether the text `a` starts with the text `b`,
    /// for the function the stylesheet writes out.
    StartsWith(Box<Expr>, Box<Expr>),
}

/// A comparison operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Token {
    Int(i64),
    Str(String),
    Name(String),
    Open,
    Close,
    OpenList,
    CloseList,
    Comma,
    Plus,
    Bang,
    Cmp(Op),
}

fn tokens(text: &str) -> Result<Vec<Token>, String> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let mut at = 0;
    while at < chars.len() {
        let c = chars[at];
        if c.is_whitespace() {
            at += 1;
        } else if c.is_ascii_digit() {
            let start = at;
            while at < chars.len() && chars[at].is_ascii_digit() {
                at += 1;
            }
            let digits: String = chars[start..at].iter().collect();
            out.push(Token::Int(
                digits.parse().map_err(|_| format!("number {digits}"))?,
            ));
        } else if c == '\'' {
            let start = at + 1;
            at = start;
            while at < chars.len() && chars[at] != '\'' {
                at += 1;
            }
            if at == chars.len() {
                return Err(format!("unterminated string in {text}"));
            }
            out.push(Token::Str(chars[start..at].iter().collect()));
            at += 1;
        } else if c.is_ascii_alphabetic() || c == '_' {
            let start = at;
            while at < chars.len()
                && (chars[at].is_ascii_alphanumeric() || chars[at] == '_' || chars[at] == '.')
            {
                at += 1;
            }
            out.push(Token::Name(chars[start..at].iter().collect()));
        } else {
            let rest: String = chars[at..chars.len().min(at + 3)].iter().collect();
            let (token, width) = if rest.starts_with("===") {
                (Token::Cmp(Op::Eq), 3)
            } else if rest.starts_with("!==") {
                (Token::Cmp(Op::Ne), 3)
            } else if rest.starts_with("==") {
                (Token::Cmp(Op::Eq), 2)
            } else if rest.starts_with("!=") {
                (Token::Cmp(Op::Ne), 2)
            } else if rest.starts_with("<=") {
                (Token::Cmp(Op::Le), 2)
            } else if rest.starts_with(">=") {
                (Token::Cmp(Op::Ge), 2)
            } else {
                match c {
                    '<' => (Token::Cmp(Op::Lt), 1),
                    '>' => (Token::Cmp(Op::Gt), 1),
                    '(' => (Token::Open, 1),
                    ')' => (Token::Close, 1),
                    '[' => (Token::OpenList, 1),
                    ']' => (Token::CloseList, 1),
                    ',' => (Token::Comma, 1),
                    '+' => (Token::Plus, 1),
                    '!' => (Token::Bang, 1),
                    _ => return Err(format!("{c:?} in {text}")),
                }
            };
            out.push(token);
            at += width;
        }
    }
    Ok(out)
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
}

impl Parser {
    fn next(&mut self) -> Option<Token> {
        let token = self.tokens.get(self.at).cloned();
        self.at += 1;
        token
    }

    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn comparison(&mut self) -> Result<Expr, String> {
        let left = self.sum()?;
        if let Some(Token::Cmp(op)) = self.peek().cloned() {
            self.at += 1;
            let right = self.sum()?;
            return Ok(Expr::Cmp(Box::new(left), op, Box::new(right)));
        }
        Ok(left)
    }

    fn sum(&mut self) -> Result<Expr, String> {
        let mut left = self.atom()?;
        while self.peek() == Some(&Token::Plus) {
            self.at += 1;
            let right = self.atom()?;
            left = Expr::Sum(Box::new(left), Box::new(right));
        }
        Ok(left)
    }

    fn atom(&mut self) -> Result<Expr, String> {
        match self.next() {
            Some(Token::Int(n)) => Ok(Expr::Lit(Value::Int(n))),
            Some(Token::Str(s)) => Ok(Expr::Lit(Value::Str(s))),
            Some(Token::Bang) => Ok(Expr::Not(Box::new(self.atom()?))),
            Some(Token::Open) => {
                let inner = self.comparison()?;
                match self.next() {
                    Some(Token::Close) => Ok(inner),
                    other => Err(format!("{other:?} where ) belongs")),
                }
            }
            Some(Token::OpenList) => {
                let mut items = Vec::new();
                loop {
                    items.push(self.sum()?);
                    match self.next() {
                        Some(Token::Comma) => {}
                        Some(Token::CloseList) => return Ok(Expr::List(items)),
                        other => return Err(format!("{other:?} where ] belongs")),
                    }
                }
            }
            Some(Token::Name(name)) => match name.as_str() {
                "true" => Ok(Expr::Lit(Value::Bool(true))),
                "false" => Ok(Expr::Lit(Value::Bool(false))),
                "undefined" => Ok(Expr::Lit(Value::Undefined)),
                NO_VALUE => Err(format!("{NO_VALUE} is a keyword, not a value")),
                "In" => {
                    let (Some(Token::Open), Some(Token::Str(id)), Some(Token::Close)) =
                        (self.next(), self.next(), self.next())
                    else {
                        return Err("In takes one quoted id".to_string());
                    };
                    Ok(Expr::In(id))
                }
                "StartsWith" => {
                    let wrong = || "StartsWith takes two values".to_string();
                    if self.next() != Some(Token::Open) {
                        return Err(wrong());
                    }
                    let text = self.sum()?;
                    if self.next() != Some(Token::Comma) {
                        return Err(wrong());
                    }
                    let start = self.sum()?;
                    if self.next() != Some(Token::Close) {
                        return Err(wrong());
                    }
                    Ok(Expr::StartsWith(Box::new(text), Box::new(start)))
                }
                _ => Ok(Expr::Var(name)),
            },
            other => Err(format!("{other:?} where a value belongs")),
        }
    }
}

/// The expression the stylesheet writes for `conf:nonBoolean` and
/// `conf:illegalExpr`: a keyword that is no value, so that its evaluation
/// fails.
pub const NO_VALUE: &str = "return";

/// Parse `text`, or say why it is not an expression of this model.
pub fn parse(text: &str) -> Result<Expr, String> {
    let mut parser = Parser {
        tokens: tokens(text)?,
        at: 0,
    };
    let expr = parser.comparison()?;
    match parser.peek() {
        None => Ok(expr),
        Some(t) => Err(format!("{t:?} after the expression {text}")),
    }
}

/// A location a document assigns to: a variable, a system variable or a
/// path below one, which [`Host`] refuses to assign.
pub fn is_location(text: &str) -> bool {
    matches!(parse(text), Ok(Expr::Var(_)))
}

/// An attribute written as a value or as an expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Arg {
    Value(String),
    Expr(String),
}

/// The data a `<send>` or a `<donedata>` carries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Payload {
    /// The `namelist` and `<param>` children, each a name and an expression
    /// or a location, which reads as one.
    Fields(Vec<(String, String)>),
    /// The `expr` of a `<content>`.
    Expr(String),
    /// The children of a `<content>`.
    Inline(String),
}

/// A `<send>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Send {
    pub event: Arg,
    pub target: Option<Arg>,
    pub send_type: Option<Arg>,
    /// The `id`, or the `idlocation` as an expression.
    pub id: Option<Arg>,
    pub delay: Option<Arg>,
    pub payload: Payload,
}

/// What one action does, as the host runs it, read from either engine's
/// descriptor of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Act {
    /// An `<assign>` of an expression.
    Assign {
        location: String,
        expr: String,
    },
    /// An `<assign>` of its children, as written.
    AssignInline {
        location: String,
        text: String,
    },
    /// A `<raise>`.
    Raise(String),
    Send(Send),
    Cancel(Arg),
    /// An `<if>`: each condition with its actions, then the `<else>`
    /// actions.
    If {
        branches: Vec<(String, Vec<Act>)>,
        otherwise: Vec<Act>,
    },
    /// A `<foreach>`.
    Foreach {
        array: String,
        item: String,
        index: Option<String>,
        actions: Vec<Act>,
    },
    Log,
    /// An action this host does not run; a document holding one is not
    /// applicable, so a run that meets one is refused.
    Other(String),
}

/// Where in a microstep an action runs, as both engines name it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Phase {
    Exit,
    Transition,
    Entry,
}

/// One action of a microstep: what it does, its phase and the id of the
/// state that owns it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Step {
    pub act: Act,
    pub phase: Phase,
    pub state: String,
}

/// What a microstep did, as the host reads it from either engine: the event
/// it took, the ids of the states its transitions leave from, of the states
/// it exited and entered, its actions, each list in order, and the ids of the
/// states active after it.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Microstep {
    pub active: Vec<String>,
    pub event: Option<String>,
    pub sources: Vec<String>,
    pub exited: Vec<String>,
    pub entered: Vec<String>,
    pub steps: Vec<Step>,
}

/// What the host's run of a microstep's actions tells the engine.
#[derive(Debug, Default)]
pub struct Told {
    /// The internal events the host raised while it ran the action at the
    /// index, which the engine does not queue itself.
    pub raised: Vec<(usize, String)>,
    /// The internal events the host raised between two actions, each with
    /// the index of the action it comes before: an error in a data item or
    /// in a `<donedata>`.
    pub between: Vec<(usize, String)>,
    /// The actions the host did not run, or that failed.
    pub skipped: Vec<usize>,
    /// An action the host does not run, if one was met.
    pub refused: Option<String>,
}

/// The type of the SCXML Event I/O Processor.
pub const SCXML_PROCESSOR: &str = "http://www.w3.org/TR/scxml/#SCXMLEventProcessor";

/// The type of an SCXML session, as an `<invoke>` names it.
const SCXML_SESSION: &str = "http://www.w3.org/TR/scxml/";

/// The address of the run's own session.
const OWN_ADDRESS: &str = "#_scxml_session";

/// The address of the session that invoked this one.
const PARENT: &str = "#_parent";

/// An event with its fields, as `_event` shows it.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Fields {
    name: String,
    kind: &'static str,
    sendid: Option<String>,
    /// The address to answer an event that came through the SCXML Event I/O
    /// Processor, which also gives it an origin type.
    origin: Option<String>,
    /// The invocation whose session sent it.
    invokeid: Option<String>,
    data: Data,
}

/// The data of an event.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Data {
    None,
    Fields(Vec<(String, Value)>),
    Whole(Value),
}

impl Fields {
    /// An internal event with no data: `platform` for an event the
    /// processor raises itself, `internal` for one of the document.
    fn internal(name: &str) -> Fields {
        let platform = name.starts_with("error.") || name.starts_with("done.");
        Fields {
            name: name.to_string(),
            kind: if platform { "platform" } else { "internal" },
            sendid: None,
            origin: None,
            invokeid: None,
            data: Data::None,
        }
    }

    /// The value of the field at `path`, below `_event`.
    fn field(&self, path: &str) -> Value {
        let text = |v: Option<&str>| v.map_or(Value::Undefined, |t| Value::Str(t.to_string()));
        match path {
            "name" => text(Some(&self.name)),
            "type" => text(Some(self.kind)),
            "sendid" => text(self.sendid.as_deref()),
            "origin" => text(self.origin.as_deref()),
            "origintype" => text(self.origin.is_some().then_some(SCXML_PROCESSOR)),
            "invokeid" => text(self.invokeid.as_deref()),
            "data" => match &self.data {
                Data::None => Value::Undefined,
                Data::Fields(f) => Value::Object(format!("{f:?}")),
                Data::Whole(v) => v.clone(),
            },
            _ => match (path.strip_prefix("data."), &self.data) {
                (Some(name), Data::Fields(f)) => f
                    .iter()
                    .find(|(n, _)| n == name)
                    .map_or(Value::Undefined, |(_, v)| v.clone()),
                _ => Value::Undefined,
            },
        }
    }
}

/// Where an `<invoke>` has the document of its session from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Source {
    /// The `src`, or the `srcexpr`.
    Uri(Arg),
    /// The children of its `<content>` as a value, or its `expr`.
    Markup(Arg),
}

/// An `<invoke>` of a state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Invocation {
    pub state: String,
    pub invoke_type: Option<Arg>,
    pub source: Source,
    /// The `id`, or the `idlocation` as an expression.
    pub id: Option<Arg>,
    pub autoforward: bool,
    /// The `namelist` and `<param>` children.
    pub fields: Vec<(String, String)>,
    /// The `<finalize>`: the location and the expression of each `<assign>`.
    pub finalize: Vec<(String, String)>,
}

/// What the host reads from a document before it starts: how it binds its
/// data, its name, its data items, the `<donedata>` of its final states and
/// the invocations of its states, in document order.
/// Both runners read it from the text [`Document::text`] writes, so that the
/// driver of the generated modules is given no chart.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Document {
    pub late: bool,
    pub name: String,
    /// Each item's state, empty for the document's own, its id and its
    /// `expr`.
    pub data: Vec<(String, String, Option<String>)>,
    /// Each final state with a `<donedata>`, and what it carries with the
    /// event `done.state.<id>` of the state above it.
    pub done: Vec<(String, String, Payload)>,
    pub invokes: Vec<Invocation>,
}

/// `text` with each run of white space as one space: what the lines of
/// [`Document::text`] hold, and what names a document among the sources of
/// [`drive`].
pub fn collapsed(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The two cells of an attribute, and back.
fn arg_cells(arg: Option<&Arg>) -> String {
    match arg {
        None => "none\t".to_string(),
        Some(Arg::Value(v)) => format!("value\t{}", collapsed(v)),
        Some(Arg::Expr(e)) => format!("expr\t{}", collapsed(e)),
    }
}

fn arg_of(cells: &[&str]) -> Option<Arg> {
    match cells[0] {
        "value" => Some(Arg::Value(cells[1].to_string())),
        "expr" => Some(Arg::Expr(cells[1].to_string())),
        _ => None,
    }
}

fn pairs(cells: &[&str]) -> Vec<(String, String)> {
    cells
        .chunks(2)
        .map(|c| (c[0].to_string(), c[1].to_string()))
        .collect()
}

impl Document {
    pub fn text(&self) -> String {
        let clean = collapsed;
        let cells = |list: &[(String, String)]| -> String {
            list.iter()
                .map(|(n, e)| format!("\t{n}\t{}", clean(e)))
                .collect()
        };
        let mut out = format!("scxml\t{}\t{}\n", self.late, clean(&self.name));
        for (state, id, expr) in &self.data {
            out.push_str(&match expr {
                Some(e) => format!("data\t{state}\t{id}\t{}\n", clean(e)),
                None => format!("data\t{state}\t{id}\n"),
            });
        }
        for (state, event, payload) in &self.done {
            out.push_str(&match payload {
                Payload::Fields(fields) => {
                    format!("done\t{state}\t{event}\tfields{}\n", cells(fields))
                }
                Payload::Expr(e) => format!("done\t{state}\t{event}\texpr\t{}\n", clean(e)),
                Payload::Inline(t) => format!("done\t{state}\t{event}\tinline\t{}\n", clean(t)),
            });
        }
        for i in &self.invokes {
            let (from, source) = match &i.source {
                Source::Uri(a) => ("uri", a),
                Source::Markup(a) => ("markup", a),
            };
            out.push_str(&format!(
                "invoke\t{}\t{}\t{from}\t{}\t{}\t{}\t{}{}{}\n",
                i.state,
                arg_cells(i.invoke_type.as_ref()),
                arg_cells(Some(source)),
                arg_cells(i.id.as_ref()),
                i.autoforward,
                i.fields.len(),
                cells(&i.fields),
                cells(&i.finalize),
            ));
        }
        out
    }

    pub fn read(text: &str) -> Document {
        let mut doc = Document::default();
        for line in text.lines() {
            let cells: Vec<&str> = line.split('\t').collect();
            let own = |at: usize| cells.get(at).copied().unwrap_or_default().to_string();
            match cells[0] {
                "scxml" => {
                    doc.late = own(1) == "true";
                    doc.name = own(2);
                }
                "data" => doc
                    .data
                    .push((own(1), own(2), cells.get(3).map(|e| (*e).to_string()))),
                "done" => doc.done.push((
                    own(1),
                    own(2),
                    match cells[3] {
                        "expr" => Payload::Expr(own(4)),
                        "inline" => Payload::Inline(own(4)),
                        _ => Payload::Fields(pairs(&cells[4..])),
                    },
                )),
                "invoke" => {
                    let source = arg_of(&cells[5..]).expect("a source");
                    let fields = 11 + 2 * cells[10].parse::<usize>().expect("a count");
                    doc.invokes.push(Invocation {
                        state: own(1),
                        invoke_type: arg_of(&cells[2..]),
                        source: match cells[4] {
                            "uri" => Source::Uri(source),
                            _ => Source::Markup(source),
                        },
                        id: arg_of(&cells[7..]),
                        autoforward: cells[9] == "true",
                        fields: pairs(&cells[11..fields]),
                        finalize: pairs(&cells[fields..]),
                    });
                }
                other => panic!("a line of kind {other:?}"),
            }
        }
        doc
    }
}

/// An event a `<send>` with a delay holds back.
#[derive(Debug)]
struct Delayed {
    due: u64,
    sendid: Option<String>,
    target: String,
    event: Fields,
}

/// Why an element of a block failed: the error event it raises.
struct Failure {
    event: &'static str,
    sendid: Option<String>,
}

const EXECUTION: Failure = Failure {
    event: "error.execution",
    sendid: None,
};

/// The caller of one run: its variables, its queues and its clock.
#[derive(Debug, Default)]
pub struct Host {
    doc: Document,
    vars: BTreeMap<String, Value>,
    /// The states whose data is bound, for a document that binds late.
    bound: BTreeSet<String>,
    active: BTreeSet<String>,
    /// `_event`.
    current: Option<Fields>,
    /// Whether an engine is selecting for the event of `current`.
    selecting: bool,
    /// The internal events that carry more than their name, oldest first.
    /// An engine's internal event is a name, so the host finds an event's
    /// fields by it.
    pending: Vec<Fields>,
    external: VecDeque<Fields>,
    /// The sends to another session, each with its address.
    outbox: Vec<(String, Fields)>,
    /// The addresses of the other sessions this one reaches.
    reach: BTreeSet<String>,
    delayed: Vec<Delayed>,
    /// The values the `<invoke>` of this session gives its data.
    given: BTreeMap<String, Value>,
    /// The states exited in the macrostep, and those entered and not exited.
    exited: BTreeSet<String>,
    entered: BTreeSet<String>,
    /// Milliseconds since the run started.
    now: u64,
    sent: usize,
    invoked: usize,
    /// What the engine asked and did since the macrostep started.
    trace: Vec<String>,
}

/// What an `<invoke>` starts: the name of its document among the sources,
/// the id of the invocation and the data it gives.
struct Start {
    source: String,
    id: String,
    given: BTreeMap<String, Value>,
}

impl Host {
    fn new(doc: Document, given: BTreeMap<String, Value>) -> Host {
        Host {
            doc,
            given,
            ..Host::default()
        }
    }

    /// Evaluate the arguments of an `<invoke>`.
    fn invoke(&mut self, invocation: &Invocation) -> Result<Start, Failure> {
        let id = match &invocation.id {
            Some(Arg::Value(id)) => id.clone(),
            generated => {
                self.invoked += 1;
                let id = format!("{}.{}", invocation.state, self.invoked);
                if let Some(Arg::Expr(location)) = generated {
                    self.assign(location, Value::Str(id.clone()))?;
                }
                id
            }
        };
        if let Some(t) = &invocation.invoke_type {
            let t = self.arg(t)?;
            if t != "scxml" && t.trim_end_matches('/') != SCXML_SESSION.trim_end_matches('/') {
                return Err(EXECUTION);
            }
        }
        let (Source::Uri(source) | Source::Markup(source)) = &invocation.source;
        let source = collapsed(&self.arg(source)?);
        let given = match self.data(&Payload::Fields(invocation.fields.clone())) {
            (_, true) => return Err(EXECUTION),
            (Data::Fields(fields), false) => fields.into_iter().collect(),
            _ => BTreeMap::new(),
        };
        Ok(Start { source, id, given })
    }

    /// Take the oldest external event as `_event`, for the engine to select
    /// for.
    fn next_external(&mut self) -> Option<Fields> {
        let event = self.external.pop_front()?;
        self.current = Some(event.clone());
        self.selecting = true;
        Some(event)
    }

    /// Queue the error of an element no engine runs, an `<invoke>` or a
    /// `<finalize>`, ahead of the external events: the engine is between two
    /// macrosteps, and takes an internal event as the next one it is given.
    fn fail_between_steps(&mut self, failure: Failure) {
        self.external.push_front(Fields {
            sendid: failure.sendid,
            ..Fields::internal(failure.event)
        });
    }

    /// Run a `<finalize>` for the event taken.
    fn finalize(&mut self, assigns: &[(String, String)]) {
        for (location, expr) in assigns {
            let done = self
                .read(expr)
                .and_then(|value| self.assign(location, value));
            if let Err(failure) = done {
                self.fail_between_steps(failure);
                return;
            }
        }
    }

    /// The value of the variable or system variable `name`; one never
    /// declared is undefined.
    fn variable(&self, name: &str) -> Value {
        match name {
            "_sessionid" => Value::Str("session".to_string()),
            "_name" => Value::Str(self.doc.name.clone()),
            "_ioprocessors" => Value::Object("the I/O processors".to_string()),
            "_ioprocessors.scxml.location" => Value::Str(OWN_ADDRESS.to_string()),
            "_event" => self
                .current
                .as_ref()
                .map_or(Value::Undefined, |e| Value::Object(format!("{e:?}"))),
            _ => match name.strip_prefix("_event.") {
                Some(path) => self
                    .current
                    .as_ref()
                    .map_or(Value::Undefined, |e| e.field(path)),
                None => self.vars.get(name).cloned().unwrap_or(Value::Undefined),
            },
        }
    }

    /// The value of `text`, or why it has none: a text this model cannot
    /// read, as a data model refuses an expression that raises an error.
    fn value(&self, text: &str, active: &dyn Fn(&str) -> bool) -> Result<Value, String> {
        parse(text).map(|expr| self.eval(&expr, active))
    }

    /// Answer the guard `text`, asked for the event named `event` with the
    /// states `active` tells.
    pub fn guard(
        &mut self,
        text: &str,
        event: Option<&str>,
        active: &dyn Fn(&str) -> bool,
    ) -> Result<bool, String> {
        let answer = match event {
            // An eventless transition: `_event` is still the last event's.
            None => self.value(text, active).map(|v| v.truthy()),
            Some(_) if self.selecting => self.value(text, active).map(|v| v.truthy()),
            Some(name) => {
                let fields = self.internal(name);
                let last = self.current.replace(fields);
                let answer = self.value(text, active).map(|v| v.truthy());
                self.current = last;
                answer
            }
        };
        self.trace
            .push(format!("asks {text:?} for {event:?}: {answer:?}"));
        answer
    }

    /// The fields of the internal event an engine names.
    fn internal(&self, name: &str) -> Fields {
        self.pending
            .iter()
            .find(|e| e.name == name)
            .cloned()
            .unwrap_or_else(|| Fields::internal(name))
    }

    fn eval(&self, expr: &Expr, active: &dyn Fn(&str) -> bool) -> Value {
        match expr {
            Expr::Lit(v) => v.clone(),
            Expr::Var(name) => self.variable(name),
            Expr::In(id) => Value::Bool(active(id)),
            Expr::List(items) => Value::List(items.iter().map(|i| self.eval(i, active)).collect()),
            Expr::Not(inner) => Value::Bool(!self.eval(inner, active).truthy()),
            Expr::Sum(a, b) => match (self.eval(a, active), self.eval(b, active)) {
                (Value::Int(x), Value::Int(y)) => {
                    x.checked_add(y).map_or(Value::Undefined, Value::Int)
                }
                (Value::List(mut x), Value::List(y)) => {
                    x.extend(y);
                    Value::List(x)
                }
                (Value::Str(x), y) => Value::Str(format!("{x}{}", text_of(&y))),
                (x, Value::Str(y)) => Value::Str(format!("{}{y}", text_of(&x))),
                _ => Value::Undefined,
            },
            Expr::StartsWith(a, b) => {
                let (text, start) = (self.eval(a, active), self.eval(b, active));
                Value::Bool(text_of(&text).starts_with(&text_of(&start)))
            }
            Expr::Cmp(a, op, b) => {
                let (x, y) = (self.eval(a, active), self.eval(b, active));
                let holds = match op {
                    Op::Eq => x == y,
                    Op::Ne => x != y,
                    _ => match (x, y) {
                        (Value::Int(x), Value::Int(y)) => match op {
                            Op::Lt => x < y,
                            Op::Le => x <= y,
                            Op::Gt => x > y,
                            _ => x >= y,
                        },
                        _ => false,
                    },
                };
                Value::Bool(holds)
            }
        }
    }

    /// Run the actions of the microstep `micro`, and say what the engine must
    /// be told before it goes on.
    ///
    /// Each action sees the states active when it runs (section 3.13): a
    /// state leaves them after its `onexit` and joins them before its
    /// `onentry`, so `In()` in content is not answered from the configuration
    /// after the microstep. A failed element ends its block (section 4.9).
    pub fn run(&mut self, micro: &Microstep) -> Told {
        self.trace.push(format!("{micro:?}"));
        let mut told = Told::default();
        for state in &micro.exited {
            self.entered.remove(state);
            self.exited.insert(state.clone());
        }
        self.entered.extend(micro.entered.iter().cloned());
        let external = std::mem::take(&mut self.selecting);
        if let Some(name) = &micro.event
            && !external
        {
            let fields = self.internal(name);
            if let Some(at) = self.pending.iter().position(|e| *e == fields) {
                self.pending.remove(at);
            }
            self.current = Some(fields);
        }
        if self.bound.insert(String::new()) {
            self.bind("", 0, &mut told);
            if !self.doc.late {
                let states: Vec<String> = self.doc.data.iter().map(|d| d.0.clone()).collect();
                for state in states {
                    if self.bound.insert(state.clone()) {
                        self.bind(&state, 0, &mut told);
                    }
                }
            }
        }
        let mut leaving: VecDeque<&String> = micro
            .exited
            .iter()
            .filter(|s| self.active.contains(*s))
            .collect();
        let mut entering: VecDeque<&String> = micro.entered.iter().collect();
        let mut inside: Option<&String> = None;
        let mut failed: Option<(Phase, &String)> = None;
        for (index, step) in micro.steps.iter().enumerate() {
            let content = step.phase == Phase::Transition
                && inside.is_none()
                && micro.sources.contains(&step.state);
            let exit = step.phase == Phase::Exit && leaving.contains(&&step.state);
            while let Some(state) = leaving.pop_front() {
                if exit && *state == step.state {
                    leaving.push_front(state);
                    break;
                }
                self.active.remove(state);
            }
            if !exit && !content && inside != Some(&step.state) {
                // The states up to the owner of the action are entered; all
                // of them for the `onexit` of a final state that halts.
                let all = step.phase == Phase::Exit;
                while all || entering.contains(&&step.state) {
                    self.leave_entry(inside, index, &mut told);
                    inside = entering.pop_front();
                    let Some(state) = inside else { break };
                    self.enter(state, index, &mut told);
                    if *state == step.state && !all {
                        break;
                    }
                }
            }
            if failed == Some((step.phase, &step.state)) {
                told.skipped.push(index);
                continue;
            }
            failed = None;
            let queued = queued_by_the_engine(&step.act);
            let mut raised = Vec::new();
            let result = self.act(&step.act, queued, &mut raised, &mut told.refused);
            told.raised.extend(raised.into_iter().map(|e| (index, e)));
            if let Err(failure) = result {
                told.raised.push((index, self.fail(failure)));
                told.skipped.push(index);
                failed = Some((step.phase, &step.state));
            }
        }
        let end = micro.steps.len();
        for state in leaving {
            self.active.remove(state);
        }
        self.leave_entry(inside, end, &mut told);
        for state in entering {
            self.enter(state, end, &mut told);
            self.leave_entry(Some(state), end, &mut told);
        }
        told
    }

    /// Enter `state` before the action at `index`: it is active, and data it
    /// declares is bound when the document binds late.
    fn enter(&mut self, state: &str, index: usize, told: &mut Told) {
        self.active.insert(state.to_string());
        if self.bound.insert(state.to_string()) {
            self.bind(state, index, told);
        }
    }

    /// Bind the data items of `state`, empty for the document's own; an item
    /// with an expression that fails is declared with no value.
    fn bind(&mut self, state: &str, index: usize, told: &mut Told) {
        for (owner, id, expr) in self.doc.data.clone() {
            if owner != state {
                continue;
            }
            let given = self.given.get(&id).filter(|_| state.is_empty()).cloned();
            let value = match expr {
                _ if given.is_some() => given.unwrap_or(Value::Undefined),
                None => Value::Undefined,
                Some(text) => self.read(&text).unwrap_or_else(|failure| {
                    told.between.push((index, self.fail(failure)));
                    Value::Undefined
                }),
            };
            self.vars.insert(id, value);
        }
    }

    /// The entry of `state` is over: what its `<donedata>` carries is
    /// evaluated, before the engine's event `done.state.<id>`.
    fn leave_entry(&mut self, state: Option<&String>, index: usize, told: &mut Told) {
        let found = self
            .doc
            .done
            .iter()
            .find(|(s, _, _)| Some(s) == state)
            .cloned();
        let Some((_, event, payload)) = found else {
            return;
        };
        let (data, failed) = self.data(&payload);
        if failed {
            told.between.push((index, self.fail(EXECUTION)));
        }
        self.pending.push(Fields {
            data,
            ..Fields::internal(&event)
        });
    }

    /// The name of the event a failure raises, its fields kept for `_event`.
    fn fail(&mut self, failure: Failure) -> String {
        let name = failure.event.to_string();
        if failure.sendid.is_some() {
            self.pending.push(Fields {
                sendid: failure.sendid,
                ..Fields::internal(&name)
            });
        }
        name
    }

    /// The value of `text` in the states active now.
    fn read(&self, text: &str) -> Result<Value, Failure> {
        self.value(text, &|id: &str| self.active.contains(id))
            .map_err(|_| EXECUTION)
    }

    /// The text of an attribute written as a value or as an expression.
    fn arg(&self, arg: &Arg) -> Result<String, Failure> {
        match arg {
            Arg::Value(v) => Ok(v.clone()),
            Arg::Expr(e) => match self.read(e)? {
                Value::Undefined => Err(EXECUTION),
                v => Ok(text_of(&v)),
            },
        }
    }

    /// Assign to a declared variable; a system variable, a path below one
    /// and a name never declared are no location.
    fn assign(&mut self, location: &str, value: Value) -> Result<(), Failure> {
        match self.vars.get_mut(location) {
            Some(slot) => {
                *slot = value;
                Ok(())
            }
            None => Err(EXECUTION),
        }
    }

    /// The data of `payload`, and whether a part of it failed, which it then
    /// leaves out.
    fn data(&self, payload: &Payload) -> (Data, bool) {
        match payload {
            Payload::Fields(fields) => {
                let mut failed = false;
                let mut read = Vec::new();
                for (name, expr) in fields {
                    match self.read(expr) {
                        // A location never declared, or a path of none.
                        Ok(Value::Undefined) if !self.vars.contains_key(expr) => failed = true,
                        Ok(value) => read.push((name.clone(), value)),
                        Err(_) => failed = true,
                    }
                }
                let data = if read.is_empty() {
                    Data::None
                } else {
                    Data::Fields(read)
                };
                (data, failed)
            }
            Payload::Expr(text) => match self.read(text) {
                Ok(value) => (Data::Whole(value), false),
                Err(_) => (Data::None, true),
            },
            Payload::Inline(text) => {
                let text = text.split_whitespace().collect::<Vec<_>>().join(" ");
                let value = text.parse().map_or(Value::Str(text), Value::Int);
                (Data::Whole(value), false)
            }
        }
    }

    /// Run one action, the internal events it raises pushed on `raised`
    /// unless it is `queued` by the engine.
    fn act(
        &mut self,
        act: &Act,
        queued: bool,
        raised: &mut Vec<String>,
        refused: &mut Option<String>,
    ) -> Result<(), Failure> {
        match act {
            Act::Assign { location, expr } => {
                let value = self.read(expr)?;
                self.assign(location, value)
            }
            Act::AssignInline { location, text } => self.assign(location, Value::Str(text.clone())),
            Act::Raise(event) => {
                if !queued {
                    raised.push(event.clone());
                }
                Ok(())
            }
            Act::Send(send) => self.send(send, queued, raised),
            Act::Cancel(sendid) => {
                let id = self.arg(sendid)?;
                self.delayed.retain(|d| d.sendid.as_ref() != Some(&id));
                Ok(())
            }
            Act::If {
                branches,
                otherwise,
            } => {
                let mut taken = otherwise;
                for (cond, acts) in branches {
                    // Section 5.9.1: a condition that fails is false, and
                    // the error is raised.
                    match self.read(cond) {
                        Ok(value) if value.truthy() => {
                            taken = acts;
                            break;
                        }
                        Ok(_) => {}
                        Err(failure) => raised.push(self.fail(failure)),
                    }
                }
                for inner in taken {
                    self.act(inner, false, raised, refused)?;
                }
                Ok(())
            }
            Act::Foreach {
                array,
                item,
                index,
                actions,
            } => {
                // Section 4.6.2: the items are those of a copy, a variable
                // not declared is declared, and an error ends the loop.
                let Value::List(items) = self.read(array)? else {
                    return Err(EXECUTION);
                };
                let variable = |name: &String| {
                    let plain = !name.starts_with('_') && !name.contains('.');
                    (plain && is_location(name)).then(|| name.clone())
                };
                let item = variable(item).ok_or(EXECUTION)?;
                for (at, value) in items.into_iter().enumerate() {
                    self.vars.insert(item.clone(), value);
                    if let Some(index) = index {
                        let at = i64::try_from(at).map_err(|_| EXECUTION)?;
                        self.vars.insert(index.clone(), Value::Int(at));
                    }
                    for inner in actions {
                        self.act(inner, false, raised, refused)?;
                    }
                }
                Ok(())
            }
            Act::Log => Ok(()),
            Act::Other(what) => {
                refused.get_or_insert_with(|| what.clone());
                Ok(())
            }
        }
    }

    /// Run a `<send>`: evaluate its arguments now, refuse what the host does
    /// not reach, and queue the event or hold it back for its delay.
    fn send(&mut self, send: &Send, queued: bool, raised: &mut Vec<String>) -> Result<(), Failure> {
        let sendid = match &send.id {
            None => None,
            Some(Arg::Value(id)) => Some(id.clone()),
            Some(Arg::Expr(location)) => {
                self.sent += 1;
                let id = format!("send.{}", self.sent);
                self.assign(location, Value::Str(id.clone()))?;
                Some(id)
            }
        };
        let because = |event: &'static str| Failure {
            event,
            sendid: sendid.clone(),
        };
        let arg = |arg: &Option<Arg>| match arg {
            None => Ok(None),
            Some(a) => self
                .arg(a)
                .map(Some)
                .map_err(|_| because("error.execution")),
        };
        let name = self
            .arg(&send.event)
            .map_err(|_| because("error.execution"))?;
        let target = arg(&send.target)?;
        let send_type = arg(&send.send_type)?;
        let delay = match arg(&send.delay)? {
            None => 0,
            Some(text) => milliseconds(&text).ok_or_else(|| because("error.execution"))?,
        };
        let (data, failed) = self.data(&send.payload);
        if failed || send_type.is_some_and(|t| t != SCXML_PROCESSOR) {
            return Err(because("error.execution"));
        }
        let target = target.unwrap_or_else(|| OWN_ADDRESS.to_string());
        let internal = target == "#_internal";
        if !internal && target != OWN_ADDRESS && !self.reach.contains(&target) {
            let known = target == PARENT || target.starts_with("#_scxml_");
            return Err(because(if known {
                "error.communication"
            } else {
                "error.execution"
            }));
        }
        let event = Fields {
            kind: if internal { "internal" } else { "external" },
            sendid: sendid.clone(),
            origin: (!internal).then(|| OWN_ADDRESS.to_string()),
            data,
            ..Fields::internal(&name)
        };
        if internal {
            if event != Fields::internal(&name) {
                self.pending.push(event);
            }
            if !queued {
                raised.push(name);
            }
        } else if delay == 0 {
            self.outbox.push((target, event));
        } else {
            self.delayed.push(Delayed {
                due: self.now + delay,
                sendid,
                target,
                event,
            });
        }
        Ok(())
    }
}

/// Whether an engine queues the event of the top-level action `act` itself:
/// a `<raise>`, and a `<send>` to `#_internal` whose event is a value, with
/// no delay and no other type than the SCXML Event I/O Processor's.
fn queued_by_the_engine(act: &Act) -> bool {
    match act {
        Act::Raise(_) => true,
        Act::Send(send) => {
            matches!(send.event, Arg::Value(_))
                && matches!(&send.target, Some(Arg::Value(t)) if t == "#_internal")
                && match &send.send_type {
                    None => true,
                    Some(Arg::Value(t)) => t == SCXML_PROCESSOR,
                    Some(Arg::Expr(_)) => false,
                }
                && send.delay.is_none()
        }
        _ => false,
    }
}

/// The milliseconds of a CSS2 time, the form section 6.2.2 gives a delay: a
/// number with `s` or `ms`.
pub fn milliseconds(text: &str) -> Option<u64> {
    let (number, unit) = match text.strip_suffix("ms") {
        Some(n) => (n, 1),
        None => (text.strip_suffix('s')?, 1000),
    };
    let (whole, part) = number.split_once('.').unwrap_or((number, ""));
    let digits = |t: &str| t.chars().all(|c| c.is_ascii_digit());
    if !digits(whole) || !digits(part) || (whole.is_empty() && part.is_empty()) {
        return None;
    }
    let mut total = whole.parse::<u64>().unwrap_or(0).checked_mul(unit)?;
    let mut place = unit;
    for c in part.chars() {
        place /= 10;
        total += u64::from(c.to_digit(10)?) * place;
    }
    Some(total)
}

/// The configuration an engine rests in after a macrostep.
#[derive(Debug)]
pub struct Rest {
    pub halted: bool,
    /// The ids of the active states, and of the atomic ones.
    pub active: Vec<String>,
    pub leaves: Vec<String>,
}

/// One session of either engine, its guards answered and its actions run by
/// the host it was built with.
pub trait Engine {
    /// Take the external event of this name, or enter the chart when there
    /// is none yet, to the end of the macrostep; `Err` holds the refusal of
    /// the engine or the host.
    fn macrostep(&mut self, event: Option<&str>) -> Result<Rest, String>;
}

/// A host both the guards and the actions of an engine reach.
pub type Shared = Arc<Mutex<Host>>;

/// The host, also after a panic elsewhere: its test has failed already.
pub fn lock(host: &Shared) -> MutexGuard<'_, Host> {
    host.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The documents of a run, each under the name an `<invoke>` finds it by, a
/// URI or its markup with its white space collapsed; the first is the
/// document of the run and has none.
pub fn sources_text(sources: &[(String, Document)]) -> String {
    sources
        .iter()
        .map(|(name, doc)| format!("source\t{name}\n{}", doc.text()))
        .collect()
}

fn read_sources(text: &str) -> Vec<(String, Document)> {
    text.split("source\t")
        .skip(1)
        .map(|part| {
            let (name, doc) = part.split_once('\n').expect("a source has its name's line");
            (name.to_string(), Document::read(doc))
        })
        .collect()
}

/// An invocation that runs: the state that made it, its id, its session and
/// what is done with the events that pass.
struct Running {
    state: String,
    id: String,
    session: usize,
    autoforward: bool,
    finalize: Vec<(String, String)>,
}

struct Session<'e> {
    host: Shared,
    engine: Box<dyn Engine + 'e>,
    /// The session that invoked it, and the id of the invocation.
    parent: Option<(usize, String)>,
    children: Vec<Running>,
    /// Whether it halted or was cancelled.
    over: bool,
    rest: Rest,
}

/// What gives an engine for the document at a place, its host given.
pub type Opener<'e> = dyn Fn(usize, Shared) -> Box<dyn Engine + 'e> + 'e;

/// The sessions of one run.
struct Sessions<'s, 'e> {
    sources: Vec<(String, Document)>,
    start: &'s Opener<'e>,
    all: Vec<Session<'e>>,
    now: u64,
    trace: Vec<String>,
}

/// Run the documents of `text`, which [`sources_text`] wrote, from the first
/// one to its final state, and say how the run ended: `pass` when that state
/// is `pass`. `start` gives an engine for the document at a place.
///
/// Beside the answer it gives the trace of the run: for each session, by its
/// place in the order they started, the conditions it was asked with their
/// answers, its microsteps as [`Microstep`] holds them and the configuration
/// each macrostep ends in, one line each.
pub fn drive(text: &str, start: &Opener<'_>) -> Run {
    let mut sessions = Sessions {
        sources: read_sources(text),
        start,
        all: Vec::new(),
        now: 0,
        trace: Vec::new(),
    };
    let answer = sessions
        .run()
        .unwrap_or_else(|what| format!("refused: {what}"));
    Run {
        answer,
        trace: sessions.trace,
    }
}

/// How a run ended, and what each engine did on the way.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Run {
    pub answer: String,
    pub trace: Vec<String>,
}

impl Run {
    /// The run as text: the answer, then the trace, a line each. A line of
    /// the trace is written by `Debug`, so it holds no line break.
    pub fn text(&self) -> String {
        std::iter::once(&self.answer)
            .chain(&self.trace)
            .map(|line| format!("{line}\n"))
            .collect()
    }

    /// What [`Run::text`] wrote.
    pub fn read(text: &str) -> Run {
        let mut lines = text.lines().map(str::to_string);
        Run {
            answer: lines.next().unwrap_or_default(),
            trace: lines.collect(),
        }
    }
}

impl Sessions<'_, '_> {
    fn run(&mut self) -> Result<String, String> {
        self.open(0, None, BTreeMap::new())?;
        for _ in 0..MAX_EVENTS {
            let rest = &self.all[0].rest;
            if rest.halted {
                let ended = |id: &str| rest.active.iter().any(|a| a == id);
                return Ok(if ended("pass") {
                    "pass".to_string()
                } else if ended("fail") {
                    "fail".to_string()
                } else {
                    format!("halts in {}", rest.active.join(","))
                });
            }
            if !self.step()? {
                let leaves = self.all[0].rest.leaves.join(",");
                return Ok(format!("waits in {leaves} with no event left"));
            }
        }
        Ok(format!("runs past {MAX_EVENTS} external events"))
    }

    /// Start a session on the source at `source` and enter its chart.
    fn open(
        &mut self,
        source: usize,
        parent: Option<(usize, String)>,
        given: BTreeMap<String, Value>,
    ) -> Result<usize, String> {
        let mut host = Host::new(self.sources[source].1.clone(), given);
        host.now = self.now;
        if parent.is_some() {
            host.reach.insert(PARENT.to_string());
        }
        let host = Arc::new(Mutex::new(host));
        let engine = (self.start)(source, Arc::clone(&host));
        let at = self.all.len();
        self.all.push(Session {
            host,
            engine,
            parent,
            children: Vec::new(),
            over: false,
            rest: Rest {
                halted: false,
                active: Vec::new(),
                leaves: Vec::new(),
            },
        });
        self.macrostep(at, None)?;
        Ok(at)
    }

    /// Give one session its next external event, the clock moved to the
    /// delayed send due first when no session has one; `false` when there is
    /// none left.
    fn step(&mut self) -> Result<bool, String> {
        loop {
            let waiting = (0..self.all.len())
                .find(|&at| !self.all[at].over && !lock(&self.all[at].host).external.is_empty());
            if let Some(at) = waiting {
                self.take(at)?;
                return Ok(true);
            }
            let first = (0..self.all.len())
                .filter(|&at| !self.all[at].over)
                .flat_map(|at| {
                    let host = lock(&self.all[at].host);
                    let due = |(place, d): (usize, &Delayed)| (d.due, at, place);
                    host.delayed.iter().enumerate().map(due).min()
                })
                .min();
            let Some((due, at, place)) = first else {
                return Ok(false);
            };
            self.now = due;
            for session in &self.all {
                lock(&session.host).now = due;
            }
            let delayed = lock(&self.all[at].host).delayed.remove(place);
            self.deliver(at, &delayed.target, delayed.event);
        }
    }

    /// One session takes its oldest external event. Before it selects, the
    /// `<finalize>` of the invocation the event came from runs, and each
    /// invocation that forwards is sent a copy (section 6.4.2, and
    /// `mainEventLoop` of Appendix D).
    fn take(&mut self, at: usize) -> Result<(), String> {
        let Some(event) = lock(&self.all[at].host).next_external() else {
            return Ok(());
        };
        let mut forward = Vec::new();
        for child in &self.all[at].children {
            if event.invokeid.as_ref() == Some(&child.id) {
                lock(&self.all[at].host).finalize(&child.finalize);
            }
            if child.autoforward && event.kind == "external" {
                forward.push(child.session);
            }
        }
        for to in forward {
            if !self.all[to].over {
                lock(&self.all[to].host).external.push_back(event.clone());
            }
        }
        self.macrostep(at, Some(&event.name))
    }

    /// Queue `event`, which the session `from` sends to `target`.
    fn deliver(&mut self, from: usize, target: &str, mut event: Fields) {
        let to = if target == OWN_ADDRESS {
            Some(from)
        } else if target == PARENT {
            self.all[from].parent.clone().map(|(parent, id)| {
                event.origin = Some(format!("#_{id}"));
                event.invokeid = Some(id);
                parent
            })
        } else {
            event.origin = Some(PARENT.to_string());
            let id = target.trim_start_matches("#_");
            let child = self.all[from].children.iter().find(|c| c.id == id);
            child.map(|c| c.session)
        };
        if let Some(to) = to
            && !self.all[to].over
        {
            lock(&self.all[to].host).external.push_back(event);
        }
    }

    /// Run a macrostep of the session `at`, and carry out what it leaves the
    /// caller: its sends to other sessions, the end of the invocations whose
    /// state it exited, and the invocations of the states it entered and did
    /// not exit, in document order (section 3.13).
    fn macrostep(&mut self, at: usize, event: Option<&str>) -> Result<(), String> {
        let ran = self.all[at].engine.macrostep(event);
        let did = std::mem::take(&mut lock(&self.all[at].host).trace);
        let ended = format!("{ran:?}");
        self.trace.push(format!("{at} takes {event:?}"));
        let lines = did.iter().chain([&ended]);
        self.trace.extend(lines.map(|line| format!("{at} {line}")));
        let rest = ran?;
        let halted = rest.halted;
        self.all[at].rest = rest;
        let (sent, exited, entered, invokes) = {
            let mut host = lock(&self.all[at].host);
            (
                std::mem::take(&mut host.outbox),
                std::mem::take(&mut host.exited),
                std::mem::take(&mut host.entered),
                host.doc.invokes.clone(),
            )
        };
        for (target, event) in sent {
            self.deliver(at, &target, event);
        }
        let (ended, running): (Vec<_>, Vec<_>) = std::mem::take(&mut self.all[at].children)
            .into_iter()
            .partition(|c| halted || exited.contains(&c.state));
        self.all[at].children = running;
        for child in ended {
            lock(&self.all[at].host)
                .reach
                .remove(&format!("#_{}", child.id));
            self.stop(child.session);
        }
        if halted {
            if let Some((_, id)) = self.all[at].parent.clone() {
                let done = Fields::internal(&format!("done.invoke.{id}"));
                let done = Fields {
                    kind: "external",
                    ..done
                };
                self.deliver(at, PARENT, done);
            }
            self.stop(at);
            return Ok(());
        }
        for invocation in invokes.iter().filter(|i| entered.contains(&i.state)) {
            let started = lock(&self.all[at].host).invoke(invocation);
            let started = started.and_then(|start| {
                let found = self.sources.iter().position(|(n, _)| *n == start.source);
                found.map(|source| (source, start)).ok_or(EXECUTION)
            });
            let (source, start) = match started {
                Ok(found) => found,
                Err(failure) => {
                    lock(&self.all[at].host).fail_between_steps(failure);
                    continue;
                }
            };
            lock(&self.all[at].host)
                .reach
                .insert(format!("#_{}", start.id));
            let session = self.open(source, Some((at, start.id.clone())), start.given)?;
            self.all[at].children.push(Running {
                state: invocation.state.clone(),
                id: start.id,
                session,
                autoforward: invocation.autoforward,
                finalize: invocation.finalize.clone(),
            });
        }
        Ok(())
    }

    /// A session is over: it takes and sends no event any more, and neither
    /// do those it invoked.
    fn stop(&mut self, at: usize) {
        self.all[at].over = true;
        for child in std::mem::take(&mut self.all[at].children) {
            self.stop(child.session);
        }
    }
}

fn text_of(v: &Value) -> String {
    match v {
        Value::Int(n) => n.to_string(),
        Value::Str(s) => s.clone(),
        Value::Bool(b) => b.to_string(),
        Value::List(items) => items.iter().map(text_of).collect::<Vec<_>>().join(","),
        Value::Object(o) => o.clone(),
        Value::Undefined => "undefined".to_string(),
    }
}
