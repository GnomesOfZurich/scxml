//! The data model on the test side of the conformance runs: integer and
//! string variables, `+`, comparison, `In('id')`, `true` and `false`, the
//! expressions the suite's conformance stylesheet writes for the documents
//! this crate runs. The crate evaluates nothing itself; both runners answer
//! guards and run actions through this one model, so that a verdict that
//! differs between them comes from the engines and not from two models.
//!
//! The file is included by `tests/w3c_conformance.rs` and copied beside the
//! driver of the generated modules, which declares it as its module `model`.

use std::collections::BTreeMap;

/// A value of a variable or an expression.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Value {
    Int(i64),
    Str(String),
    Bool(bool),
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
    Not(Box<Expr>),
    Sum(Box<Expr>, Box<Expr>),
    Cmp(Box<Expr>, Op, Box<Expr>),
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
        } else if c.is_ascii_alphabetic() {
            let start = at;
            while at < chars.len() && (chars[at].is_ascii_alphanumeric() || chars[at] == '_') {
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
            Some(Token::Name(name)) => match name.as_str() {
                "true" => Ok(Expr::Lit(Value::Bool(true))),
                "false" => Ok(Expr::Lit(Value::Bool(false))),
                "undefined" => Ok(Expr::Lit(Value::Undefined)),
                NON_BOOLEAN => Err(format!("{NON_BOOLEAN} is a keyword, not a value")),
                "In" => {
                    let (Some(Token::Open), Some(Token::Str(id)), Some(Token::Close)) =
                        (self.next(), self.next(), self.next())
                    else {
                        return Err("In takes one quoted id".to_string());
                    };
                    Ok(Expr::In(id))
                }
                _ => Ok(Expr::Var(name)),
            },
            other => Err(format!("{other:?} where a value belongs")),
        }
    }
}

/// The condition the stylesheet writes for `conf:nonBoolean`: a keyword that
/// is no value, so that its evaluation fails.
pub const NON_BOOLEAN: &str = "return";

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

/// A location the model assigns to: a plain variable name.
pub fn is_location(text: &str) -> bool {
    matches!(parse(text), Ok(Expr::Var(_)))
}

/// What one action does, as the host runs it, read from either engine's
/// descriptor of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Act {
    Assign {
        location: String,
        expr: String,
    },
    /// A `<raise>`.
    Raise(String),
    /// A `<send>` to `#_internal` of an event named as a value.
    Internal(String),
    /// A `<send>` with no target, of an event named as a value: the event
    /// joins the session's external queue.
    External(String),
    /// An `<if>`: each condition with its actions, then the `<else>`
    /// actions.
    If {
        branches: Vec<(String, Vec<Act>)>,
        otherwise: Vec<Act>,
    },
    Log,
    /// An action this host does not run; a document holding one is not
    /// applicable, so a run that meets one is refused.
    Other(String),
}

/// What running actions produced beside the model's new values.
#[derive(Debug, Default)]
pub struct Effects {
    /// The internal events the host itself raised, which the engine does
    /// not queue: those of content below an `<if>`.
    pub raised: Vec<String>,
    /// The events for the external queue.
    pub external: Vec<String>,
    /// An action the host does not run, if one was met.
    pub refused: Option<String>,
}

/// The variables of one run.
#[derive(Debug, Default)]
pub struct Model {
    vars: BTreeMap<String, Value>,
}

impl Model {
    /// The model of a document's data items, each with its `expr` if it has
    /// one, in document order: the early binding, every item bound when the
    /// document starts.
    pub fn from_data(items: &[(String, Option<String>)]) -> Model {
        let mut model = Model::default();
        for (id, expr) in items {
            let value = match expr {
                Some(text) => model.value(text, &|_| false),
                None => Value::Undefined,
            };
            model.vars.insert(id.clone(), value);
        }
        model
    }

    /// The value of `text`; an expression this model cannot read is
    /// undefined.
    pub fn value(&self, text: &str, active: &dyn Fn(&str) -> bool) -> Value {
        match parse(text) {
            Ok(expr) => self.eval(&expr, active),
            Err(_) => Value::Undefined,
        }
    }

    /// Whether the condition `text` holds.
    pub fn holds(&self, text: &str, active: &dyn Fn(&str) -> bool) -> bool {
        self.value(text, active).truthy()
    }

    /// Whether the condition `text` holds, or why it cannot be evaluated: a
    /// text this model cannot read, as a data model refuses a condition that
    /// raises an error.
    pub fn condition(&self, text: &str, active: &dyn Fn(&str) -> bool) -> Result<bool, String> {
        parse(text).map(|expr| self.eval(&expr, active).truthy())
    }

    fn eval(&self, expr: &Expr, active: &dyn Fn(&str) -> bool) -> Value {
        match expr {
            Expr::Lit(v) => v.clone(),
            Expr::Var(name) => self.vars.get(name).cloned().unwrap_or(Value::Undefined),
            Expr::In(id) => Value::Bool(active(id)),
            Expr::Not(inner) => Value::Bool(!self.eval(inner, active).truthy()),
            Expr::Sum(a, b) => match (self.eval(a, active), self.eval(b, active)) {
                (Value::Int(x), Value::Int(y)) => {
                    x.checked_add(y).map_or(Value::Undefined, Value::Int)
                }
                (Value::Str(x), y) => Value::Str(format!("{x}{}", text_of(&y))),
                (x, Value::Str(y)) => Value::Str(format!("{}{y}", text_of(&x))),
                _ => Value::Undefined,
            },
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

    /// Run one action the engine handed over, at the top of its list: a
    /// top-level `<raise>` or send to `#_internal` the engine queues itself,
    /// so the host only notes nothing for it.
    pub fn run_top(&mut self, act: &Act, active: &dyn Fn(&str) -> bool, effects: &mut Effects) {
        match act {
            Act::Raise(_) | Act::Internal(_) => {}
            _ => self.run(act, active, effects),
        }
    }

    /// Run one action below an `<if>`, or a top-level one the engine leaves
    /// to the host.
    fn run(&mut self, act: &Act, active: &dyn Fn(&str) -> bool, effects: &mut Effects) {
        match act {
            Act::Assign { location, expr } => {
                let value = self.value(expr, active);
                self.vars.insert(location.clone(), value);
            }
            Act::Raise(event) | Act::Internal(event) => effects.raised.push(event.clone()),
            Act::External(event) => effects.external.push(event.clone()),
            Act::If {
                branches,
                otherwise,
            } => {
                let taken = branches
                    .iter()
                    .find(|(cond, _)| self.holds(cond, active))
                    .map_or(otherwise, |(_, acts)| acts);
                for inner in taken {
                    self.run(inner, active, effects);
                }
            }
            Act::Log => {}
            Act::Other(what) => {
                effects.refused.get_or_insert_with(|| what.clone());
            }
        }
    }
}

/// The answer of a run that halted: `pass` or `fail` when the final state
/// of that name is active.
pub fn halted(pass: bool, fail: bool, active: &[&str]) -> String {
    if pass {
        "pass".to_string()
    } else if fail {
        "fail".to_string()
    } else {
        format!("halts in {}", active.join(","))
    }
}

/// The answer of a run left in a stable configuration with no event to take.
pub fn waiting(leaves: &[&str]) -> String {
    format!("waits in {} with no event left", leaves.join(","))
}

/// The answer of a run that took `bound` external events and goes on.
pub fn ran_on(bound: usize) -> String {
    format!("runs past {bound} external events")
}

/// The answer of a run an engine or the host refused.
pub fn refused(what: &str) -> String {
    format!("refused: {what}")
}

fn text_of(v: &Value) -> String {
    match v {
        Value::Int(n) => n.to_string(),
        Value::Str(s) => s.clone(),
        Value::Bool(b) => b.to_string(),
        Value::Undefined => "undefined".to_string(),
    }
}
