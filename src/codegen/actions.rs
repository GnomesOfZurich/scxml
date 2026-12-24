//! The action descriptors of a generated module: the types, written once,
//! and the table of a chart's actions, laid out as `rustfmt` lays it out.
//!
//! Every text a descriptor holds is an entry of one table, `TEXT`, and every
//! list nested in a descriptor (the actions of an `<if>` branch or of a
//! `<foreach>`, the branches, the names and parameters of a `<send>`, the
//! parameters of a custom action) is a constant of its own, so that each
//! field of a descriptor is a short expression that never breaks.

use std::collections::HashMap;

use super::emit::ARRAY_WIDTH;
use super::names::escaped;
use crate::model::{Action, ActionKind, Content, ParamValue, SendMessage, ValueOrExpr};

/// The template of the descriptor types (`super::template`): rendered embedded into every
/// chart module before the engine, and shared, generic over the chart's `Tables`, into the
/// engine module.
pub(super) const TYPES: &str = r#"/// What an action of the chart does, as the chart's action table holds it: the
/// action kinds of the crate that generated this module, with the chart's texts.
/// The generated code runs no action; a caller matches on a descriptor to run
/// its own, so that inserting an action before it in the chart leaves the match
/// on the same action.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ActionKind$[$|<C: Tables>$] {
    /// `<raise>`: an internal event, whose name `Event::from_name` knows.
    Raise { event: &'static str },
    /// `<send>`: a message, with its target, type, id and delay.
    Send {
        message: SendMessage,
        target: Option<ValueOrExpr>,
        send_type: Option<ValueOrExpr>,
        id: Option<ValueOrExpr>,
        delay: Option<ValueOrExpr>,
    },
    /// `<assign>`: a location and its value.
    Assign {
        location: &'static str,
        value: Content,
    },
    /// `<log>`: a label and an expression.
    Log {
        label: Option<&'static str>,
        expr: Option<&'static str>,
    },
    /// `<cancel>`: the id of a sent event.
    Cancel { sendid: ValueOrExpr },
    /// `<if>`: the condition, the `Guard` its text names in the guard table,
    /// the actions it runs, then each `<elseif>` and the `<else>` actions.
    If {
        cond: &'static str,
        guard: Option<$[$|C::$]Guard>,
        actions: &'static [ActionKind$[$|<C>$]],
        else_ifs: &'static [ElseIf$[$|<C>$]],
        else_actions: Option<&'static [ActionKind$[$|<C>$]]>,
    },
    /// `<foreach>`: the array, the item and index names, and the actions
    /// run for each item.
    Foreach {
        array: &'static str,
        item: &'static str,
        index: Option<&'static str>,
        actions: &'static [ActionKind$[$|<C>$]],
    },
    /// `<script>`: its content.
    Script { content: &'static str },
    /// An element in another namespace: its name and its attributes.
    Custom {
        name: &'static str,
        params: &'static [(&'static str, &'static str)],
    },
}

/// A text that is either a value or an expression to evaluate.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueOrExpr {
    /// A value as written.
    Value(&'static str),
    /// An expression.
    Expr(&'static str),
}

/// The content of an `<assign>` or of a `<send>`.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Content {
    /// An expression.
    Expr(&'static str),
    /// Inline content, as written.
    Inline(&'static str),
}

/// What a `<send>` sends.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SendMessage {
    /// An event, with its namelist and parameters.
    Event {
        event: ValueOrExpr,
        namelist: &'static [&'static str],
        params: &'static [Param],
    },
    /// Content.
    Content(Content),
}

/// A `<param>` of a `<send>`.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Param {
    /// Its name.
    pub name: &'static str,
    /// Its value.
    pub value: ParamValue,
}

/// The value of a `<param>`.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParamValue {
    /// An expression.
    Expr(&'static str),
    /// A location.
    Location(&'static str),
}

/// An `<elseif>` branch of an `<if>`: its condition, the `Guard` its text
/// names, and its actions.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ElseIf$[$|<C: Tables>$] {
    /// The condition.
    pub cond: &'static str,
    /// The guard of the condition's text.
    pub guard: Option<$[$|C::$]Guard>,
    /// The actions it runs.
    pub actions: &'static [ActionKind$[$|<C>$]],
}

"#;

/// `rustfmt`'s default `struct_lit_width`: the widest body of a struct
/// literal it keeps on one line.
const STRUCT_LIT_WIDTH: usize = 18;

/// A struct literal: its path and its fields, each value a short
/// expression that never breaks.
struct Lit {
    path: String,
    fields: Vec<(&'static str, String)>,
}

impl Lit {
    /// The body on one line, `a: x, b: y`, when it is no wider than
    /// `struct_lit_width`.
    fn one_line(&self) -> Option<String> {
        let body = self
            .fields
            .iter()
            .map(|(f, v)| format!("{f}: {v}"))
            .collect::<Vec<_>>()
            .join(", ");
        (body.len() <= STRUCT_LIT_WIDTH).then(|| format!("{} {{ {body} }}", self.path))
    }

    /// The lines of the literal written over several lines, the first
    /// without indentation.
    fn lines(&self) -> Vec<String> {
        let mut lines = vec![format!("{} {{", self.path)];
        lines.extend(self.fields.iter().map(|(f, v)| format!("    {f}: {v},")));
        lines.push("}".to_string());
        lines
    }
}

/// The lines of `{lead} &[lits];`, a constant at the top level whose value
/// is a slice of struct literals, as rustfmt lays it out within `width`.
fn slice_const(lead: &str, lits: &[Lit], width: usize) -> Vec<String> {
    let ones: Vec<Option<String>> = lits.iter().map(Lit::one_line).collect();
    if ones.iter().all(Option::is_some) {
        let joined = ones
            .iter()
            .flatten()
            .cloned()
            .collect::<Vec<_>>()
            .join(", ");
        let line = format!("{lead} &[{joined}];");
        if (lits.len() <= 1 || joined.len() <= ARRAY_WIDTH) && line.len() <= width {
            return vec![line];
        }
    }
    if let ([lit], [None]) = (lits, ones.as_slice()) {
        // A lone literal over several lines is hugged: `&[Path {` .. `}];`.
        let mut lines = lit.lines();
        lines[0] = format!("{lead} &[{}", lines[0]);
        if let Some(last) = lines.last_mut() {
            *last = "}];".to_string();
        }
        return lines;
    }
    let mut lines = vec![format!("{lead} &[")];
    for (lit, one) in lits.iter().zip(&ones) {
        match one {
            Some(one) if 4 + one.len() < width => lines.push(format!("    {one},")),
            _ => {
                let inner = lit.lines();
                let last = inner.len() - 1;
                for (n, l) in inner.into_iter().enumerate() {
                    let comma = if n == last { "," } else { "" };
                    lines.push(format!("    {l}{comma}"));
                }
            }
        }
    }
    lines.push("];".to_string());
    lines
}

/// The tables of a chart's action descriptors: the texts, the nested lists
/// and `ACTIONS`.
pub(super) struct Descriptors<'g> {
    /// The first position in the guard table of each condition, without the
    /// white space around it; the position names a `Guard` variant.
    guards: HashMap<&'g str, usize>,
    /// Every text, in order of first use.
    texts: Vec<String>,
    /// The position of each text in `texts`.
    text_at: HashMap<String, usize>,
    /// The nested lists, each a constant: its name, its type and its
    /// literals.
    nested: Vec<(String, &'static str, Vec<Lit>)>,
    /// The lists of plain items (names, custom parameters): name, type,
    /// items.
    plain: Vec<(String, &'static str, Vec<String>)>,
    /// The messages of `<send>` elements that send an event, each a
    /// constant: its name and its literal.
    messages: Vec<(String, Lit)>,
    /// The constants named so far.
    named: usize,
}

impl<'g> Descriptors<'g> {
    pub(super) fn new(guards: &'g [compact_str::CompactString]) -> Self {
        let mut first = HashMap::with_capacity(guards.len());
        for (n, guard) in guards.iter().enumerate() {
            first.entry(guard.trim()).or_insert(n);
        }
        Self {
            guards: first,
            texts: Vec::new(),
            text_at: HashMap::new(),
            nested: Vec::new(),
            plain: Vec::new(),
            messages: Vec::new(),
            named: 0,
        }
    }

    /// The name of the next constant.
    fn name(&mut self) -> String {
        self.named += 1;
        format!("NESTED_{}", self.named - 1)
    }

    /// `TEXT[n]` for `text`, entered in the table on its first use.
    fn text(&mut self, text: &str) -> String {
        let n = match self.text_at.get(text) {
            Some(&n) => n,
            None => {
                let n = self.texts.len();
                self.texts.push(text.to_string());
                self.text_at.insert(text.to_string(), n);
                n
            }
        };
        format!("TEXT[{n}]")
    }

    fn opt_text(&mut self, text: Option<&str>) -> String {
        match text {
            Some(t) => format!("Some({})", self.text(t)),
            None => "None".to_string(),
        }
    }

    fn value_or_expr(&mut self, v: &ValueOrExpr) -> String {
        match v {
            ValueOrExpr::Value(t) => format!("ValueOrExpr::Value({})", self.text(t)),
            ValueOrExpr::Expr(t) => format!("ValueOrExpr::Expr({})", self.text(t)),
        }
    }

    fn opt_value_or_expr(&mut self, v: Option<&ValueOrExpr>) -> String {
        match v {
            Some(v) => format!("Some({})", self.value_or_expr(v)),
            None => "None".to_string(),
        }
    }

    fn content(&mut self, c: &Content) -> String {
        match c {
            Content::Expr(t) => format!("Content::Expr({})", self.text(t)),
            Content::Inline(t) => format!("Content::Inline({})", self.text(t)),
        }
    }

    /// `Some(Guard::ALL[n])` for a condition the guard table holds at `n`.
    fn guard(&self, cond: &str) -> String {
        match self.guards.get(cond.trim()) {
            Some(n) => format!("Some(Guard::ALL[{n}])"),
            None => "None".to_string(),
        }
    }

    /// The name of a new nested list of `lits`, of type `ty`.
    fn nest(&mut self, ty: &'static str, lits: Vec<Lit>) -> String {
        if lits.is_empty() {
            return "&[]".to_string();
        }
        let name = self.name();
        self.nested.push((name.clone(), ty, lits));
        name
    }

    /// The name of a new list of plain items, of type `ty`.
    fn list(&mut self, ty: &'static str, items: Vec<String>) -> String {
        if items.is_empty() {
            return "&[]".to_string();
        }
        let name = self.name();
        self.plain.push((name.clone(), ty, items));
        name
    }

    fn actions(&mut self, actions: &[Action]) -> String {
        let lits = actions.iter().map(|a| self.lit(a)).collect();
        self.nest("&[ActionKind]", lits)
    }

    /// The literal of one action.
    fn lit(&mut self, action: &Action) -> Lit {
        let (variant, fields): (&str, Vec<(&'static str, String)>) = match &action.kind {
            ActionKind::Raise { event } => ("Raise", vec![("event", self.text(event))]),
            ActionKind::Send {
                message,
                target,
                send_type,
                id,
                delay,
            } => {
                let message = match message {
                    SendMessage::Event {
                        event,
                        namelist,
                        params,
                    } => {
                        let event = self.value_or_expr(event);
                        let names = namelist.iter().map(|n| self.text(n)).collect();
                        let namelist = self.list("&[&str]", names);
                        let params = params
                            .iter()
                            .map(|p| {
                                let name = self.text(&p.name);
                                let value = match &p.value {
                                    ParamValue::Expr(t) => {
                                        format!("ParamValue::Expr({})", self.text(t))
                                    }
                                    ParamValue::Location(t) => {
                                        format!("ParamValue::Location({})", self.text(t))
                                    }
                                };
                                Lit {
                                    path: "Param".to_string(),
                                    fields: vec![("name", name), ("value", value)],
                                }
                            })
                            .collect();
                        let params = self.nest("&[Param]", params);
                        let lit = Lit {
                            path: "SendMessage::Event".to_string(),
                            fields: vec![
                                ("event", event),
                                ("namelist", namelist),
                                ("params", params),
                            ],
                        };
                        let name = self.name();
                        self.messages.push((name.clone(), lit));
                        name
                    }
                    SendMessage::Content(c) => format!("SendMessage::Content({})", self.content(c)),
                };
                (
                    "Send",
                    vec![
                        ("message", message),
                        ("target", self.opt_value_or_expr(target.as_ref())),
                        ("send_type", self.opt_value_or_expr(send_type.as_ref())),
                        ("id", self.opt_value_or_expr(id.as_ref())),
                        ("delay", self.opt_value_or_expr(delay.as_ref())),
                    ],
                )
            }
            ActionKind::Assign { location, value } => (
                "Assign",
                vec![
                    ("location", self.text(location)),
                    ("value", self.content(value)),
                ],
            ),
            ActionKind::Log { label, expr } => (
                "Log",
                vec![
                    ("label", self.opt_text(label.as_deref())),
                    ("expr", self.opt_text(expr.as_deref())),
                ],
            ),
            ActionKind::Cancel { sendid } => {
                ("Cancel", vec![("sendid", self.value_or_expr(sendid))])
            }
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            } => {
                let text = self.text(cond);
                let guard = self.guard(cond);
                let actions = self.actions(actions);
                let branches = else_ifs
                    .iter()
                    .map(|b| {
                        let cond = self.text(&b.cond);
                        let guard = self.guard(&b.cond);
                        let actions = self.actions(&b.actions);
                        Lit {
                            path: "ElseIf".to_string(),
                            fields: vec![("cond", cond), ("guard", guard), ("actions", actions)],
                        }
                    })
                    .collect();
                let else_ifs = self.nest("&[ElseIf]", branches);
                let else_actions = match else_actions {
                    Some(list) => format!("Some({})", self.actions(list)),
                    None => "None".to_string(),
                };
                (
                    "If",
                    vec![
                        ("cond", text),
                        ("guard", guard),
                        ("actions", actions),
                        ("else_ifs", else_ifs),
                        ("else_actions", else_actions),
                    ],
                )
            }
            ActionKind::Foreach {
                array,
                item,
                index,
                actions,
            } => (
                "Foreach",
                vec![
                    ("array", self.text(array)),
                    ("item", self.text(item)),
                    ("index", self.opt_text(index.as_deref())),
                    ("actions", self.actions(actions)),
                ],
            ),
            ActionKind::Script { content } => ("Script", vec![("content", self.text(content))]),
            ActionKind::Custom { name, params } => {
                let items = params
                    .iter()
                    .map(|(k, v)| format!("({}, {})", self.text(k), self.text(v)))
                    .collect();
                let params = self.list("&[(&str, &str)]", items);
                (
                    "Custom",
                    vec![("name", self.text(name)), ("params", params)],
                )
            }
        };
        Lit {
            path: format!("ActionKind::{variant}"),
            fields,
        }
    }

    /// Write the texts, the nested lists and `ACTIONS` of `actions`, the
    /// chart's action table, within `width`, with `layout` for the lists
    /// of plain items.
    pub(super) fn write(
        mut self,
        out: &mut String,
        actions: &[Action],
        width: usize,
        plain: impl Fn(&str, &str, &[String]) -> Vec<String>,
    ) {
        let top: Vec<Lit> = actions.iter().map(|a| self.lit(a)).collect();
        let push = |out: &mut String, lines: Vec<String>| {
            for line in lines {
                out.push_str(&line);
                out.push('\n');
            }
            out.push('\n');
        };
        if !self.texts.is_empty() {
            out.push_str("/// The texts of the action descriptors, each once.\n");
            let items: Vec<String> = self
                .texts
                .iter()
                .map(|t| format!("\"{}\"", escaped(t)))
                .collect();
            push(out, plain("const TEXT:", "&[&str]", &items));
        }
        for (name, ty, items) in &self.plain {
            push(out, plain(&format!("const {name}:"), ty, items));
        }
        for (name, lit) in &self.messages {
            let lead = format!("const {name}: SendMessage =");
            let lines = match lit.one_line() {
                Some(one) if lead.len() + one.len() + 2 <= width => vec![format!("{lead} {one};")],
                _ => {
                    let mut lines = lit.lines();
                    lines[0] = format!("{lead} {}", lines[0]);
                    if let Some(last) = lines.last_mut() {
                        *last = "};".to_string();
                    }
                    lines
                }
            };
            push(out, lines);
        }
        for (name, ty, lits) in &self.nested {
            push(
                out,
                slice_const(&format!("const {name}: {ty} ="), lits, width),
            );
        }
        out.push_str(
            "/// The descriptor of each action of the chart's action table, by index: what\n\
             /// `ActionRef::action` refers to.\n#[allow(dead_code)]\n",
        );
        push(
            out,
            slice_const("pub const ACTIONS: &[ActionKind] =", &top, width),
        );
    }
}
