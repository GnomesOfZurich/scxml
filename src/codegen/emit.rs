//! Emission of the generated module's tables, laid out as `rustfmt` lays them.

use std::fmt::Write as _;

use super::names::escaped;
use super::template::{self, Mode, Render};
use super::{Chart, CodegenOptions, RowFacts, state_at, target_leaf};
use crate::model::transition::TransitionType;
use crate::model::{Action, ActionKind, SendMessage, StateKind, ValueOrExpr};
use crate::resolve::entry_exit::may_overlap;
use crate::resolve::{Domain, HistoryDefaultTargets, ResolvedTransition};

/// Longest dynamic text copied into an action's display name.
const CLIP: usize = 40;

/// Chart text as a string literal, escaped as comments escape it.
fn quoted(text: &str) -> String {
    format!("\"{}\"", escaped(text))
}

fn clip(text: &str) -> String {
    let mut out: String = text.chars().take(CLIP).collect();
    if text.chars().count() > CLIP {
        out.push_str("...");
    }
    out
}

fn push_lines(out: &mut String, indent: usize, lines: &[String]) {
    for line in lines {
        if !line.is_empty() {
            out.push_str(&" ".repeat(indent));
            out.push_str(line);
        }
        out.push('\n');
    }
}

fn doc(out: &mut String, indent: usize, text: &str) {
    let line = if text.is_empty() {
        "///".to_string()
    } else {
        format!("/// {text}")
    };
    push_lines(out, indent, &[line]);
}

/// `rustfmt`'s default maximum line width.
const WIDTH: usize = 100;

/// How the generated text is laid out: as `rustfmt` lays it out within
/// `width` columns, the maximum width less the indentation every line of the
/// output gets after (`WIDTH` for a module written at the top level, four
/// fewer for one wrapped in a `mod` block).
#[derive(Debug, Clone, Copy)]
struct Layout {
    width: usize,
}

/// `rustfmt`'s default `array_width`: the widest list of items it writes on
/// one line between `&[` and `]`.
pub(super) const ARRAY_WIDTH: usize = 60;
/// `rustfmt`'s default `fn_call_width`, which also bounds a tuple on one line.
const CALL_WIDTH: usize = 60;
/// `rustfmt`'s `short_array_element_width_threshold`: the widest item it
/// packs several to a line.
const SHORT_ITEM: usize = 10;

/// Whether `token` is a string literal, which rustfmt keeps whole however
/// far it reaches.
fn is_str(token: &str) -> bool {
    token.starts_with('"')
}

/// Whether rustfmt packs `items` several to a line: each is short and
/// simple, a literal or a path of one segment.
fn packable(items: &[String]) -> bool {
    !items.is_empty()
        && items.iter().all(|i| {
            i.len() <= SHORT_ITEM
                && (is_str(i) || i.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_'))
        })
}

/// `&[items]` on one line, when rustfmt would write it so: a single item, or
/// items no wider than `ARRAY_WIDTH` together.
fn slice_one_line(items: &[String]) -> Option<String> {
    let joined = items.join(", ");
    (items.len() <= 1 || joined.len() <= ARRAY_WIDTH).then(|| format!("&[{joined}]"))
}

/// Lines laid out in a block one level in: each prefixed by four spaces.
fn indented(lines: Vec<String>) -> impl Iterator<Item = String> {
    lines.into_iter().map(|l| format!("    {l}"))
}

impl Layout {
    /// Whether `token` ends within the width at column `col`, followed by
    /// `tail` more columns; a string literal always does.
    fn fits(self, col: usize, token: &str, tail: usize) -> bool {
        is_str(token) || col + token.len() + tail <= self.width
    }

    /// The items of a slice written over several lines, one more level in than
    /// the `&[` at `indent`: packed when they are short and simple, ending each
    /// line one column short of the width but for a single line that holds them
    /// all, else one to a line.
    fn slice_body(self, items: &[String], indent: usize) -> Vec<String> {
        if !packable(items) {
            return items.iter().map(|i| format!("    {i},")).collect();
        }
        let all = items
            .iter()
            .map(|i| format!("{i},"))
            .collect::<Vec<_>>()
            .join(" ");
        if indent + 4 + all.len() <= self.width {
            return vec![format!("    {all}")];
        }
        let mut lines = Vec::new();
        let mut cur = String::new();
        for item in items {
            let candidate = if cur.is_empty() {
                format!("{item},")
            } else {
                format!("{cur} {item},")
            };
            if indent + 4 + candidate.len() < self.width {
                cur = candidate;
            } else {
                lines.push(format!("    {cur}"));
                cur = format!("{item},");
            }
        }
        lines.push(format!("    {cur}"));
        lines
    }

    /// A slice literal after `prefix` at `indent`, followed by `suffix`: on one
    /// line when it fits, else `prefix&[`, the items and `]suffix`. The first
    /// line is without indentation and the others relative to `indent`.
    fn slice_lines(
        self,
        prefix: &str,
        items: &[String],
        suffix: &str,
        indent: usize,
    ) -> Vec<String> {
        if let Some(one) = slice_one_line(items) {
            let line = format!("{prefix}{one}{suffix}");
            if indent + line.len() <= self.width {
                return vec![line];
            }
        }
        let mut lines = vec![format!("{prefix}&[")];
        lines.extend(self.slice_body(items, indent));
        lines.push(format!("]{suffix}"));
        lines
    }

    /// `{lead} {ty} = &[items];`, a constant such as `pub const NAME: &[usize]`,
    /// at `indent`, with the breaks rustfmt makes when the name is long: after
    /// the `=`, or after the `:`.
    fn const_lines(self, lead: &str, ty: &str, items: &[String], indent: usize) -> Vec<String> {
        let head = format!("{lead} {ty} =");
        let one = slice_one_line(items);
        if let Some(one) = &one {
            if indent + head.len() + one.len() + 2 <= self.width {
                return vec![format!("{head} {one};")];
            }
            let next = indent + 4 + one.len() + 1;
            if indent + head.len() + 2 <= self.width
                && next <= self.width
                && (items.len() != 1 || next < self.width)
            {
                return vec![head, format!("    {one};")];
            }
        }
        if indent + head.len() + 3 <= self.width {
            return self.slice_lines(&format!("{head} "), items, ";", indent);
        }
        if indent + head.len() + 2 <= self.width {
            let mut lines = vec![head, "    &[".to_string()];
            lines.extend(indented(self.slice_body(items, indent + 4)));
            lines.push("    ];".to_string());
            return lines;
        }
        if indent + lead.len() <= self.width {
            if let Some(one) = one.filter(|o| indent + ty.len() + o.len() + 8 <= self.width) {
                return vec![lead.to_string(), format!("    {ty} = {one};")];
            }
            let mut lines = vec![lead.to_string(), format!("    {ty} = &[")];
            lines.extend(self.slice_body(items, indent));
            lines.push("];".to_string());
            return lines;
        }
        // rustfmt leaves a constant it cannot lay out as it is written.
        vec![format!("{head} &[{}];", items.join(", "))]
    }

    /// `name: callee(arg),`, a field of a struct literal at `indent`.
    fn field_call_lines(self, name: &str, callee: &str, arg: &str, indent: usize) -> Vec<String> {
        let one = format!("{name}: {callee}({arg}),");
        if indent + one.len() <= self.width || !self.fits(indent + 4, arg, 1) {
            return vec![one];
        }
        vec![
            format!("{name}: {callee}("),
            format!("    {arg},"),
            "),".to_string(),
        ]
    }
}
/// A function (or method) of a table with no entry. With a `body`, that is
/// its body and its parameter `scrutinee` is unused, so named with a leading
/// `_`; without, it matches on `scrutinee` with no arm, as a method of an
/// enum of no variants does.
struct Func<'a> {
    /// Whether the function is the module's API, which a caller may leave
    /// unused: it carries `#[allow(dead_code)]`.
    dead: bool,
    indent: usize,
    docs: &'a [&'a str],
    sig: &'a str,
    scrutinee: &'a str,
    body: Option<&'a str>,
}

fn func(out: &mut String, f: Func<'_>) {
    for d in f.docs {
        doc(out, f.indent, d);
    }
    if f.dead {
        push_lines(out, f.indent, &["#[allow(dead_code)]".to_string()]);
    }
    let lines = match f.body {
        Some(body) => {
            let param = format!("({}:", f.scrutinee);
            let sig = f.sig.replacen(&param, &format!("(_{}:", f.scrutinee), 1);
            [format!("{sig} {{"), format!("    {body}"), "}".to_string()]
        }
        None => [
            format!("{} {{", f.sig),
            format!("    match {} {{}}", f.scrutinee),
            "}".to_string(),
        ],
    };
    push_lines(out, f.indent, &lines);
}

/// A function that answers whether its argument is one of `members`, sorted,
/// by a binary search of the constant `name` that holds them, after the
/// constant's doc `what`: no `match` of `true` arms, which Clippy asks to
/// write as `matches!`, and a lookup logarithmic in the members. A public
/// function (`docs` not empty) carries `#[allow(dead_code)]`.
fn member(
    out: &mut String,
    layout: Layout,
    name: &str,
    what: &str,
    members: Vec<usize>,
    docs: &[&str],
    sig: &str,
) {
    doc(out, 0, what);
    let lead = format!("const {name}:");
    push_lines(
        out,
        0,
        &layout.const_lines(&lead, "&[usize]", &ids(members), 0),
    );
    out.push('\n');
    for d in docs {
        doc(out, 0, d);
    }
    if !docs.is_empty() {
        push_lines(out, 0, &["#[allow(dead_code)]".to_string()]);
    }
    let _ = writeln!(out, "{sig} {{\n    {name}.binary_search(&id).is_ok()\n}}\n");
}

/// A function that finds the value its text argument stands for by a binary
/// search of two constants, the texts sorted as `str` orders them and the
/// value of each at the same position, in place of a `match` of one arm per
/// text: rustc lowers a `match` on `&str` by a recursion as deep as its arms,
/// which overflows the compiler's stack at tens of thousands of arms, while a
/// constant of any length compiles without one and the function's body stays
/// the same size whatever the chart.
struct Lookup<'a> {
    indent: usize,
    /// The name of the constant of the texts; that of the values adds `_AT`.
    keys: &'a str,
    /// The path of a constant at this indentation (`Self::` inside an `impl`).
    path: &'a str,
    key_doc: &'a str,
    at_doc: &'a str,
    docs: &'a [&'a str],
    sig: &'a str,
    scrutinee: &'a str,
    /// The texts, each with its value.
    entries: Vec<(String, usize)>,
    /// What the function returns, from `found`, the `Option` of the value
    /// the binary search found.
    found: &'a str,
}

fn lookup(out: &mut String, layout: Layout, mut l: Lookup<'_>) {
    if l.entries.is_empty() {
        func(
            out,
            Func {
                dead: false,
                indent: l.indent,
                docs: l.docs,
                sig: l.sig,
                scrutinee: l.scrutinee,
                body: Some("None"),
            },
        );
        return;
    }
    l.entries.sort_by(|a, b| a.0.cmp(&b.0));
    let keys: Vec<String> = l.entries.iter().map(|e| quoted(&e.0)).collect();
    let at: Vec<String> = l.entries.iter().map(|e| e.1.to_string()).collect();
    doc(out, l.indent, l.key_doc);
    let lead = format!("const {}:", l.keys);
    push_lines(
        out,
        l.indent,
        &layout.const_lines(&lead, "&[&str]", &keys, l.indent),
    );
    doc(out, l.indent, l.at_doc);
    let lead = format!("const {}_AT:", l.keys);
    push_lines(
        out,
        l.indent,
        &layout.const_lines(&lead, "&[usize]", &at, l.indent),
    );
    out.push('\n');
    for d in l.docs {
        doc(out, l.indent, d);
    }
    let (path, keys, scrutinee) = (l.path, l.keys, l.scrutinee);
    push_lines(
        out,
        l.indent,
        &[
            format!("{} {{", l.sig),
            format!("    let at = {path}{keys}.binary_search(&{scrutinee}).ok()?;"),
            format!("    let found = {path}{keys}_AT.get(at);"),
            format!("    {}", l.found),
            "}".to_string(),
        ],
    );
}

/// A table of a list of positions for each index, written as two constants:
/// the lists one after another, `name`, and where each starts, `{name}_AT`,
/// which holds one entry more, where the last ends. The function `sig` reads
/// the list of `scrutinee` from them by a body of the same size whatever the
/// table, in place of a `match` of one arm per index: rustc checks a `match`
/// in time that grows with the square of its arms, minutes at a hundred
/// thousand, while a constant of any length costs it little. A table whose
/// lists are all empty is the function alone, which returns `&[]`.
struct Listed<'a> {
    /// The name of the constant of the lists.
    name: &'a str,
    /// The doc of that constant.
    what: &'a str,
    sig: &'a str,
    scrutinee: &'a str,
    /// How the body turns the scrutinee into the index, when it is not one.
    index: Option<&'a str>,
    lists: Vec<Vec<usize>>,
}

fn listed(out: &mut String, layout: Layout, l: Listed<'_>) {
    if l.lists.iter().all(Vec::is_empty) {
        func(
            out,
            Func {
                dead: false,
                indent: 0,
                docs: &[],
                sig: l.sig,
                scrutinee: l.scrutinee,
                body: Some("&[]"),
            },
        );
        out.push('\n');
        return;
    }
    let mut at = vec![0];
    let mut flat = Vec::new();
    for list in &l.lists {
        flat.extend(list.iter().copied());
        at.push(flat.len());
    }
    let name = l.name;
    doc(out, 0, l.what);
    let lead = format!("const {name}:");
    push_lines(
        out,
        0,
        &layout.const_lines(&lead, "&[usize]", &ids(flat), 0),
    );
    doc(
        out,
        0,
        &format!("Where each list of `{name}` starts, and where the last ends."),
    );
    let lead = format!("const {name}_AT:");
    push_lines(out, 0, &layout.const_lines(&lead, "&[usize]", &ids(at), 0));
    out.push('\n');
    let mut body = vec![format!("{} {{", l.sig)];
    let i = match l.index {
        Some(index) => {
            body.push(format!("    let i = {index};"));
            "i"
        }
        None => l.scrutinee,
    };
    body.extend([
        format!("    match {name}_AT.get({i}..{i}.saturating_add(2)) {{"),
        format!("        Some(&[from, to]) => {name}.get(from..to).unwrap_or(&[]),"),
        "        _ => &[],".to_string(),
        "    }".to_string(),
        "}".to_string(),
    ]);
    push_lines(out, 0, &body);
    out.push('\n');
}

/// A table of a value for some indices, written as two constants: the
/// indices that have one, sorted, `keys`, and the value of each at the same
/// place, `values` of the type `ty`. The function `sig` (`pub` and with
/// `docs` when the module's API) finds the value of `scrutinee`, as the
/// index `key`, by a binary search, `None` for an index without one; with
/// no value at all it is the function alone, which returns `None`.
struct Keyed<'a> {
    keys: &'a str,
    keys_doc: &'a str,
    values: &'a str,
    values_doc: &'a str,
    ty: &'a str,
    docs: &'a [&'a str],
    sig: &'a str,
    scrutinee: &'a str,
    key: &'a str,
    entries: Vec<(usize, String)>,
}

fn keyed(out: &mut String, layout: Layout, k: Keyed<'_>) {
    let dead = !k.docs.is_empty();
    if k.entries.is_empty() {
        func(
            out,
            Func {
                dead,
                indent: 0,
                docs: k.docs,
                sig: k.sig,
                scrutinee: k.scrutinee,
                body: Some("None"),
            },
        );
        out.push('\n');
        return;
    }
    let keys: Vec<String> = k.entries.iter().map(|e| e.0.to_string()).collect();
    let values: Vec<String> = k.entries.into_iter().map(|e| e.1).collect();
    doc(out, 0, k.keys_doc);
    let lead = format!("const {}:", k.keys);
    push_lines(out, 0, &layout.const_lines(&lead, "&[usize]", &keys, 0));
    doc(out, 0, k.values_doc);
    let lead = format!("const {}:", k.values);
    let ty = format!("&[{}]", k.ty);
    push_lines(out, 0, &layout.const_lines(&lead, &ty, &values, 0));
    out.push('\n');
    for d in k.docs {
        doc(out, 0, d);
    }
    let mut lines = Vec::new();
    if dead {
        lines.push("#[allow(dead_code)]".to_string());
    }
    lines.extend([
        format!("{} {{", k.sig),
        format!("    let at = {}.binary_search(&{}).ok()?;", k.keys, k.key),
        format!("    {}.get(at).copied()", k.values),
        "}".to_string(),
    ]);
    push_lines(out, 0, &lines);
    out.push('\n');
}

fn ids(list: impl IntoIterator<Item = usize>) -> Vec<String> {
    list.into_iter().map(|i| i.to_string()).collect()
}

fn display_name(a: &Action) -> String {
    let some = |o: &Option<compact_str::CompactString>| o.as_deref().map(clip);
    match &a.kind {
        ActionKind::Raise { event } => format!("raise:{}", clip(event)),
        ActionKind::Send { message, .. } => match message {
            SendMessage::Event {
                event: ValueOrExpr::Value(event),
                ..
            } => format!("send:{}", clip(event)),
            SendMessage::Event {
                event: ValueOrExpr::Expr(_),
                ..
            }
            | SendMessage::Content(_) => "send".to_string(),
        },
        ActionKind::Assign { location, .. } => format!("assign:{}", clip(location)),
        ActionKind::Log { label, .. } => match some(label) {
            Some(l) => format!("log:{l}"),
            None => "log".to_string(),
        },
        ActionKind::Cancel { sendid } => match sendid {
            ValueOrExpr::Value(id) => format!("cancel:{}", clip(id)),
            ValueOrExpr::Expr(_) => "cancel".to_string(),
        },
        ActionKind::If { .. } => "if".to_string(),
        ActionKind::Foreach { .. } => "foreach".to_string(),
        ActionKind::Script { .. } => "script".to_string(),
        ActionKind::Custom { name, .. } => clip(name),
    }
}

/// How a row's domain is written: `TARGETLESS`, `ROOT` or the position of
/// the domain's state. A domain through history is written as `upper`, the
/// domain its targets as written give, where the engine's search for the
/// domain its effective targets give ends; the table `through` names its
/// targets.
fn domain(d: &Domain) -> String {
    match d {
        Domain::Targetless => "TARGETLESS".to_string(),
        Domain::Root | Domain::ThroughHistory { upper: None } => "ROOT".to_string(),
        Domain::State(s) | Domain::ThroughHistory { upper: Some(s) } => s.index().to_string(),
    }
}

/// A row's descriptors as the engine reads them: the names, as string
/// literals, and whether one is `*`.
fn descriptors(t: &ResolvedTransition) -> (Vec<String>, bool) {
    let names = t
        .descriptors
        .iter()
        .filter_map(|d| d.name().map(quoted))
        .collect();
    (names, t.descriptors.iter().any(|d| d.name().is_none()))
}

/// The walk of `transition_with_actions` after it finds the rows to try, and `transition`: a
/// template (`template`) that reaches the engine by its path in shared mode.
const TRANSITION_TAIL: &str = "    let name = event.name();
$[$|    let takes = |d: &str| engine::descriptor_matches(d, name);
$]    let mut config = None;
    for &id in tried {
        let row = &ROWS[id];
        if !row.any && !row.events.iter().any(|&d| $[descriptor_matches(d, name)$|takes(d)$]) {
            continue;
        }
        let transition = Transition::ALL[id];
        let quorum = quorum_of(transition);
        if row.guard.is_some() || quorum.is_some() {
            let config: &Config = config.get_or_insert_with(|| Config::of_leaf(state));
            let cx = Context {
                event: Some(name),
                config,
                transition,
                source: state_id(row.source),
                quorum,
            };
            let mut holds = match row.guard {
                Some(guard) => guards.holds(guard, &cx)?,
                None => true,
            };
            if let (true, Some(required)) = (holds, quorum) {
                holds = guards.quorum_met(transition, required, &cx)?;
            }
            if !holds {
                continue;
            }
        }
        let at = rows(state).iter().position(|&r| r == id).unwrap_or(0);
        let slot = LEAF_SLOT[state.index()] + at;
        let next = State::from_index(ROW_LEAF[id]).unwrap_or(state);
        let actions = &FIRST_ACTIONS[FIRST_AT[slot]..FIRST_AT[slot + 1]];
        return Ok(Some((next, actions)));
    }
    Ok(None)
}

/// The state after the first microstep of `event` in `state`, `None` when no
/// transition is enabled: the state `transition_with_actions` gives.
#[allow(dead_code)]
pub fn transition<G: Guards$[$|<Chart>$]>(
    state: State,
    event: Event,
    guards: &G,
) -> Result<Option<State>, G::Error> {
    Ok(transition_with_actions(state, event, guards)?.map(|(next, _)| next))
}

";

/// The header line that names the oldest Rust release and the editions that
/// compile a generated module, and what it depends on: the standard library,
/// and serde too in a module that derives it.
pub(super) fn floor_line(serde: bool) -> String {
    let needs = if serde {
        "the standard library and serde with its derive feature"
    } else {
        "the standard library only"
    };
    format!(
        "// rust:        {} or later, edition 2021 or 2024; {needs}",
        super::GENERATED_CODE_MIN_RUST
    )
}

impl<'a> Chart<'a> {
    /// The rendering this module's templates take: its mode and its snapshot form.
    pub(super) fn render(&self) -> Render {
        let mode = match self.engine {
            None => Mode::Embedded,
            Some(_) => Mode::Shared,
        };
        Render {
            mode,
            serde: self.serde,
        }
    }

    /// The chart-side `text` in this module's rendering.
    fn rendered(&self, text: &str) -> String {
        template::render(text, self.render())
    }

    /// How the module names the engine's item `name`: by itself when the engine is in the
    /// module, through the engine's path, `engine::`, when it is shared.
    fn engine_item(&self, name: &str) -> String {
        match self.engine {
            None => name.to_string(),
            Some(_) => format!("engine::{name}"),
        }
    }

    /// How the module calls the engine's `active_child`, which a shared engine takes for
    /// the chart named.
    fn active_child(&self) -> String {
        match self.engine {
            None => "active_child".to_string(),
            Some(_) => "engine::active_child::<Chart>".to_string(),
        }
    }

    /// The bound a generic guards parameter takes: the engine's `Guards`, of this chart
    /// in shared mode.
    fn guards_bound(&self) -> &'static str {
        match self.engine {
            None => "Guards",
            Some(_) => "Guards<Chart>",
        }
    }

    /// The derive attributes of `State`, `Event` and `Guard`. With serde, a module of
    /// either mode writes one attribute, as `rustfmt` merges the vocabularies' derive and
    /// serde's into one, its list on one line when it fits the width and one trait to a
    /// line when not.
    fn vocabulary_derive(&self) -> String {
        if !self.serde {
            return VOCABULARY_DERIVE.to_string();
        }
        let one = format!("    {MERGED_DERIVE},");
        if one.len() <= self.layout().width {
            format!("#[derive(\n{one}\n)]\n")
        } else {
            let lines: Vec<String> = MERGED_DERIVE
                .split(", ")
                .map(|t| format!("    {t},\n"))
                .collect();
            format!("#[derive(\n{})]\n", lines.concat())
        }
    }

    /// How this module is laid out: four columns narrower when it is
    /// wrapped in a `mod` block.
    fn layout(&self) -> Layout {
        let wrapped = if self.module.is_some() { 4 } else { 0 };
        Layout {
            width: WIDTH - wrapped,
        }
    }

    pub(super) fn header(&self, out: &mut String, opts: &CodegenOptions) {
        let ir = self.ir;
        out.push_str("// @generated by the scxml crate's code generator; do not edit.\n//\n");
        // A header line ends at its text, so that an empty name leaves no
        // white space at the end of a line.
        let name = ir.name.as_deref().unwrap_or("(unnamed)");
        let chart = format!("// chart:       {}", escaped(name));
        let _ = writeln!(out, "{}", chart.trim_end());
        if let Some(source) = &opts.source {
            let source = format!("// source:      {}", escaped(source));
            let _ = writeln!(out, "{}", source.trim_end());
        }
        let _ = writeln!(
            out,
            "// fingerprint: {} (layout version {})",
            self.fingerprint,
            crate::resolve::FINGERPRINT_VERSION
        );
        let transition = if self.sequential {
            "emitted"
        } else {
            "omitted (parallel or history states, or a transition entering several leaves); \
             Config::step is the engine"
        };
        let _ = writeln!(out, "// transition:  {transition}");
        if let Some(path) = &self.engine {
            let _ = writeln!(out, "// engine:      shared, at {path}");
        }
        let _ = writeln!(out, "{}", floor_line(self.serde));
    }

    /// The module's imports and its fingerprint constants.
    pub(super) fn prelude(&self, out: &mut String) {
        match &self.engine {
            None => out.push_str("use std::collections::{BTreeMap, BTreeSet, VecDeque};\n\n"),
            Some(path) => {
                out.push_str("use std::collections::{BTreeMap, BTreeSet};\n\n");
                // The engine is named `engine` whatever its path, so that no line of the
                // module depends on the path's length. An engine that is the module's own
                // child `engine` is named so already, and a `use` would name it twice.
                let _ = match path.as_str() {
                    "self::engine" | "engine" => Ok(()),
                    p if p.ends_with("::engine") => writeln!(out, "use {p};\n"),
                    p => writeln!(out, "use {p} as engine;\n"),
                };
            }
        }
        // rustfmt moves the literal to a line of its own where the
        // constant does not fit on one, four columns in.
        let fingerprint = format!("pub const FINGERPRINT: &str = \"{}\";", self.fingerprint);
        let fingerprint = if fingerprint.len() <= self.layout().width {
            fingerprint
        } else {
            format!(
                "pub const FINGERPRINT: &str =\n    \"{}\";",
                self.fingerprint
            )
        };
        let _ = writeln!(
            out,
            "/// The fingerprint of the IR this module was generated from.\n\
             #[allow(dead_code)]\n\
             {fingerprint}\n"
        );
        let _ = writeln!(
            out,
            "/// The layout version of that fingerprint.\n\
             #[allow(dead_code)]\n\
             pub const FINGERPRINT_VERSION: u8 = {};\n",
            crate::resolve::FINGERPRINT_VERSION
        );
        let [microsteps, actions, queued] = self.limits;
        let _ = writeln!(
            out,
            "/// The default bound on the microsteps of one call, `Limits::max_microsteps`:\n\
             /// one for each microstep taken, the external event's and every eventless and\n\
             /// internal-event one, as the interpreter counts them.\n\
             #[allow(dead_code)]\n\
             pub const MAX_MICROSTEPS: usize = {microsteps};\n\n\
             /// The default bound on the actions of one call, `Limits::max_actions`.\n\
             #[allow(dead_code)]\n\
             pub const MAX_ACTIONS: usize = {actions};\n\n\
             /// The default bound on the internal events one call holds queued,\n\
             /// `Limits::max_queued_events`.\n\
             #[allow(dead_code)]\n\
             pub const MAX_QUEUED_EVENTS: usize = {queued};\n"
        );
    }

    /// The `State`, `Event` and `Guard` enums.
    pub(super) fn vocabularies(&self, out: &mut String) {
        let layout = self.layout();
        let ir = self.ir;
        let states: Vec<(String, String, usize)> = self
            .leaves
            .iter()
            .map(|&i| (self.state_names[i].clone(), ir.states[i].id.to_string(), i))
            .collect();
        let events: Vec<(String, String, usize)> = self
            .event_texts
            .iter()
            .enumerate()
            .map(|(n, e)| (self.event_names[n].clone(), e.clone(), n))
            .collect();
        let guards: Vec<(String, String, usize)> = ir
            .guards
            .iter()
            .enumerate()
            .map(|(n, g)| (self.guard_names[n].clone(), g.to_string(), n))
            .collect();

        let derive = self.vocabulary_derive();
        enum_block(
            out,
            layout,
            "State",
            "The atomic and final states of the chart, one variant per state.",
            &states,
            |i, id| match &self.state_cites[i] {
                Some(cite) => format!("The state `{}`, read from {}.", escaped(id), escaped(cite)),
                None => format!("The state `{}`.", escaped(id)),
            },
            &derive,
        );
        impl_head(out, layout, "State", "document", &states);
        method(
            out,
            &["The state's id in the source document."],
            "pub const fn id(self) -> &'static str",
            "state_id(self.index())",
        );
        out.push('\n');
        positions(out, layout, &states);
        out.push('\n');
        lookup(
            out,
            layout,
            Lookup {
                indent: 4,
                keys: "BY_ID",
                path: "Self::",
                key_doc: "The ids of the states, sorted.",
                at_doc: "The position in `ALL` of the state of each id of `BY_ID`.",
                docs: &["The state with this id, if it is an atomic or final state of the chart."],
                sig: "pub fn from_id(id: &str) -> Option<State>",
                scrutinee: "id",
                entries: states
                    .iter()
                    .enumerate()
                    .map(|(n, s)| (s.1.clone(), n))
                    .collect(),
                found: "found.and_then(|&i| Self::ALL.get(i)).copied()",
            },
        );
        out.push('\n');
        by_position(out, layout, "State", &states, ir.states.len());
        out.push_str("}\n\n");

        enum_block(
            out,
            layout,
            "Event",
            "The events of the chart's catalogue, one variant per entry, then each event the \
             chart raises for itself that the catalogue lacks.",
            &events,
            |_, name| format!("The event `{}`.", escaped(name)),
            &derive,
        );
        impl_head(out, layout, "Event", "catalogue", &events);
        table_accessor(
            out,
            layout,
            Accessor {
                name: "name",
                docs: "The event's name as the chart writes it.",
                table: "NAME_OF",
                table_doc: "The name of each variant, in the order of `ALL`.",
            },
            &events,
        );
        out.push('\n');
        lookup(
            out,
            layout,
            Lookup {
                indent: 4,
                keys: "BY_NAME",
                path: "Self::",
                key_doc: "The names of the events, sorted.",
                at_doc: "The position in `ALL` of the event of each name of `BY_NAME`.",
                docs: &["The event with this exact name, if the catalogue has it."],
                sig: "pub fn from_name(name: &str) -> Option<Event>",
                scrutinee: "name",
                entries: events.iter().map(|s| (s.1.clone(), s.2)).collect(),
                found: "found.and_then(|&i| Self::ALL.get(i)).copied()",
            },
        );
        out.push_str("}\n\n");

        let asked: Vec<bool> = (0..ir.guards.len())
            .map(|n| {
                ir.transitions
                    .iter()
                    .any(|t| t.guard_id.map(|g| g.index()) == Some(n))
            })
            .collect();
        enum_block(
            out,
            layout,
            "Guard",
            "The guards of the chart, one variant per entry of the guard table. The engine \
             asks `Guards::holds` for the guards of transitions; a guard that only an `<if>` or \
             `<elseif>` condition names is for the caller that runs that action.",
            &guards,
            |n, text| {
                let only = if asked[n] {
                    ""
                } else {
                    " Only an `<if>` or `<elseif>` condition names it."
                };
                format!("Guard {n}, `GuardId({n})`: `{}`.{only}", escaped(text))
            },
            &derive,
        );
        impl_head(out, layout, "Guard", "guard-table", &guards);
        table_accessor(
            out,
            layout,
            Accessor {
                name: "text",
                docs: "The guard's text as the chart writes it.",
                table: "TEXT_OF",
                table_doc: "The text of each variant, in the order of `ALL`.",
            },
            &guards,
        );
        out.push('\n');
        discriminant(
            out,
            "The guard's index in the guard table (`GuardId`).",
            &guards,
        );
        out.push('\n');
        lookup(
            out,
            layout,
            Lookup {
                indent: 4,
                keys: "BY_TEXT",
                path: "Self::",
                key_doc: "The texts of the guards, sorted.",
                at_doc: "The position in `ALL` of the guard of each text of `BY_TEXT`.",
                docs: &["The guard with this text, as the guard table holds it, trimmed."],
                sig: "pub fn from_text(text: &str) -> Option<Guard>",
                scrutinee: "text",
                entries: guards.iter().map(|s| (s.1.clone(), s.2)).collect(),
                found: "found.and_then(|&i| Self::ALL.get(i)).copied()",
            },
        );
        out.push_str("}\n\n");
        self.transitions(out);
        self.nodes(out);
        self.typed(out);
        if self.serde {
            out.push_str(SERDE);
        }
    }

    /// The `Transition` enum: one variant per row, in `TransitionId` order,
    /// named by its position, its doc comment naming its source, its events
    /// and its targets, and the line it was read from when the options cite
    /// one.
    fn transitions(&self, out: &mut String) {
        let layout = self.layout();
        let ir = self.ir;
        let id_of = |s: crate::resolve::StateId| {
            ir.states
                .get(s.index())
                .map_or_else(String::new, |st| escaped(&st.id))
        };
        let rows: Vec<(String, String, usize)> = self
            .facts
            .iter()
            .map(|r| (format!("T{}", r.id), String::new(), r.id))
            .collect();
        enum_block(
            out,
            layout,
            "Transition",
            "The transitions of the chart, one variant per row of its transition table, in \
             `TransitionId` order, named by that position.",
            &rows,
            |id, _| {
                let r = &self.facts[id];
                let events = if r.t.descriptors.is_empty() {
                    "eventless".to_string()
                } else {
                    let names: Vec<String> =
                        r.t.descriptors
                            .iter()
                            .map(|d| escaped(&d.to_string()))
                            .collect();
                    format!("on `{}`", names.join(" "))
                };
                let targets = if r.t.targets.is_empty() {
                    "with no target".to_string()
                } else {
                    let ids: Vec<String> = r.t.targets.iter().map(|&t| id_of(t)).collect();
                    format!("to `{}`", ids.join(" "))
                };
                let cite = match &self.row_cites[id] {
                    Some(c) => format!(", read from {}", escaped(c)),
                    None => String::new(),
                };
                format!(
                    "`TransitionId({id})`: from `{}`, {events}, {targets}{cite}.",
                    id_of(r.t.source)
                )
            },
            VOCABULARY_DERIVE,
        );
        impl_head(out, layout, "Transition", "table", &rows);
        discriminant(
            out,
            "The transition's position in the transition table (`TransitionId`).",
            &rows,
        );
        out.push('\n');
        let source_doc = "The id of the state that defines the transition.";
        if rows.is_empty() {
            func(
                out,
                Func {
                    dead: false,
                    indent: 4,
                    docs: &[source_doc],
                    sig: "pub const fn source_id(self) -> &'static str",
                    scrutinee: "self",
                    body: None,
                },
            );
        } else {
            let sources = ids(rows.iter().map(|r| self.facts[r.2].source));
            doc(
                out,
                4,
                "The position of the source of each variant, in the order of `ALL`.",
            );
            push_lines(
                out,
                4,
                &layout.const_lines("const SOURCE_OF:", "&[usize]", &sources, 4),
            );
            out.push('\n');
            method(
                out,
                &[source_doc],
                "pub const fn source_id(self) -> &'static str",
                "state_id(Self::SOURCE_OF[self as usize])",
            );
        }
        out.push_str("}\n\n");
        keyed(
            out,
            layout,
            Keyed {
                keys: "QUORUM_ROWS",
                keys_doc: "The rows that have a quorum, in order.",
                values: "QUORUMS",
                values_doc: "The quorum of each row of `QUORUM_ROWS`.",
                ty: "u32",
                docs: &[
                    "The quorum of `transition`, the approvals it requires, `None` when it has",
                    "none: what the engine asks `Guards::quorum_met` about.",
                ],
                sig: "pub fn quorum_of(transition: Transition) -> Option<u32>",
                scrutinee: "transition",
                key: "transition.id()",
                entries: self
                    .facts
                    .iter()
                    .filter_map(|r| Some((r.id, r.t.quorum?.to_string())))
                    .collect(),
            },
        );
    }

    /// The `Node` enum, every state that can be active, and `position_of`.
    fn nodes(&self, out: &mut String) {
        let layout = self.layout();
        let ir = self.ir;
        let nodes: Vec<(String, String, usize)> = ir
            .states
            .iter()
            .enumerate()
            .filter(|(i, _)| !self.node_names[*i].is_empty())
            .map(|(i, s)| (self.node_names[i].clone(), s.id.to_string(), i))
            .collect();
        enum_block(
            out,
            layout,
            "Node",
            "Every state of the chart that can be active, atomic, final, compound and parallel, \
             one variant per state, in document order; `Config::contains` asks whether one is.",
            &nodes,
            |_, id| format!("The state `{}`.", escaped(id)),
            VOCABULARY_DERIVE,
        );
        impl_head(out, layout, "Node", "document", &nodes);
        method(
            out,
            &["The state's id in the source document."],
            "pub const fn id(self) -> &'static str",
            "state_id(self.index())",
        );
        out.push('\n');
        positions(out, layout, &nodes);
        out.push('\n');
        by_position(out, layout, "Node", &nodes, ir.states.len());
        out.push_str("}\n\n");
        lookup(
            out,
            layout,
            Lookup {
                indent: 0,
                keys: "POSITION_BY_ID",
                path: "",
                key_doc: "The ids of the states, history states included, sorted.",
                at_doc: "The position of the state of each id of `POSITION_BY_ID`.",
                docs: &["The position of the state with this id, history states included."],
                sig: "fn position_of(id: &str) -> Option<usize>",
                scrutinee: "id",
                entries: ir
                    .states
                    .iter()
                    .enumerate()
                    .map(|(i, s)| (s.id.to_string(), i))
                    .collect(),
                found: "found.copied()",
            },
        );
        out.push('\n');
    }

    /// The name of the typed part of the composite state at `i`.
    fn part_name(&self, i: usize) -> String {
        format!("In{}", self.node_names[i])
    }

    /// The type a state carries in the typed view: its part's, for a
    /// compound or parallel state.
    fn part_of(&self, i: usize) -> Option<String> {
        matches!(
            self.ir.states[i].kind,
            StateKind::Compound | StateKind::Parallel
        )
        .then(|| self.part_name(i))
    }

    /// The children of the state at `i`, `None` for the chart, that can be
    /// active, in document order.
    ///
    /// A state's children are read from the list it records, so that the
    /// typed view, which asks for them once per compound and parallel state,
    /// reads each state once rather than the whole chart per ask.
    fn real_children(&self, of: Option<usize>) -> Vec<usize> {
        let ir = self.ir;
        let real = |&i: &usize| {
            note_child_read();
            ir.states
                .get(i)
                .is_some_and(|s| !matches!(s.kind, StateKind::History(_)))
        };
        match of {
            Some(p) => self
                .index
                .children(state_at(p))
                .iter()
                .map(|k| k.index())
                .filter(real)
                .collect(),
            None => (0..ir.states.len())
                .filter(|&i| {
                    note_child_read();
                    ir.states[i].parent.is_none()
                })
                .filter(real)
                .collect(),
        }
    }

    /// The typed view: `Typed`, `TypedState`, `TypedHistory`, a part per
    /// compound and parallel state, and the conversions.
    fn typed(&self, out: &mut String) {
        let ir = self.ir;
        out.push_str(&self.rendered(TYPED));
        self.typed_enum(out, None);
        for (i, s) in ir.states.iter().enumerate() {
            match s.kind {
                StateKind::Compound => self.typed_enum(out, Some(i)),
                StateKind::Parallel => self.typed_struct(out, i),
                _ => {}
            }
        }
        // The history records, one optional field per history state.
        let histories: Vec<usize> = (0..ir.states.len())
            .filter(|&i| matches!(ir.states[i].kind, StateKind::History(_)))
            .collect();
        doc(
            out,
            0,
            "What each history state of the chart recorded, a field per history state in document",
        );
        doc(
            out,
            0,
            "order: `None` before it records, else the states it recorded.",
        );
        out.push_str("#[allow(dead_code)]\n#[derive(Debug, Clone, Eq, Default)]\n");
        if histories.is_empty() {
            out.push_str("pub struct TypedHistory();\n\n");
        } else {
            out.push_str("pub struct TypedHistory(\n");
            for &h in &histories {
                doc(
                    out,
                    4,
                    &format!("The record of `{}`.", escaped(&ir.states[h].id)),
                );
                out.push_str("    pub Option<Vec<Node>>,\n");
            }
            out.push_str(");\n\n");
        }
        field_eq(out, "TypedHistory", histories.len(), self.layout().width);
        out.push_str("#[allow(dead_code)]\nimpl TypedHistory {\n");
        doc(out, 4, "Each history state's position with its field.");
        out.push_str("    fn records(&self) -> Vec<(usize, &Option<Vec<Node>>)> {\n");
        if histories.is_empty() {
            out.push_str("        Vec::new()\n    }\n\n");
        } else {
            let records: Vec<String> = histories
                .iter()
                .enumerate()
                .map(|(n, h)| format!("({h}, &self.{n})"))
                .collect();
            push_lines(out, 8, &self.call_lines("vec![", &records, "]", 8));
            out.push_str("    }\n\n");
        }
        doc(out, 4, "The records of `history`, a configuration's.");
        // With no history state the records are not read.
        let param = if histories.is_empty() {
            "_history"
        } else {
            "history"
        };
        let _ = writeln!(
            out,
            "    fn read({param}: &BTreeMap<usize, BTreeSet<usize>>) -> TypedHistory {{"
        );
        let args: Vec<String> = histories
            .iter()
            .map(|h| format!("record(history, {h})"))
            .collect();
        let call = self.call_lines("TypedHistory(", &args, ")", 8);
        push_lines(out, 8, &call);
        out.push_str("    }\n}\n\n");
    }

    /// `{lead}{args}{close}` at `indent`, as rustfmt lays out a call of short
    /// arguments: on one line while they fit `fn_call_width` and the width,
    /// else one to a line.
    fn call_lines(&self, lead: &str, args: &[String], close: &str, indent: usize) -> Vec<String> {
        let joined = args.join(", ");
        let one = format!("{lead}{joined}{close}");
        if joined.len() <= CALL_WIDTH && indent + one.len() <= self.layout().width {
            return vec![one];
        }
        let mut lines = vec![lead.to_string()];
        lines.extend(args.iter().map(|a| format!("    {a},")));
        lines.push(close.to_string());
        lines
    }

    /// The typed part of the compound state at `of`, or `TypedState` for the
    /// chart: an enum of its children, a composite child carrying its part.
    fn typed_enum(&self, out: &mut String, of: Option<usize>) {
        let layout = self.layout();
        let ir = self.ir;
        let (ty, owner, docs) = match of {
            None => (
                "TypedState".to_string(),
                self.engine_item("ROOT"),
                "The active top-level state of the chart, with what is active below it."
                    .to_string(),
            ),
            Some(c) => (
                self.part_name(c),
                c.to_string(),
                format!(
                    "The active child of the compound state `{}`, with what is active below it.",
                    escaped(&ir.states[c].id)
                ),
            ),
        };
        let kids = self.real_children(of);
        doc(out, 0, &docs);
        out.push_str(TYPED_ATTRS);
        if kids.is_empty() {
            let _ = writeln!(out, "pub enum {ty} {{}}\n");
        } else {
            let _ = writeln!(out, "pub enum {ty} {{");
            for &k in &kids {
                doc(
                    out,
                    4,
                    &format!("The state `{}`.", escaped(&ir.states[k].id)),
                );
                match self.part_of(k) {
                    // rustfmt breaks a variant too wide for the line.
                    Some(part) if 4 + self.node_names[k].len() + part.len() + 3 > layout.width => {
                        let _ =
                            writeln!(out, "    {}(\n        {part},\n    ),", self.node_names[k]);
                    }
                    Some(part) => {
                        let _ = writeln!(out, "    {}({part}),", self.node_names[k]);
                    }
                    None => {
                        let _ = writeln!(out, "    {},", self.node_names[k]);
                    }
                }
            }
            out.push_str("}\n\n");
        }
        impl_part(out, &ty, layout.width);
        out.push_str(
            "    fn collect(&self, active: &mut BTreeSet<usize>) {\n        \
             active.insert(self.at());\n        \
             if let Some(inner) = self.inner() {\n            \
             inner.collect(active);\n        }\n    }\n\n",
        );
        // Each variant through a short alias, so that no line holds a name
        // of the chart beside an expression rustfmt would break.
        let aliases = |out: &mut String, of: &[usize]| {
            for &k in of {
                let _ = writeln!(out, "        use {ty}::{} as V{k};\n", self.node_names[k]);
            }
        };
        out.push_str("    fn read(active: &BTreeSet<usize>) -> Result<Self, ConfigError> {\n");
        aliases(out, &kids);
        let _ = writeln!(
            out,
            "        let this = match {}(active, {owner})? {{",
            self.active_child()
        );
        for &k in &kids {
            let _ = match self.part_of(k) {
                Some(_) => writeln!(out, "            {k} => V{k}(part(active)?),"),
                None => writeln!(out, "            {k} => V{k},"),
            };
        }
        let _ = writeln!(out, "            _ => return Err(none_of({owner})),");
        out.push_str("        };\n        Ok(this)\n    }\n}\n\n");
        let _ = writeln!(out, "#[allow(dead_code)]\nimpl {ty} {{");
        doc(out, 4, "The position of the active state.");
        out.push_str("    fn at(&self) -> usize {\n");
        aliases(out, &kids);
        out.push_str("        match self {\n");
        for &k in &kids {
            let _ = match self.part_of(k) {
                Some(_) => writeln!(out, "            V{k}(_) => {k},"),
                None => writeln!(out, "            V{k} => {k},"),
            };
        }
        out.push_str("        }\n    }\n\n");
        let composite: Vec<usize> = kids
            .iter()
            .copied()
            .filter(|&k| self.part_of(k).is_some())
            .collect();
        doc(
            out,
            4,
            "The part below the active state, for a compound or parallel one.",
        );
        out.push_str("    fn inner(&self) -> Option<&dyn TypedPart> {\n");
        if composite.is_empty() {
            out.push_str("        None\n");
        } else {
            aliases(out, &composite);
            out.push_str("        match self {\n");
            for &k in &composite {
                let _ = writeln!(out, "            V{k}(inner) => Some(inner),");
            }
            if composite.len() < kids.len() {
                out.push_str("            _ => None,\n");
            }
            out.push_str("        }\n");
        }
        out.push_str("    }\n}\n\n");
    }

    /// The typed part of the parallel state at `p`: a struct of a field per
    /// region that is compound or parallel, in document order.
    fn typed_struct(&self, out: &mut String, p: usize) {
        let ir = self.ir;
        let ty = self.part_name(p);
        let regions = self.real_children(Some(p));
        let parts: Vec<usize> = regions
            .iter()
            .copied()
            .filter(|&r| self.part_of(r).is_some())
            .collect();
        doc(
            out,
            0,
            &format!(
                "The regions of the parallel state `{}`, a field for each compound or parallel one,",
                escaped(&ir.states[p].id)
            ),
        );
        doc(out, 0, "in document order; an atomic region has none.");
        out.push_str(TYPED_STRUCT_ATTRS);
        if parts.is_empty() {
            let _ = writeln!(out, "pub struct {ty}();\n");
        } else {
            let _ = writeln!(out, "pub struct {ty}(");
            for &r in &parts {
                doc(
                    out,
                    4,
                    &format!("The region `{}`.", escaped(&ir.states[r].id)),
                );
                let _ = writeln!(out, "    pub {},", self.part_name(r));
            }
            out.push_str(");\n\n");
        }
        field_eq(out, &ty, parts.len(), self.layout().width);
        impl_part(out, &ty, self.layout().width);
        out.push_str("    fn collect(&self, active: &mut BTreeSet<usize>) {\n");
        let mut field = 0;
        let mut i = 0;
        while i < regions.len() {
            let r = regions[i];
            if self.part_of(r).is_some() {
                let _ = writeln!(out, "        active.insert({r});");
                let _ = writeln!(out, "        self.{field}.collect(active);");
                field += 1;
                i += 1;
                continue;
            }
            let run = consecutive_run(&regions[i..], |s| self.part_of(s).is_none());
            if run >= LOOP_RUN {
                let last = regions[i + run - 1];
                let _ = writeln!(
                    out,
                    "        for r in {r}..={last} {{\n            active.insert(r);\n        }}"
                );
                i += run;
            } else {
                let _ = writeln!(out, "        active.insert({r});");
                i += 1;
            }
        }
        out.push_str("    }\n\n");
        out.push_str("    fn read(active: &BTreeSet<usize>) -> Result<Self, ConfigError> {\n");
        let mut i = 0;
        while i < regions.len() {
            let r = regions[i];
            let run = consecutive_run(&regions[i..], |_| true);
            if run >= LOOP_RUN {
                let last = regions[i + run - 1];
                let _ = writeln!(
                    out,
                    "        for r in {r}..={last} {{\n            region(active, {p}, r)?;\n        }}"
                );
                i += run;
            } else {
                let _ = writeln!(out, "        region(active, {p}, {r})?;");
                i += 1;
            }
        }
        let args: Vec<String> = parts.iter().map(|_| "part(active)?".to_string()).collect();
        push_lines(out, 8, &self.call_lines("let this = Self(", &args, ");", 8));
        out.push_str("        Ok(this)\n    }\n}\n\n");
    }

    /// Entry and exit action constants and the action names.
    pub(super) fn actions(&self, out: &mut String) {
        let layout = self.layout();
        let ir = self.ir;
        for (i, s) in ir.states.iter().enumerate() {
            if let Some(name) = &self.entry_names[i] {
                doc(
                    out,
                    0,
                    &format!("Entry actions of `{}`, as action indices.", escaped(&s.id)),
                );
                let items = ids(s.on_entry_ids.iter().map(|a| a.index()));
                let lead = format!("pub const {name}:");
                push_lines(out, 0, &["#[allow(dead_code)]".to_string()]);
                push_lines(out, 0, &layout.const_lines(&lead, "&[usize]", &items, 0));
                out.push('\n');
            }
            if let Some(name) = &self.exit_names[i] {
                doc(
                    out,
                    0,
                    &format!("Exit actions of `{}`, as action indices.", escaped(&s.id)),
                );
                let items = ids(s.on_exit_ids.iter().map(|a| a.index()));
                let lead = format!("pub const {name}:");
                push_lines(out, 0, &["#[allow(dead_code)]".to_string()]);
                push_lines(out, 0, &layout.const_lines(&lead, "&[usize]", &items, 0));
                out.push('\n');
            }
        }
        let _ = writeln!(
            out,
            "/// The number of entries in the chart's action table.\n\
             #[allow(dead_code)]\n\
             pub const ACTION_COUNT: usize = {};\n",
            ir.actions.len()
        );
        let _ = writeln!(
            out,
            "/// Whether a step may take more than its first microstep: the chart has an\n\
             /// eventless transition without a delay, a transition that an internal event takes\n\
             /// (the event of a top-level `<raise>` or of a send the engine queues, or a\n\
             /// `done.state.<id>`), or content whose events the caller raises\n\
             /// (`needs_content`). When it is false, the state `transition` gives is the one\n\
             /// `Config::step` ends in.\n\
             #[allow(dead_code)]\n\
             pub const FOLLOW_UPS: bool = {};\n",
            self.follow_ups
        );
        let name_doc = "A display name for an action, `None` when the index is out of range.";
        let sig = "pub fn action_name(id: usize) -> Option<&'static str>";
        if ir.actions.is_empty() {
            func(
                out,
                Func {
                    dead: true,
                    indent: 0,
                    docs: &[name_doc],
                    sig,
                    scrutinee: "id",
                    body: Some("None"),
                },
            );
        } else {
            let names: Vec<String> = ir
                .actions
                .iter()
                .map(|a| quoted(&display_name(a)))
                .collect();
            doc(out, 0, "The display name of each action, by index.");
            push_lines(
                out,
                0,
                &layout.const_lines("const ACTION_NAMES:", "&[&str]", &names, 0),
            );
            out.push('\n');
            doc(out, 0, name_doc);
            push_lines(
                out,
                0,
                &[
                    "#[allow(dead_code)]".to_string(),
                    format!("{sig} {{"),
                    "    ACTION_NAMES.get(id).copied()".to_string(),
                    "}".to_string(),
                ],
            );
        }
        out.push('\n');
        let marked = self.marked.iter().enumerate().filter(|(_, m)| **m);
        member(
            out,
            layout,
            "MARKED",
            "The actions `needs_content` marks, by index, in order.",
            marked.map(|(n, _)| n).collect(),
            &[
                "Whether `Config::step`, `Config::fire` and `Config::initial` refuse to return the",
                "action `id`, as `StepError::NeedsContent`: it holds, below an `<if>` or a",
                "`<foreach>`, a `<raise>` or a `<send>` to `#_internal`, or it sends to",
                "`#_internal` an event written as an expression or as content. Its events are the",
                "caller's to report as `Raised`, through `Config::begin_initial` or",
                "`Config::begin` and `Config::resume`. The marking over-approximates: a branch",
                "the caller never takes still marks its action. False for an index out of range.",
            ],
            "pub fn needs_content(id: usize) -> bool",
        );
    }

    /// The action descriptors: the texts, the nested lists and `ACTIONS`.
    pub(super) fn descriptors(&self, out: &mut String) {
        let layout = self.layout();
        super::actions::Descriptors::new(&self.ir.guards).write(
            out,
            &self.ir.actions,
            layout.width,
            |lead, ty, items| layout.const_lines(lead, ty, items, 0),
        );
    }

    /// The private tables the engine reads.
    pub(super) fn tables(&self, out: &mut String) {
        let layout = self.layout();
        let ir = self.ir;
        let index = &self.index;
        let all: Vec<usize> = (0..ir.states.len()).collect();
        let initial = layout.const_lines(
            "const INITIAL_ENTRY:",
            "&[usize]",
            &ids(ir.initial_entry.entry.iter().map(|s| s.index())),
            0,
        );
        push_lines(out, 0, &initial);
        out.push('\n');
        // The compound states the chart's first entry enters by default, whose
        // initial content runs after their entry actions.
        let defaults = self.stored_defaults(&ir.initial_entry.entry, &ir.initial);
        let initial_defaults =
            layout.const_lines("const INITIAL_DEFAULTS:", "&[usize]", &ids(defaults), 0);
        push_lines(out, 0, &initial_defaults);
        out.push('\n');
        // The end of each state's subtree, so that the engine reads the
        // active states below a state as one range of positions.
        let ends: Vec<String> = all
            .iter()
            .map(|&i| index.subtree_end(state_at(i)).unwrap_or(i + 1).to_string())
            .collect();
        doc(
            out,
            0,
            "One past the position of the last state of each state's subtree, by position.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const END:", "&[usize]", &ends, 0),
        );
        out.push('\n');
        // The name of each state's done event, so that the engine queues it
        // without writing it.
        let done: Vec<String> = ir
            .states
            .iter()
            .map(|s| quoted(&format!("done.state.{}", s.id)))
            .collect();
        doc(
            out,
            0,
            "The name of the event `done.state.<id>` of each state, by position.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const DONE:", "&[&str]", &done, 0),
        );
        out.push('\n');
        self.takers(out);

        // Every table below is a constant read by a body of the same size
        // whatever the chart (`listed`, `keyed`).
        let ids_of: Vec<String> = ir.states.iter().map(|s| quoted(&s.id)).collect();
        doc(out, 0, "The id of each state, by position.");
        push_lines(
            out,
            0,
            &layout.const_lines("const STATE_IDS:", "&[&str]", &ids_of, 0),
        );
        out.push('\n');
        out.push_str(
            "const fn state_id(i: usize) -> &'static str {\n    \
             if i < STATE_IDS.len() {\n        \
             STATE_IDS[i]\n    \
             } else {\n        \
             \"\"\n    \
             }\n}\n\n",
        );
        let root = self.engine_item("ROOT");
        let parents: Vec<String> = all
            .iter()
            .map(|&i| {
                index
                    .parent(state_at(i))
                    .map_or_else(|| root.clone(), |p| p.index().to_string())
            })
            .collect();
        doc(
            out,
            0,
            "The parent of each state, by position, `ROOT` for a state at the top level.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const PARENTS:", "&[usize]", &parents, 0),
        );
        out.push('\n');
        let _ = writeln!(
            out,
            "fn parent(i: usize) -> Option<usize> {{\n    \
             PARENTS.get(i).copied().filter(|&p| p != {root})\n}}\n"
        );
        let kinds: Vec<String> = ir
            .states
            .iter()
            .map(|s| {
                let tag = match s.kind {
                    StateKind::Atomic => 0,
                    StateKind::Compound => 1,
                    StateKind::Parallel => 2,
                    StateKind::Final => 3,
                    StateKind::History(crate::model::HistoryKind::Shallow) => 4,
                    StateKind::History(crate::model::HistoryKind::Deep) => 5,
                };
                tag.to_string()
            })
            .collect();
        doc(
            out,
            0,
            "The kind of each state, by position: atomic 0, compound 1, parallel 2, final 3,",
        );
        doc(out, 0, "shallow history 4 and deep history 5.");
        push_lines(
            out,
            0,
            &layout.const_lines("const KINDS:", "&[usize]", &kinds, 0),
        );
        out.push('\n');
        out.push_str(
            "fn kind_tag(i: usize) -> usize {\n    KINDS.get(i).copied().unwrap_or(0)\n}\n\n",
        );
        let by_state = |name: &'static str,
                        what: &'static str,
                        sig: &'static str,
                        lists: Vec<Vec<usize>>| Listed {
            name,
            what,
            sig,
            scrutinee: "i",
            index: None,
            lists,
        };
        let by_row = |name: &'static str,
                      what: &'static str,
                      sig: &'static str,
                      lists: Vec<Vec<usize>>| Listed {
            name,
            what,
            sig,
            scrutinee: "id",
            index: None,
            lists,
        };
        listed(
            out,
            layout,
            by_state(
                "KIDS",
                "The children of each state, by position, one list after another.",
                "fn kids(i: usize) -> &'static [usize]",
                all.iter()
                    .map(|&i| {
                        let kids = index.children(state_at(i));
                        kids.iter().map(|k| k.index()).collect()
                    })
                    .collect(),
            ),
        );
        listed(
            out,
            layout,
            by_state(
                "INITIAL_OF",
                "The initial states of each state, by position, one list after another.",
                "fn initial_of(i: usize) -> &'static [usize]",
                all.iter().map(|&i| self.initial_of(i)).collect(),
            ),
        );
        let actions_of = |list: &[crate::resolve::ActionId]| -> Vec<usize> {
            list.iter().map(|a| a.index()).collect()
        };
        listed(
            out,
            layout,
            by_state(
                "INITIAL_CONTENT",
                "The actions of each state's initial content, by position, one list after another.",
                "fn initial_content(i: usize) -> &'static [usize]",
                ir.states
                    .iter()
                    .map(|s| actions_of(&s.initial_action_ids))
                    .collect(),
            ),
        );
        listed(
            out,
            layout,
            by_row(
                "BY_DEFAULT",
                "The compound states each row enters by default, by row, one list after another.",
                "fn by_default(id: usize) -> &'static [usize]",
                ir.transitions
                    .iter()
                    .map(|t| self.stored_defaults(&t.exit_entry.entry, &t.targets))
                    .collect(),
            ),
        );
        listed(
            out,
            layout,
            by_state(
                "ON_ENTRY",
                "The entry actions of each state, by position, one list after another.",
                "fn on_entry(i: usize) -> &'static [usize]",
                ir.states
                    .iter()
                    .map(|s| actions_of(&s.on_entry_ids))
                    .collect(),
            ),
        );
        listed(
            out,
            layout,
            by_state(
                "ON_EXIT",
                "The exit actions of each state, by position, one list after another.",
                "fn on_exit(i: usize) -> &'static [usize]",
                ir.states
                    .iter()
                    .map(|s| actions_of(&s.on_exit_ids))
                    .collect(),
            ),
        );
        keyed(
            out,
            layout,
            Keyed {
                keys: "RAISED",
                keys_doc: "The actions that queue an event, in order.",
                values: "RAISED_EVENTS",
                values_doc: "The event each action of `RAISED` queues.",
                ty: "&str",
                docs: &[],
                sig: "fn raised(id: usize) -> Option<&'static str>",
                scrutinee: "id",
                key: "id",
                entries: ir
                    .actions
                    .iter()
                    .enumerate()
                    .filter_map(|(n, a)| Some((n, quoted(super::content::queued_event(a)?))))
                    .collect(),
            },
        );
        // The rows into a history state from inside its parent, whose domain
        // the engine takes from the states the history state restores or its
        // default enters: each one's targets as written, and whether it is
        // internal.
        let through =
            |t: &ResolvedTransition| matches!(t.exit_entry.domain, Domain::ThroughHistory { .. });
        listed(
            out,
            layout,
            by_row(
                "THROUGH",
                "The targets of each row into a history state from inside its parent, by row.",
                "fn through(id: usize) -> &'static [usize]",
                ir.transitions
                    .iter()
                    .map(|t| {
                        if through(t) {
                            t.targets.iter().map(|s| s.index()).collect()
                        } else {
                            Vec::new()
                        }
                    })
                    .collect(),
            ),
        );
        listed(
            out,
            layout,
            by_row(
                "OVERLAPPING",
                "The targets of each row one of which may, replaced, lie below another, by row.",
                "fn overlapping(id: usize) -> &'static [usize]",
                ir.transitions
                    .iter()
                    .map(|t| {
                        if may_overlap(&self.index, &t.targets) {
                            t.targets.iter().map(|s| s.index()).collect()
                        } else {
                            Vec::new()
                        }
                    })
                    .collect(),
            ),
        );
        member(
            out,
            layout,
            "INTERNAL_ROWS",
            "The rows of `through` that are internal, in order.",
            ir.transitions
                .iter()
                .enumerate()
                .filter(|(_, t)| through(t) && t.transition_type == TransitionType::Internal)
                .map(|(id, _)| id)
                .collect(),
            &[],
            "fn internal_row(id: usize) -> bool",
        );
        self.history_defaults(out);
        // The delayed rows: those without an event wait for their timer, and
        // each state's own, as positions in `TIMERS`.
        let delayed: Vec<usize> = (0..ir.transitions.len())
            .filter(|&id| ir.transitions[id].delay.is_some())
            .collect();
        member(
            out,
            layout,
            "WAITING",
            "The rows with a delay and no event, which wait for their timer, in order.",
            delayed
                .iter()
                .copied()
                .filter(|&id| ir.transitions[id].descriptors.is_empty())
                .collect(),
            &[],
            "fn waits(id: usize) -> bool",
        );
        // Each row's position in `TIMERS`, if it has one, read once per row.
        let mut slot: Vec<Option<usize>> = vec![None; ir.transitions.len()];
        for (at, &id) in delayed.iter().enumerate() {
            if let Some(s) = slot.get_mut(id) {
                *s = Some(at);
            }
        }
        listed(
            out,
            layout,
            by_state(
                "TIMERS_OF",
                "The delayed rows of each state, as places in `TIMERS`, by position.",
                "fn timers_of(i: usize) -> &'static [usize]",
                ir.states
                    .iter()
                    .map(|s| {
                        s.transitions
                            .iter()
                            .filter_map(|t| {
                                note_timer_probe();
                                slot.get(t.index()).copied().flatten()
                            })
                            .collect()
                    })
                    .collect(),
            ),
        );
        self.timers(out, &delayed);
    }

    /// The states whose own rows take each event, by the names their
    /// descriptors give, for the engine's `takers`: `takers_of`, a binary
    /// search of the names, sorted, then the states of the name's place; the
    /// states with a row on `*`; and those with an eventless row that does
    /// not wait for its timer. Each list is in document order, each state
    /// once.
    fn takers(&self, out: &mut String) {
        let layout = self.layout();
        let ir = self.ir;
        let mut by_name: std::collections::BTreeMap<&str, Vec<usize>> = Default::default();
        let (mut any, mut eventless) = (Vec::new(), Vec::new());
        let push = |list: &mut Vec<usize>, s: usize| {
            if list.last() != Some(&s) {
                list.push(s);
            }
        };
        for (s, state) in ir.states.iter().enumerate() {
            for row in state.transitions.iter().filter_map(|&t| ir.transition(t)) {
                if row.descriptors.is_empty() {
                    if row.delay.is_none() {
                        push(&mut eventless, s);
                    }
                    continue;
                }
                for d in &row.descriptors {
                    match d.name() {
                        Some(name) => push(by_name.entry(name).or_default(), s),
                        None => push(&mut any, s),
                    }
                }
            }
        }
        for (name, what, list) in [
            (
                "ANY_TAKERS",
                "The states with a row whose descriptor is `*`, in order.",
                any,
            ),
            (
                "EVENTLESS_TAKERS",
                "The states with an eventless row that does not wait for its timer, in order.",
                eventless,
            ),
        ] {
            doc(out, 0, what);
            let lead = format!("const {name}:");
            push_lines(
                out,
                0,
                &layout.const_lines(&lead, "&[usize]", &ids(list), 0),
            );
            out.push('\n');
        }
        let sig = "fn takers_of(name: &str) -> &'static [usize]";
        if by_name.is_empty() {
            func(
                out,
                Func {
                    dead: false,
                    indent: 0,
                    docs: &[],
                    sig,
                    scrutinee: "name",
                    body: Some("&[]"),
                },
            );
            out.push('\n');
            return;
        }
        let names: Vec<String> = by_name.keys().map(|n| quoted(n)).collect();
        doc(
            out,
            0,
            "The names the descriptors of the rows give, sorted.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const TAKER_NAMES:", "&[&str]", &names, 0),
        );
        out.push('\n');
        listed(
            out,
            layout,
            Listed {
                name: "TAKERS",
                what: "The states with a row under each name of `TAKER_NAMES`, one list after another.",
                sig: "fn takers_at(at: usize) -> &'static [usize]",
                scrutinee: "at",
                index: None,
                lists: by_name.into_values().collect(),
            },
        );
        let _ = writeln!(
            out,
            "{sig} {{\n    \
             match TAKER_NAMES.binary_search(&name) {{\n        \
             Ok(at) => takers_at(at),\n        \
             Err(_) => &[],\n    \
             }}\n}}\n"
        );
    }

    /// `history_default`: the history states that write a default, sorted,
    /// and the targets and actions of each default, by its place among them.
    /// A default the history state does not write, its parent's default
    /// entry, has none: the engine reads it from the parent.
    fn history_defaults(&self, out: &mut String) {
        let layout = self.layout();
        let mut keys = Vec::new();
        let (mut targets, mut actions) = (Vec::new(), Vec::new());
        for (i, s) in self.ir.states.iter().enumerate() {
            if !matches!(s.kind, StateKind::History(_)) {
                continue;
            }
            if let Some(HistoryDefaultTargets::Written {
                targets: written,
                action_ids,
            }) = s.history_default.as_ref().map(|d| &d.targets)
            {
                keys.push(i);
                targets.push(written.iter().map(|t| t.index()).collect());
                actions.push(action_ids.iter().map(|a| a.index()).collect());
            }
        }
        let sig = "fn history_default(i: usize) -> Option<(&'static [usize], &'static [usize])>";
        if keys.is_empty() {
            func(
                out,
                Func {
                    dead: false,
                    indent: 0,
                    docs: &[],
                    sig,
                    scrutinee: "i",
                    body: Some("None"),
                },
            );
            out.push('\n');
            return;
        }
        let by_default =
            |name: &'static str, what: &'static str, sig: &'static str, lists: Vec<Vec<usize>>| {
                Listed {
                    name,
                    what,
                    sig,
                    scrutinee: "at",
                    index: None,
                    lists,
                }
            };
        listed(
            out,
            layout,
            by_default(
                "HISTORY_TARGETS",
                "The targets of the default of each history state of `HISTORY_DEFAULTS`.",
                "fn history_targets(at: usize) -> &'static [usize]",
                targets,
            ),
        );
        listed(
            out,
            layout,
            by_default(
                "HISTORY_ACTIONS",
                "The actions of the default of each history state of `HISTORY_DEFAULTS`.",
                "fn history_actions(at: usize) -> &'static [usize]",
                actions,
            ),
        );
        doc(out, 0, "The history states that write a default, in order.");
        push_lines(
            out,
            0,
            &layout.const_lines("const HISTORY_DEFAULTS:", "&[usize]", &ids(keys), 0),
        );
        out.push('\n');
        let _ = writeln!(
            out,
            "{sig} {{\n    \
             let at = HISTORY_DEFAULTS.binary_search(&i).ok()?;\n    \
             Some((history_targets(at), history_actions(at)))\n}}\n"
        );
    }

    /// `TIMERS`, every delayed row of the chart with its state and delay, in
    /// the order of the transition table.
    fn timers(&self, out: &mut String, delayed: &[usize]) {
        let ir = self.ir;
        out.push_str(
            "/// Every delayed transition of the chart, in the order of the transition table:\n\
             /// the state that defines it, the transition and its delay.\n\
             #[allow(dead_code)]\n",
        );
        if delayed.is_empty() {
            out.push_str("pub const TIMERS: &[Timer] = &[];\n\n");
            return;
        }
        // rustfmt hugs a lone element: `&[Timer {` ... `}];`.
        let (open, pad, close) = if delayed.len() == 1 {
            ("pub const TIMERS: &[Timer] = &[Timer {\n", "", "}];\n\n")
        } else {
            ("pub const TIMERS: &[Timer] = &[\n", "    ", "];\n\n")
        };
        out.push_str(open);
        for &id in delayed {
            let t = &ir.transitions[id];
            let Some(d) = t.delay else {
                continue;
            };
            let state = ir
                .state(t.source)
                .map_or_else(String::new, |s| quoted(&s.id));
            let fixed = match d.fixed() {
                Ok(length) => format!(
                    "Some(std::time::Duration::new({}, {}))",
                    length.as_secs(),
                    length.subsec_nanos()
                ),
                Err(_) => "None".to_string(),
            };
            let fields = [
                format!("state: {state},"),
                format!("transition: Transition::T{id},"),
                "delay: Delay {".to_string(),
                format!("    years: {},", d.years()),
                format!("    months: {},", d.months()),
                format!("    weeks: {},", d.weeks()),
                format!("    days: {},", d.days()),
                format!("    hours: {},", d.hours()),
                format!("    minutes: {},", d.minutes()),
                format!("    seconds: {},", d.seconds()),
                format!("    nanos: {},", d.nanos()),
                format!("    text: {},", quoted(&d.to_string())),
                format!("    fixed: {fixed},"),
                "},".to_string(),
            ];
            if delayed.len() > 1 {
                let _ = writeln!(out, "{pad}Timer {{");
            }
            for field in fields {
                let _ = writeln!(out, "{pad}    {field}");
            }
            if delayed.len() > 1 {
                let _ = writeln!(out, "{pad}}},");
            }
        }
        out.push_str(close);
    }

    /// The `ROWS` table, every transition once in the order of the IR's
    /// table, and the `rows` function: each leaf's rows as positions in it.
    pub(super) fn rows(&self, out: &mut String) {
        let layout = self.layout();
        match self.facts.as_slice() {
            [] => out.push_str("const ROWS: &[Row] = &[];\n"),
            [only] => {
                // rustfmt hugs a lone element: `&[Row {` ... `}];`.
                let mut lines = vec!["const ROWS: &[Row] = &[Row {".to_string()];
                self.row_fields(only, 4, &mut lines);
                lines.push("}];".to_string());
                push_lines(out, 0, &lines);
            }
            facts => {
                let mut lines = vec!["const ROWS: &[Row] = &[".to_string()];
                for r in facts {
                    lines.push("    Row {".to_string());
                    self.row_fields(r, 8, &mut lines);
                    lines.push("    },".to_string());
                }
                lines.push("];".to_string());
                push_lines(out, 0, &lines);
            }
        }
        out.push('\n');
        listed(
            out,
            layout,
            Listed {
                name: "LEAF_ROWS",
                what: "The rows each state of `State` tries, in priority order, one list after another.",
                sig: "fn rows(state: State) -> &'static [usize]",
                scrutinee: "state",
                index: Some("state as usize"),
                lists: self.leaf_rows.clone(),
            },
        );
    }

    /// The name of the guard at `id` in the `Guard` enum.
    fn guard_name(&self, id: crate::resolve::GuardId) -> &str {
        &self.guard_names[id.index()]
    }

    /// The states active when `leaf` is the only leaf: it and its
    /// ancestors, by position, in document order.
    fn of_leaf(&self, leaf: usize) -> Vec<usize> {
        let mut active = vec![leaf];
        let mut cur = self.index.parent(state_at(leaf));
        while let Some(p) = cur {
            active.push(p.index());
            cur = self.index.parent(p);
        }
        active.sort_unstable();
        active
    }

    /// The actions of the first microstep of the row `r` taken when `leaf`
    /// is the only leaf of a sequential chart, as `(id, phase, owner)`:
    /// the exit actions of the states it exits, innermost first, the row's
    /// actions, the entry actions of the states it enters, outermost first,
    /// each compound state entered by default followed by its initial content,
    /// and, when it enters a top-level final state, the exit actions of
    /// every state then active, innermost first, as the machine halts.
    ///
    /// A row into a history state is read with its written domain, `upper`,
    /// here: a chart with a history state has no `transition_with_actions`
    /// (it is not sequential), so this function never meets such a row.
    fn first_actions(&self, leaf: usize, r: &RowFacts<'_>) -> Vec<(usize, &'static str, usize)> {
        let ir = self.ir;
        let mut out = Vec::new();
        let push = |out: &mut Vec<(usize, &'static str, usize)>, s: usize, exit: bool| {
            let (ids, phase) = match ir.states.get(s) {
                Some(state) if exit => (&state.on_exit_ids, "Phase::Exit"),
                Some(state) => (&state.on_entry_ids, "Phase::Entry"),
                None => return,
            };
            out.extend(ids.iter().map(|a| (a.index(), phase, s)));
        };
        let mut active = self.of_leaf(leaf);
        let exited: Vec<usize> = match &r.t.exit_entry.domain {
            Domain::Targetless => Vec::new(),
            Domain::Root | Domain::ThroughHistory { upper: None } => active.clone(),
            Domain::State(d) | Domain::ThroughHistory { upper: Some(d) } => active
                .iter()
                .copied()
                .filter(|&x| x != d.index() && self.index.is_descendant(state_at(x), *d))
                .collect(),
        };
        for &s in exited.iter().rev() {
            push(&mut out, s, true);
        }
        out.extend(
            r.t.action_ids
                .iter()
                .map(|a| (a.index(), "Phase::Transition", r.source)),
        );
        if matches!(r.t.exit_entry.domain, Domain::Targetless) {
            return out;
        }
        let mut entered = r.entry.clone();
        entered.sort_unstable();
        // A compound state entered by default runs its initial content after
        // its entry actions.
        let defaults = self.stored_defaults(&r.t.exit_entry.entry, &r.t.targets);
        for &s in &entered {
            push(&mut out, s, false);
            if let (true, Some(state)) = (defaults.contains(&s), ir.states.get(s)) {
                let content = state.initial_action_ids.iter();
                out.extend(content.map(|a| (a.index(), "Phase::Transition", s)));
            }
        }
        active.retain(|s| !exited.contains(s));
        active.extend(entered.iter().copied());
        active.sort_unstable();
        active.dedup();
        let halts = active.iter().any(|&s| {
            ir.states
                .get(s)
                .is_some_and(|st| st.parent.is_none() && st.kind == StateKind::Final)
        });
        if halts {
            for &s in active.iter().rev() {
                push(&mut out, s, true);
            }
        }
        out
    }

    /// The exhaustive `transition` and `transition_with_actions` functions,
    /// when the chart is sequential: `rows_tried` gives the rows to try in
    /// priority order for the events a row of the state names, a state's
    /// other events trying all of its rows; the first that
    /// takes the event and whose guard holds gives the leaf it enters, from
    /// `ROW_LEAF`, and the actions of its first microstep from that state,
    /// a range of `FIRST_ACTIONS`. The output is linear in the rows of the
    /// leaves: a wildcard or a prefix row adds no list.
    pub(super) fn transition(&self, out: &mut String) {
        if !self.sequential {
            return;
        }
        let layout = self.layout();
        let ir = self.ir;
        let mut is_leaf = vec![false; ir.states.len()];
        for &i in &self.leaves {
            is_leaf[i] = true;
        }
        let leaves: Vec<String> = self
            .facts
            .iter()
            .map(|r| match target_leaf(&is_leaf, r) {
                Ok(Some(leaf)) => leaf.to_string(),
                _ => self.engine_item("TARGETLESS"),
            })
            .collect();
        out.push_str(&self.rendered(OF_LEAF));
        doc(
            out,
            0,
            "The leaf each row enters, by row, `TARGETLESS` for a row without a target.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const ROW_LEAF:", "&[usize]", &leaves, 0),
        );
        out.push('\n');

        // The actions of the first microstep of each row of each leaf, one
        // slot for each, in the order of the leaves and of their rows.
        let mut actions: Vec<String> = Vec::new();
        let mut first_at = vec!["0".to_string()];
        let mut leaf_slot = vec!["0".to_string(); ir.states.len()];
        let mut slots = 0;
        for (&i, rows) in self.leaves.iter().zip(&self.leaf_rows) {
            leaf_slot[i] = slots.to_string();
            for &id in rows {
                for (a, phase, owner) in self.first_actions(i, &self.facts[id]) {
                    actions.push(format!("act({a}, {phase}, {owner})"));
                }
                first_at.push(actions.len().to_string());
                slots += 1;
            }
        }
        if !actions.is_empty() {
            out.push_str(
                "/// The action `id`, run in `phase` for the state at `owner`.\n\
                 const fn act(id: usize, phase: Phase, owner: usize) -> ActionRef {\n    \
                 ActionRef {\n        id,\n        phase,\n        state: state_id(owner),\n        \
                 action: &ACTIONS[id],\n    }\n}\n\n",
            );
        }
        doc(
            out,
            0,
            "The actions of the first microstep of each row from each leaf: the slots of one",
        );
        doc(
            out,
            0,
            "leaf after another, and of its rows in the order `rows` gives them.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const FIRST_ACTIONS:", "&[ActionRef]", &actions, 0),
        );
        out.push('\n');
        doc(
            out,
            0,
            "Where the actions of each slot start in `FIRST_ACTIONS`, and where the last ends.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const FIRST_AT:", "&[usize]", &first_at, 0),
        );
        out.push('\n');
        doc(
            out,
            0,
            "The first slot of each leaf, by the state's position.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const LEAF_SLOT:", "&[usize]", &leaf_slot, 0),
        );
        out.push('\n');

        self.rows_tried(out);
        for line in [
            "The state after the first microstep of `event` in `state`, and that microstep's",
            "actions in order, `None` when no transition is enabled, or the error of the first",
            "guard that fails; a transition without a target yields `state`. Raised events,",
            "eventless transitions and `done.state` events that follow are not applied here;",
            "`Config::step` applies them, and `FOLLOW_UPS` says whether a chart has any.",
        ] {
            doc(out, 0, line);
        }
        let _ = write!(
            out,
            "#[allow(dead_code)]\n\
             pub fn transition_with_actions<G: {}>(\n    \
             state: State,\n    \
             event: Event,\n    \
             guards: &G,\n\
             ) -> Result<Option<(State, &'static [ActionRef])>, G::Error> {{\n",
            self.guards_bound()
        );
        out.push_str("    let tried = rows_tried(state, event);\n");
        out.push_str(&self.rendered(TRANSITION_TAIL));
    }

    /// `rows_tried`, the rows `transition_with_actions` tries for a leaf and an
    /// event, from constants: for each event a row of the leaf names, the
    /// rows that take it, up to the first without a guard, which is always
    /// taken, found by a binary search of the sorted pairs of the leaf's place
    /// in `State` and the event's in `Event`; the leaf's other events try all
    /// of its rows. The body is of the same size whatever the chart.
    fn rows_tried(&self, out: &mut String) {
        let layout = self.layout();
        let ir = self.ir;
        let mut keys = Vec::new();
        let mut lists = Vec::new();
        for (s, rows) in self.leaf_rows.iter().enumerate() {
            let facts: Vec<&RowFacts<'a>> = rows.iter().map(|&id| &self.facts[id]).collect();
            // The events the leaf's rows name, as places in the sorted
            // catalogue, in order.
            let mut named: Vec<usize> = facts
                .iter()
                .flat_map(|r| r.t.descriptors.iter())
                .filter_map(|d| {
                    note_tried_probe();
                    d.name()
                })
                .filter_map(|name| ir.events.binary_search_by(|e| e.as_str().cmp(name)).ok())
                .collect();
            named.sort_unstable();
            named.dedup();
            // One pass over the rows, in order: each row joins the list of
            // each named event it takes whose list has not yet met a row
            // without a guard. The named events a descriptor takes are a
            // range of the sorted names, those it is a prefix of.
            let mut tried: Vec<Vec<usize>> = vec![Vec::new(); named.len()];
            let mut open = vec![true; named.len()];
            let mut takes: Vec<usize> = Vec::new();
            for r in &facts {
                takes.clear();
                for d in &r.t.descriptors {
                    note_tried_probe();
                    match d.name() {
                        None => takes.extend(0..named.len()),
                        Some(p) => {
                            let from = named.partition_point(|&n| ir.events[n].as_str() < p);
                            takes.extend(
                                (from..named.len())
                                    .take_while(|&k| ir.events[named[k]].starts_with(p))
                                    .filter(|&k| d.matches(&ir.events[named[k]])),
                            );
                        }
                    }
                }
                takes.sort_unstable();
                takes.dedup();
                for &k in &takes {
                    if open[k] {
                        tried[k].push(r.id);
                        open[k] = r.t.guard_id.is_some();
                    }
                }
            }
            for (n, list) in named.into_iter().zip(tried) {
                keys.push(format!("({s}, {n})"));
                lists.push(list);
            }
        }
        let sig = "fn rows_tried(state: State, event: Event) -> &'static [usize]";
        if keys.is_empty() {
            let _ = writeln!(
                out,
                "fn rows_tried(state: State, _event: Event) -> &'static [usize] {{\n    \
                 rows(state)\n}}\n"
            );
            return;
        }
        doc(
            out,
            0,
            "The leaf and the event of each list of `TRIED`, as places in `State` and `Event`, sorted.",
        );
        push_lines(
            out,
            0,
            &layout.const_lines("const TRIED_KEYS:", "&[(usize, usize)]", &keys, 0),
        );
        out.push('\n');
        listed(
            out,
            layout,
            Listed {
                name: "TRIED",
                what: "The rows to try for each pair of `TRIED_KEYS`, one list after another.",
                sig: "fn tried_at(at: usize) -> &'static [usize]",
                scrutinee: "at",
                index: None,
                lists,
            },
        );
        let _ = writeln!(
            out,
            "{sig} {{\n    \
             match TRIED_KEYS.binary_search(&(state as usize, event as usize)) {{\n        \
             Ok(at) => tried_at(at),\n        \
             Err(_) => rows(state),\n    \
             }}\n}}\n"
        );
    }

    /// What a chart module generated in shared mode holds in place of the engine: its
    /// `Chart`, the engine's types for it, and the engine's `Tables` for it, read from the
    /// module's tables.
    pub(super) fn shared_tail(&self, out: &mut String) {
        out.push_str(&self.rendered(SHARED_TAIL));
        out.push_str(&self.rendered(super::engine::GUARD_FN));
    }

    /// The fields of a row, `pad` columns in from the start of the line.
    fn row_fields(&self, r: &RowFacts<'_>, pad: usize, lines: &mut Vec<String>) {
        let layout = self.layout();
        let sp = " ".repeat(pad);
        let t = r.t;
        let (events, any) = descriptors(t);
        for l in layout.slice_lines("events: ", &events, ",", pad) {
            lines.push(format!("{sp}{l}"));
        }
        lines.push(format!("{sp}any: {any},"));
        match t.guard_id {
            Some(g) => {
                let guard = format!("Guard::{}", self.guard_name(g));
                for l in layout.field_call_lines("guard", "Some", &guard, pad) {
                    lines.push(format!("{sp}{l}"));
                }
            }
            None => lines.push(format!("{sp}guard: None,")),
        }
        lines.push(format!("{sp}source: {},", r.source));
        let domain = domain(&t.exit_entry.domain);
        let domain = match domain.as_str() {
            "ROOT" | "TARGETLESS" => self.engine_item(&domain),
            _ => domain,
        };
        lines.push(format!("{sp}domain: {domain},"));
        let actions = ids(t.action_ids.iter().map(|a| a.index()));
        for l in layout.slice_lines("actions: ", &actions, ",", pad) {
            lines.push(format!("{sp}{l}"));
        }
        for l in layout.slice_lines("entry: ", &ids(r.entry.iter().copied()), ",", pad) {
            lines.push(format!("{sp}{l}"));
        }
    }
}

/// An enum with one documented variant per entry of `variants`, and its
/// `Debug`, which writes the variant's name from a constant of the names in
/// the order of `ALL`, as the derive writes it: a derived `Debug` is a
/// `match` of one arm per variant, which rustc checks in time and memory
/// that grow faster than the enum.
fn enum_block(
    out: &mut String,
    layout: Layout,
    ty: &str,
    docs: &str,
    variants: &[(String, String, usize)],
    variant_doc: impl Fn(usize, &str) -> String,
    derive: &str,
) {
    doc(out, 0, docs);
    // A variant's name comes from the chart: it may share a word with the
    // others or be a word in capitals, and a caller may never name it.
    out.push_str("#[allow(dead_code)]\n#[allow(clippy::enum_variant_names)]\n");
    out.push_str("#[allow(clippy::upper_case_acronyms)]\n");
    out.push_str(derive);
    let head = format!("impl std::fmt::Debug for {ty} {{");
    if variants.is_empty() {
        let _ = writeln!(out, "pub enum {ty} {{}}\n");
        push_lines(
            out,
            0,
            &[
                head,
                "    fn fmt(&self, _f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {"
                    .to_string(),
                "        match *self {}".to_string(),
                "    }".to_string(),
                "}".to_string(),
            ],
        );
        out.push('\n');
        return;
    }
    let _ = writeln!(out, "pub enum {ty} {{");
    for (name, text, key) in variants {
        doc(out, 4, &variant_doc(*key, text));
        let _ = writeln!(out, "    {name},");
    }
    out.push_str("}\n\n");
    let names = format!("{}_VARIANTS", ty.to_ascii_uppercase());
    doc(
        out,
        0,
        &format!("The name of each variant of `{ty}`, in the order of `ALL`, for its `Debug`."),
    );
    let quoted_names: Vec<String> = variants.iter().map(|v| format!("\"{}\"", v.0)).collect();
    let lead = format!("const {names}:");
    // Read only by `Debug`, which the dead-code lint does not count as a use.
    out.push_str("#[allow(dead_code)]\n");
    push_lines(
        out,
        0,
        &layout.const_lines(&lead, "&[&str]", &quoted_names, 0),
    );
    out.push('\n');
    push_lines(
        out,
        0,
        &[
            head,
            "    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {".to_string(),
            format!("        f.write_str({names}[*self as usize])"),
            "    }".to_string(),
            "}".to_string(),
        ],
    );
    out.push('\n');
}

/// `impl Ty {` and the `ALL` constant.
fn impl_head(
    out: &mut String,
    layout: Layout,
    ty: &str,
    order: &str,
    variants: &[(String, String, usize)],
) {
    let _ = writeln!(out, "#[allow(dead_code)]\nimpl {ty} {{");
    doc(out, 4, &format!("Every variant, in {order} order."));
    let items: Vec<String> = variants.iter().map(|v| format!("{ty}::{}", v.0)).collect();
    push_lines(
        out,
        4,
        &layout.const_lines("pub const ALL:", &format!("&[{ty}]"), &items, 4),
    );
    out.push('\n');
}

/// A method of an enum, one level in, whose body is the one line `body`.
fn method(out: &mut String, docs: &[&str], sig: &str, body: &str) {
    for d in docs {
        doc(out, 4, d);
    }
    push_lines(
        out,
        4,
        &[format!("{sig} {{"), format!("    {body}"), "}".to_string()],
    );
}

/// A `pub const fn name(self) -> &'static str` of an enum, reading the
/// text of each variant from the constant `table`, in the order of `ALL`:
/// a variant's discriminant is its place there. An enum of no variants
/// matches on `self` with no arm.
struct Accessor<'a> {
    name: &'a str,
    docs: &'a str,
    table: &'a str,
    table_doc: &'a str,
}

fn table_accessor(
    out: &mut String,
    layout: Layout,
    a: Accessor<'_>,
    variants: &[(String, String, usize)],
) {
    let sig = format!("pub const fn {}(self) -> &'static str", a.name);
    if variants.is_empty() {
        func(
            out,
            Func {
                dead: false,
                indent: 4,
                docs: &[a.docs],
                sig: &sig,
                scrutinee: "self",
                body: None,
            },
        );
        return;
    }
    let texts: Vec<String> = variants.iter().map(|v| quoted(&v.1)).collect();
    doc(out, 4, a.table_doc);
    let lead = format!("const {}:", a.table);
    push_lines(out, 4, &layout.const_lines(&lead, "&[&str]", &texts, 4));
    out.push('\n');
    method(
        out,
        &[a.docs],
        &sig,
        &format!("Self::{}[self as usize]", a.table),
    );
}

/// `pub const fn id(self) -> usize` of an enum whose variants are in the
/// order of their index, so that the index is the discriminant. An enum of
/// no variants matches on `self` with no arm.
fn discriminant(out: &mut String, docs: &str, variants: &[(String, String, usize)]) {
    let sig = "pub const fn id(self) -> usize";
    if variants.is_empty() {
        func(
            out,
            Func {
                dead: false,
                indent: 4,
                docs: &[docs],
                sig,
                scrutinee: "self",
                body: None,
            },
        );
        return;
    }
    method(out, &[docs], sig, "self as usize");
}

/// `index`, the position of a variant of a state enum, read from the
/// constant `POSITION_OF`, in the order of `ALL`.
fn positions(out: &mut String, layout: Layout, variants: &[(String, String, usize)]) {
    let at = ids(variants.iter().map(|v| v.2));
    doc(
        out,
        4,
        "The position of each variant, in the order of `ALL`.",
    );
    push_lines(
        out,
        4,
        &layout.const_lines("const POSITION_OF:", "&[usize]", &at, 4),
    );
    out.push('\n');
    method(
        out,
        &[],
        "const fn index(self) -> usize",
        "Self::POSITION_OF[self as usize]",
    );
}

/// `from_index`, the variant of a state enum at a position, read from the
/// constant `BY_POSITION`: the place in `ALL` of the state at each of the
/// chart's `states` positions, past the end of `ALL` for one of no variant.
fn by_position(
    out: &mut String,
    layout: Layout,
    ty: &str,
    variants: &[(String, String, usize)],
    states: usize,
) {
    let mut places = vec![variants.len(); states];
    for (n, v) in variants.iter().enumerate() {
        if let Some(p) = places.get_mut(v.2) {
            *p = n;
        }
    }
    doc(
        out,
        4,
        "The place in `ALL` of the state at each position, past its end for no variant.",
    );
    push_lines(
        out,
        4,
        &layout.const_lines("const BY_POSITION:", "&[usize]", &ids(places), 4),
    );
    out.push('\n');
    push_lines(
        out,
        4,
        &[
            format!("fn from_index(i: usize) -> Option<{ty}> {{"),
            "    let at = *Self::BY_POSITION.get(i)?;".to_string(),
            "    Self::ALL.get(at).copied()".to_string(),
            "}".to_string(),
        ],
    );
}

/// `impl TypedPart for {ty} {`, broken before `for` as rustfmt breaks a
/// header too wide for the line.
fn impl_part(out: &mut String, ty: &str, width: usize) {
    impl_trait(out, "TypedPart", ty, width);
}

/// `impl {name} for {ty} {`, broken before `for` as rustfmt breaks a header
/// too wide for the line.
fn impl_trait(out: &mut String, name: &str, ty: &str, width: usize) {
    let one = format!("impl {name} for {ty} {{");
    if one.len() <= width {
        let _ = writeln!(out, "{one}");
    } else {
        let _ = writeln!(out, "impl {name}\n    for {ty}\n{{");
    }
}

/// `PartialEq` for the tuple struct `ty` of `fields` fields, comparing them
/// in order as the derive does, each in a statement of its own: the derive
/// joins the comparisons into one expression of `&&`, nested as deep as the
/// fields, which overflows the compiler's stack in macro expansion at tens
/// of thousands of fields, while statements stay flat.
fn field_eq(out: &mut String, ty: &str, fields: usize, width: usize) {
    impl_trait(out, "PartialEq", ty, width);
    let other = if fields == 0 { "_other" } else { "other" };
    let _ = writeln!(out, "    fn eq(&self, {other}: &Self) -> bool {{");
    for n in 0..fields {
        let _ = writeln!(
            out,
            "        if self.{n} != other.{n} {{\n            return false;\n        }}"
        );
    }
    out.push_str("        true\n    }\n}\n\n");
}

/// The derive the vocabularies take: their `Debug` is written by
/// [`enum_block`].
const VOCABULARY_DERIVE: &str = "#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]\n";

/// The traits of `VOCABULARY_DERIVE` and serde's `Serialize` and `Deserialize` in one
/// list, as `rustfmt` merges the two derive attributes.
const MERGED_DERIVE: &str = "Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, \
                             serde::Serialize, serde::Deserialize";

/// The attributes of a part of the typed view.
const TYPED_ATTRS: &str = "#[allow(dead_code)]\n#[allow(clippy::enum_variant_names)]\n\
#[allow(clippy::upper_case_acronyms)]\n#[derive(Debug, Clone, Copy, PartialEq, Eq)]\n";

/// The attributes of the typed part of a parallel state, whose `PartialEq` is written out
/// by [`field_eq`] rather than derived.
const TYPED_STRUCT_ATTRS: &str = "#[allow(dead_code)]\n#[allow(clippy::upper_case_acronyms)]\n\
#[derive(Debug, Clone, Copy, Eq)]\n";

/// `Config::of_leaf`, written for a sequential chart only, in which a leaf
/// names a configuration: a template, as `TRANSITION_TAIL` is.
const OF_LEAF: &str = "#[allow(dead_code)]
impl Config {
    /// The configuration in which `state` is the only leaf: the state and its
    /// ancestors are active and nothing is recorded.
    pub fn of_leaf(state: State) -> Self {
        let mut active = BTreeSet::new();
        let mut cur = Some(state.index());
        while let Some(i) = cur {
            active.insert(i);
            cur = parent(i);
        }
$[        Self {
            active,
            history: BTreeMap::new(),
        }
$|        Self::from_sets(active, BTreeMap::new())
$]    }
}

";

/// The fixed part of the typed view, before the parts of the chart: a template, as
/// `TRANSITION_TAIL` is.
const TYPED: &str =
    "/// The typed view of a configuration: the active state tree, an enum per compound
/// state and a struct per parallel state, and what each history state recorded.
/// `Config::step` stays the one engine: `Typed::step` converts, steps and gives
/// the result, whose configuration converts back.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Typed {
    /// The active states, from the chart's top level down.
    pub state: TypedState,
    /// What each history state recorded.
    pub history: TypedHistory,
}

impl From<Typed> for Config {
    fn from(typed: Typed) -> Config {
        let mut active = BTreeSet::new();
        typed.state.collect(&mut active);
        let mut history = BTreeMap::new();
        for (h, record) in typed.history.records() {
            if let Some(record) = record {
                history.insert(h, record.iter().map(|n| n.index()).collect());
            }
        }
        $[Config { active, history }$|Config::from_sets(active, history)$]
    }
}

impl TryFrom<&Config> for Typed {
    type Error = ConfigError;

    fn try_from(config: &Config) -> Result<Typed, ConfigError> {
        let state = TypedState::read(&config.active)?;
        let history = TypedHistory::read(&config.history);
        Ok(Typed { state, history })
    }
}

#[allow(dead_code)]
impl Typed {
    /// One macrostep for `event` from this configuration, through
    /// `Config::step`.
    pub fn step<G: Guards$[$|<Chart>$]>(
        &self,
        event: Event,
        guards: &G,
    ) -> Result<StepResult, StepError<G::Error>> {
        Config::from(self.clone()).step(event, guards)
    }
}

/// A part of the typed view: the chart's top level, a compound state's enum or
/// a parallel state's struct.
#[allow(dead_code)]
trait TypedPart {
    /// Add the states this part makes active.
    fn collect(&self, active: &mut BTreeSet<usize>);

    /// Read this part from the active states.
    fn read(active: &BTreeSet<usize>) -> Result<Self, ConfigError>
    where
        Self: Sized;
}

/// The part of the typed view below the state the caller reads.
#[allow(dead_code)]
fn part<T: TypedPart>(active: &BTreeSet<usize>) -> Result<T, ConfigError> {
    T::read(active)
}

/// The refusal of a part whose state has no active child.
#[allow(dead_code)]
fn none_of(of: usize) -> ConfigError {
    let state = if of == $[$|engine::$]ROOT { \"\" } else { state_id(of) };
    ConfigError::NoActiveChild { state }
}

/// Whether the region `r` of the parallel state `p` is active.
#[allow(dead_code)]
fn region(active: &BTreeSet<usize>, p: usize, r: usize) -> Result<(), ConfigError> {
    if active.contains(&r) {
        return Ok(());
    }
    let (state, region) = (state_id(p), state_id(r));
    Err(ConfigError::MissingRegion { state, region })
}

/// The record of the history state `h` in `history`.
#[allow(dead_code)]
fn record(history: &BTreeMap<usize, BTreeSet<usize>>, h: usize) -> Option<Vec<Node>> {
    let recorded = history.get(&h)?.iter();
    Some(recorded.filter_map(|&i| Node::from_index(i)).collect())
}

";

/// The snapshot form of a configuration, written with serde.
const SERDE: &str = "/// A configuration to store, and to read back into the module of the same
/// chart only: `Config::snapshot` writes it, `Config::restore` reads it. It holds
/// state ids, never positions, which an edit of the chart moves, and the chart's
/// fingerprint with the version of its procedure, so it is never read into another
/// chart. It is the interpreter's snapshot form, field for field: one JSON text
/// crosses between the engines. serde reads it with unknown fields refused.
#[allow(dead_code)]
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Snapshot {
    /// The fingerprint of the chart the configuration belongs to, `FINGERPRINT` when
    /// this module wrote it.
    pub fingerprint: String,
    /// The version of the fingerprint's procedure, `FINGERPRINT_VERSION` when this module
    /// wrote it.
    pub fingerprint_version: u8,
    /// The ids of the active states, in document order.
    pub active: Vec<String>,
    /// The recorded history, keyed by history state id; values in document order.
    pub history: BTreeMap<String, Vec<String>>,
}

#[allow(dead_code)]
impl Config {
    /// This configuration as state ids, with the chart's fingerprint.
    pub fn snapshot(&self) -> Snapshot {
        let active = self.active_ids().into_iter().map(String::from).collect();
        let history = self.history_ids().into_iter();
        Snapshot {
            fingerprint: FINGERPRINT.to_string(),
            fingerprint_version: FINGERPRINT_VERSION,
            active,
            history: history
                .map(|(h, rec)| (h.to_string(), rec.into_iter().map(String::from).collect()))
                .collect(),
        }
    }

    /// The configuration `snapshot` holds. A snapshot of another chart, or one written
    /// under another version of the fingerprint's procedure, is refused as
    /// `ConfigError::SnapshotMismatch`; the configuration it holds is then refused as
    /// `Config::from_ids` refuses.
    pub fn restore(snapshot: &Snapshot) -> Result<Config, ConfigError> {
        if snapshot.fingerprint_version != FINGERPRINT_VERSION
            || snapshot.fingerprint != FINGERPRINT
        {
            return Err(ConfigError::SnapshotMismatch {
                expected: FINGERPRINT,
                found: snapshot.fingerprint.clone(),
                version: snapshot.fingerprint_version,
            });
        }
        let active: Vec<&str> = snapshot.active.iter().map(String::as_str).collect();
        let records: Vec<Vec<&str>> = snapshot
            .history
            .values()
            .map(|rec| rec.iter().map(String::as_str).collect())
            .collect();
        let history: Vec<(&str, &[&str])> = snapshot
            .history
            .keys()
            .zip(&records)
            .map(|(h, rec)| (h.as_str(), rec.as_slice()))
            .collect();
        Config::from_ids(&active, &history)
    }
}

";

/// What a chart module generated in shared mode holds in place of the engine: a
/// template whose embedded rendering is empty.
const SHARED_TAIL: &str = r#"$[$|/// The chart of this module, as the shared engine reads it: each engine type below is
/// the engine's, for this chart, and this module's tables are the engine's `Tables`.
#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Chart;

pub use engine::{ConfigError, Guards};

/// The engine's `Config`, for this chart.
#[allow(dead_code)]
pub type Config = engine::Config<Chart>;

/// The engine's `Limits`, for this chart: `Limits::default()` with its public fields set,
/// since a struct literal cannot write its private field.
#[allow(dead_code)]
pub type Limits = engine::Limits<Chart>;

/// The engine's `StepResult`, for this chart.
#[allow(dead_code)]
pub type StepResult = engine::StepResult<Chart>;

/// The engine's `LeanStepResult`, for this chart.
#[allow(dead_code)]
pub type LeanStepResult = engine::LeanStepResult<Chart>;

/// The engine's `StepError`, for this chart.
#[allow(dead_code)]
pub type StepError<E> = engine::StepError<Chart, E>;

/// The engine's `Micro`, for this chart.
#[allow(dead_code)]
pub type Micro = engine::Micro<Chart>;

/// The engine's `Microstep`, for this chart.
#[allow(dead_code)]
pub type Microstep = engine::Microstep<Chart>;

/// The engine's `Raised`.
#[allow(dead_code)]
pub type Raised = engine::Raised;

/// The engine's `Outcome`.
#[allow(dead_code)]
pub type Outcome = engine::Outcome;

/// The engine's `ActionRef`, for this chart.
#[allow(dead_code)]
pub type ActionRef = engine::ActionRef<Chart>;

/// The engine's `Phase`.
#[allow(dead_code)]
pub type Phase = engine::Phase;

/// The engine's `Candidate`, for this chart.
#[allow(dead_code)]
pub type Candidate = engine::Candidate<Chart>;

/// The engine's `Available`, for this chart.
#[allow(dead_code)]
pub type Available = engine::Available<Chart>;

/// The engine's `Verdict`, for this chart.
#[allow(dead_code)]
pub type Verdict = engine::Verdict<Chart>;

/// The engine's `Blocked`, for this chart.
#[allow(dead_code)]
pub type Blocked = engine::Blocked<Chart>;

/// The engine's `Context`, for this chart.
#[allow(dead_code)]
pub type Context<'a> = engine::Context<'a, Chart>;

/// The engine's `GuardFn`.
#[allow(dead_code)]
pub type GuardFn<F, Q> = engine::GuardFn<F, Q>;

/// The engine's `Timer`, for this chart.
#[allow(dead_code)]
pub type Timer = engine::Timer<Chart>;

/// The engine's `TimerRequest`, for this chart.
#[allow(dead_code)]
pub type TimerRequest = engine::TimerRequest<Chart>;

/// The engine's `Delay`.
#[allow(dead_code)]
pub type Delay = engine::Delay;

/// The engine's `ActionKind`, for this chart.
#[allow(dead_code)]
pub type ActionKind = engine::ActionKind<Chart>;

/// The engine's `ElseIf`, for this chart.
#[allow(dead_code)]
pub type ElseIf = engine::ElseIf<Chart>;

/// The engine's `ValueOrExpr`.
#[allow(dead_code)]
pub type ValueOrExpr = engine::ValueOrExpr;

/// The engine's `Content`.
#[allow(dead_code)]
pub type Content = engine::Content;

/// The engine's `SendMessage`.
#[allow(dead_code)]
pub type SendMessage = engine::SendMessage;

/// The engine's `Param`.
#[allow(dead_code)]
pub type Param = engine::Param;

/// The engine's `ParamValue`.
#[allow(dead_code)]
pub type ParamValue = engine::ParamValue;

/// The engine's `Row`, for this chart.
type Row = engine::Row<Chart>;

// Every chart module of one engine is generated with the engine's `derive_serde`.
$+[const _: () = assert!(
    engine::DERIVE_SERDE,
    "this module was generated with derive_serde and its engine without"
);
$|const _: () = assert!(
    !engine::DERIVE_SERDE,
    "this module was generated without derive_serde and its engine with it"
);
$]
impl engine::Tables for Chart {
    type State = State;
    type Node = Node;
    type Guard = Guard;
    type Transition = Transition;
    type Event = Event;
    const ROWS: &'static [Row] = ROWS;
    const ACTIONS: &'static [ActionKind] = ACTIONS;
    const TIMERS: &'static [Timer] = TIMERS;
    const INITIAL_ENTRY: &'static [usize] = INITIAL_ENTRY;
    const INITIAL_DEFAULTS: &'static [usize] = INITIAL_DEFAULTS;
    const END: &'static [usize] = END;
    const DONE: &'static [&'static str] = DONE;
    const ANY_TAKERS: &'static [usize] = ANY_TAKERS;
    const EVENTLESS_TAKERS: &'static [usize] = EVENTLESS_TAKERS;
    const MAX_MICROSTEPS: usize = MAX_MICROSTEPS;
    const MAX_ACTIONS: usize = MAX_ACTIONS;
    const MAX_QUEUED_EVENTS: usize = MAX_QUEUED_EVENTS;

    fn state_id(i: usize) -> &'static str {
        state_id(i)
    }

    fn parent(i: usize) -> Option<usize> {
        parent(i)
    }

    fn kind_tag(i: usize) -> usize {
        kind_tag(i)
    }

    fn kids(i: usize) -> &'static [usize] {
        kids(i)
    }

    fn initial_of(i: usize) -> &'static [usize] {
        initial_of(i)
    }

    fn on_entry(i: usize) -> &'static [usize] {
        on_entry(i)
    }

    fn on_exit(i: usize) -> &'static [usize] {
        on_exit(i)
    }

    fn raised(id: usize) -> Option<&'static str> {
        raised(id)
    }

    fn history_default(i: usize) -> Option<(&'static [usize], &'static [usize])> {
        history_default(i)
    }

    fn through(id: usize) -> &'static [usize] {
        through(id)
    }

    fn overlapping(id: usize) -> &'static [usize] {
        overlapping(id)
    }

    fn internal_row(id: usize) -> bool {
        internal_row(id)
    }

    fn waits(id: usize) -> bool {
        waits(id)
    }

    fn timers_of(i: usize) -> &'static [usize] {
        timers_of(i)
    }

    fn initial_content(i: usize) -> &'static [usize] {
        initial_content(i)
    }

    fn by_default(id: usize) -> &'static [usize] {
        by_default(id)
    }

    fn needs_content(id: usize) -> bool {
        needs_content(id)
    }

    fn rows(state: State) -> &'static [usize] {
        rows(state)
    }

    fn quorum_of(transition: Transition) -> Option<u32> {
        quorum_of(transition)
    }

    fn position_of(id: &str) -> Option<usize> {
        position_of(id)
    }

    fn takers_of(name: &str) -> &'static [usize] {
        takers_of(name)
    }

    fn state_index(state: State) -> usize {
        state.index()
    }

    fn state_from_index(i: usize) -> Option<State> {
        State::from_index(i)
    }

    fn node_index(node: Node) -> usize {
        node.index()
    }

    fn transition_at(id: usize) -> Transition {
        Transition::ALL[id]
    }

    fn transition_id(transition: Transition) -> usize {
        transition.id()
    }

    fn event_name(event: Event) -> &'static str {
        event.name()
    }
}
$]"#;

/// The chart-side templates, for the tests of the renderer.
#[cfg(test)]
pub(super) const TEMPLATES: &[(&str, &str)] = &[
    ("TRANSITION_TAIL", TRANSITION_TAIL),
    ("OF_LEAF", OF_LEAF),
    ("TYPED", TYPED),
    ("SHARED_TAIL", SHARED_TAIL),
];

/// Count the rows the timer table looks up in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_timer_probe() {}

#[cfg(test)]
thread_local! {
    /// Rows the timer tables built on this thread looked up.
    static TIMER_PROBES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_timer_probe() {
    TIMER_PROBES.with(|v| v.set(v.get() + 1));
}

/// Count the rows and descriptors the table of the rows tried reads in unit
/// tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_tried_probe() {}

#[cfg(test)]
thread_local! {
    /// Rows and descriptors the tables of the rows tried built on this
    /// thread read.
    static TRIED_PROBES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_tried_probe() {
    TRIED_PROBES.with(|v| v.set(v.get() + 1));
}

/// Count the states the typed view reads to list children in unit tests;
/// nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_child_read() {}

#[cfg(test)]
thread_local! {
    /// States the typed views generated on this thread read to list children.
    static CHILD_READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_child_read() {
    CHILD_READS.with(|v| v.set(v.get() + 1));
}

/// The shortest run of consecutive region positions the generated `collect` and `read` write
/// as one loop. A parallel state of thousands of regions otherwise gives a function of thousands
/// of statements, which rustfmt cannot format within the 1 MB main-thread stack a Windows
/// program gets; a shorter run keeps one line a region, as the output of a small chart reads.
const LOOP_RUN: usize = 8;

/// The length of the run of consecutive positions at the start of `positions` whose members
/// all satisfy `keep`.
fn consecutive_run(positions: &[usize], keep: impl Fn(usize) -> bool) -> usize {
    let mut n = 0;
    while n < positions.len()
        && keep(positions[n])
        && (n == 0 || positions[n] == positions[n - 1] + 1)
    {
        n += 1;
    }
    n
}

#[cfg(test)]
mod tests {
    use super::{CHILD_READS, CLIP, Layout, TIMER_PROBES, TRIED_PROBES, WIDTH, clip, domain};
    use crate::codegen::content::{MARK_STEPS, marking};
    use crate::codegen::{
        CATALOGUE_PROBES, CodegenOptions, FOLLOW_UP_PROBES, WORK, follow_ups, generate,
    };
    use crate::model::transition::TransitionType;
    use crate::model::{Action, ActionKind, HistoryKind, State, Statechart, Transition};
    use crate::resolve::{Domain, StateId};

    /// A parallel state of `n` regions, each of two states, the first going
    /// to the second on `go`.
    fn wide(n: usize) -> crate::resolve::ResolvedChart {
        let regions = (0..n)
            .map(|i| {
                let mut a = State::atomic(format!("a{i}").as_str());
                a.transitions
                    .push(Transition::new("go", format!("b{i}").as_str()));
                let b = State::atomic(format!("b{i}").as_str());
                State::compound(
                    format!("r{i}").as_str(),
                    format!("a{i}").as_str(),
                    vec![a, b],
                )
            })
            .collect();
        let chart = Statechart::new("p", vec![State::parallel("p", regions)]);
        crate::resolve(&chart).expect("the regions resolve")
    }

    /// A chain of `n` states inside a compound state, each going to the next.
    fn chain(n: usize) -> crate::resolve::ResolvedChart {
        let states = (0..n)
            .map(|i| {
                let mut s = State::atomic(format!("s{i}").as_str());
                s.transitions.push(Transition::new(
                    "next",
                    format!("s{}", (i + 1) % n).as_str(),
                ));
                s
            })
            .collect();
        let chart = Statechart::new("top", vec![State::compound("top", "s0", states)]);
        crate::resolve(&chart).expect("the chain resolves")
    }

    /// The row facts built and the leaf flags read while `ir` is generated.
    fn work_of(ir: &crate::resolve::ResolvedChart) -> (usize, usize) {
        WORK.with(|w| w.set((0, 0)));
        let source = generate(ir, &CodegenOptions::default()).expect("generated");
        assert!(!source.is_empty());
        WORK.with(|w| w.get())
    }

    #[test]
    fn generation_builds_each_row_fact_once_and_reads_leaves_by_position() {
        let mut reads = Vec::new();
        for n in [1_000, 3_000] {
            let ir = wide(n);
            let (facts, _) = work_of(&ir);
            assert_eq!(facts, ir.transitions.len(), "{n} regions");
            let ir = chain(n);
            let (facts, leaves) = work_of(&ir);
            assert_eq!(facts, ir.transitions.len(), "a chain of {n}");
            // Each row's entry set read once, by position, for the leaf it
            // enters: a state and the compound above it.
            assert!(leaves <= 2 * n, "{leaves} leaf flags read for {n} rows");
            reads.push(leaves);
        }
        assert!(reads[1] < 4 * reads[0], "{reads:?}");
    }

    #[test]
    fn slice_lines_wraps_at_the_width_and_packs_only_simple_items() {
        // Short numbers are packed; a line ends one column short of the width,
        // but for a single line that holds them all, which may reach it.
        // Thirteen items of three digits and four of four fill a line of
        // items at 12 columns up to the hundredth column.
        let mut items: Vec<String> = (0..17)
            .map(|i| if i < 13 { "100" } else { "1000" }.to_string())
            .collect();
        let lines = Layout { width: WIDTH }.slice_lines("entry: ", &items, ",", 8);
        assert_eq!(lines.len(), 3, "{lines:?}");
        assert_eq!(8 + lines[1].len(), 100, "{lines:?}");
        // One more item: no line holds them all, and each ends short of it.
        items.push("1".to_string());
        let lines = Layout { width: WIDTH }.slice_lines("entry: ", &items, ",", 8);
        assert!(lines.iter().all(|l| 8 + l.len() < 100), "{lines:?}");
        assert_eq!(lines.len(), 4, "{lines:?}");
        // A path of two segments is not simple: one to a line.
        let states: Vec<String> = (1..10).map(|i| format!("State::S{i}")).collect();
        let lines =
            Layout { width: WIDTH }.slice_lines("pub const ALL: &[State] = ", &states, ";", 4);
        assert_eq!(lines.len(), 11, "{lines:?}");
        assert_eq!(lines[1], "    State::S1,");
        // On one line while the items fit the array width, and a single item
        // whatever its width, when the line fits.
        let short: Vec<String> = (0..5).map(|i| i.to_string()).collect();
        assert_eq!(
            Layout { width: WIDTH }.slice_lines("x: ", &short, ",", 8),
            ["x: &[0, 1, 2, 3, 4],"]
        );
        let long = vec![format!("\"{}\"", "e".repeat(70))];
        assert_eq!(
            Layout { width: WIDTH }
                .slice_lines("events: ", &long, ",", 8)
                .len(),
            1
        );
        let two = vec![long[0].clone(), long[0].clone()];
        assert_eq!(
            Layout { width: WIDTH }
                .slice_lines("events: ", &two, ",", 8)
                .len(),
            4
        );
    }

    #[test]
    fn clip_counts_characters_and_keeps_multi_byte_text_whole() {
        let text = "\u{e9}".repeat(CLIP + 5);
        let clipped = clip(&text);
        assert_eq!(clipped.chars().count(), CLIP + 3);
        assert!(clipped.starts_with(&"\u{e9}".repeat(CLIP)));
        assert!(clipped.ends_with("..."));
        assert_eq!(clip("short"), "short");
        assert_eq!(clip(&"a".repeat(CLIP)), "a".repeat(CLIP));
    }

    #[test]
    fn a_packed_slice_line_ends_one_column_short_of_the_width() {
        // The lines rustfmt gives for the items 3 to 59 as a match arm's
        // slice at 8 columns and as a constant's at none: no packed line
        // reaches the hundredth column, where one more item would end.
        let items: Vec<String> = (3..60).map(|i| i.to_string()).collect();
        let arm = Layout { width: WIDTH }.slice_lines("2 => ", &items, ",", 8);
        assert_eq!(arm[0], "2 => &[");
        assert_eq!(
            arm[1],
            "    3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,"
        );
        let constant = Layout { width: WIDTH }.slice_lines("const X: &[usize] = ", &items, ";", 0);
        assert_eq!(
            constant[1],
            "    3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27,"
        );
        assert_eq!(
            constant[2],
            "    28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51,"
        );
        for (indent, lines) in [(8, &arm), (0, &constant)] {
            assert!(lines.iter().all(|l| indent + l.len() < 100), "{lines:?}");
        }
    }

    #[test]
    fn a_domain_through_history_is_written_as_the_domain_its_targets_give() {
        let d = StateId::new(3);
        assert_eq!(domain(&Domain::State(d)), "3");
        assert_eq!(
            domain(&Domain::ThroughHistory { upper: Some(d) }),
            domain(&Domain::State(d))
        );
        assert_eq!(domain(&Domain::ThroughHistory { upper: None }), "ROOT");
        assert_eq!(domain(&Domain::Root), "ROOT");
        assert_eq!(domain(&Domain::Targetless), "TARGETLESS");
        // `c` holds the deep history `h` and `m`, whose `x` enters `h` from
        // inside `c`: the row's domain is written as `c`, where the search
        // ends, and the table `through` names its target, `h`.
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("e", "h"));
        let mut back = Transition::new("back", "h");
        back.transition_type = TransitionType::Internal;
        let mut m = State::compound("m", "x", vec![x, State::atomic("y")]);
        m.transitions.push(back);
        let c = State::compound("c", "m", vec![State::history("h", HistoryKind::Deep), m]);
        let ir = crate::resolve(&Statechart::new("c", vec![c])).expect("resolves");
        let at = |id: &str| ir.state_id(id).map(StateId::index).expect("a state");
        let (c, h) = (at("c"), at("h"));
        let rows: Vec<usize> = (0..ir.transitions.len())
            .filter(|&i| {
                matches!(
                    ir.transitions[i].exit_entry.domain,
                    Domain::ThroughHistory { .. }
                )
            })
            .collect();
        assert_eq!(rows.len(), 2, "both rows enter `h` from inside `c`");
        let source = generate(&ir, &CodegenOptions::default()).expect("generated");
        // Each row's targets, `h` for the two rows and none for the others,
        // one list after another, and where each starts.
        let mut at = vec![0];
        for row in 0..ir.transitions.len() {
            at.push(at[row] + usize::from(rows.contains(&row)));
        }
        let at: Vec<String> = at.iter().map(usize::to_string).collect();
        let table = format!(
            "const THROUGH: &[usize] = &[{h}, {h}];\n\
             /// Where each list of `THROUGH` starts, and where the last ends.\n\
             const THROUGH_AT: &[usize] = &[{}];\n",
            at.join(", ")
        );
        assert!(
            source.contains(&table),
            "the targets in `through`:\n{source}"
        );
        assert!(source.contains(&format!("        domain: {c},\n")));
        let internal = rows
            .iter()
            .copied()
            .find(|&r| ir.transitions[r].transition_type == TransitionType::Internal)
            .expect("the internal row");
        assert!(
            source.contains(&format!(
                "const INTERNAL_ROWS: &[usize] = &[{internal}];\n\nfn internal_row(id: usize) -> bool {{\n    INTERNAL_ROWS.binary_search(&id).is_ok()\n}}"
            )),
            "{source}"
        );
    }

    /// An `<if>` around an `<if>`, `n` deep, the innermost holding a log.
    fn nested(n: usize) -> Action {
        let mut action = Action::log(Some("x".into()), None);
        for _ in 0..n {
            action = Action {
                kind: ActionKind::If {
                    cond: "c".into(),
                    actions: vec![action],
                    else_ifs: Vec::new(),
                    else_actions: None,
                },
            };
        }
        action
    }

    /// A `<foreach>` that holds `n` logs.
    fn wide_foreach(n: usize) -> Action {
        Action {
            kind: ActionKind::Foreach {
                array: "xs".into(),
                item: "x".into(),
                index: None,
                actions: (0..n)
                    .map(|_| Action::log(Some("x".into()), None))
                    .collect(),
            },
        }
    }

    /// The nodes the marking of the one action visits, and its answer.
    fn visits(action: Action) -> (u64, bool) {
        MARK_STEPS.with(|v| v.set(0));
        let marked = marking(&[action]);
        (MARK_STEPS.with(std::cell::Cell::get), marked[0])
    }

    /// A chain of `n` states, each with a row to the next that waits an hour.
    fn delayed_chain(n: usize) -> crate::resolve::ResolvedChart {
        let states = (0..n)
            .map(|i| {
                let mut s = State::atomic(format!("s{i}").as_str());
                s.transitions.push(
                    Transition::eventless(format!("s{}", (i + 1) % n).as_str()).with_delay("PT1H"),
                );
                s
            })
            .collect();
        crate::resolve(&Statechart::new("s0", states)).expect("the chain resolves")
    }

    /// The rows the timer table of `ir` looks up while it is generated.
    fn timer_probes(ir: &crate::resolve::ResolvedChart) -> u64 {
        TIMER_PROBES.with(|v| v.set(0));
        let source = generate(ir, &CodegenOptions::default()).expect("generated");
        assert!(source.contains("fn timers_of(i: usize)"));
        TIMER_PROBES.with(std::cell::Cell::get)
    }

    /// A chain of `n` states, each going to the next on an event of its own.
    fn event_chain(n: usize) -> crate::resolve::ResolvedChart {
        let states = (0..n)
            .map(|i| {
                let mut s = State::atomic(format!("s{i}").as_str());
                s.transitions.push(Transition::new(
                    format!("e{i}"),
                    format!("s{}", (i + 1) % n),
                ));
                s
            })
            .collect();
        crate::resolve(&Statechart::new("s0", states)).expect("the chain resolves")
    }

    /// A compound state `c` of `n` atomic children, holding a row to its
    /// first child on each of `n` events.
    fn inherited_rows(n: usize) -> crate::resolve::ResolvedChart {
        let children = (0..n).map(|i| State::atomic(format!("a{i}"))).collect();
        let mut c = State::compound("c", "a0", children);
        for i in 0..n {
            c.transitions.push(Transition::new(format!("e{i}"), "a0"));
        }
        crate::resolve(&Statechart::new("c", vec![c])).expect("the chart resolves")
    }

    /// The rows and descriptors the table of the rows tried reads while
    /// `ir` is generated.
    fn tried_probes(ir: &crate::resolve::ResolvedChart) -> u64 {
        TRIED_PROBES.with(|v| v.set(0));
        let source = generate(ir, &CodegenOptions::default()).expect("generated");
        assert!(source.contains("fn rows_tried("));
        TRIED_PROBES.with(std::cell::Cell::get)
    }

    #[test]
    fn the_table_of_the_rows_tried_reads_each_row_of_a_leaf_once_per_event_it_names() {
        // A leaf of the chain names one event: its rows are read for that
        // event, not for each event of the chart, so twice the states cost
        // at most twice the reads, and a constant, where a pass over every
        // event for each leaf is quadratic.
        let [small, large] = [500, 1_000].map(|n| tried_probes(&event_chain(n)));
        println!("rows tried: {small} probes at 500 states, {large} at 1,000");
        assert!(large <= 2 * small + 4, "{large} at 1,000 against {small}");
        // Each leaf of `c` inherits its `n` rows on `n` events, and the table
        // holds a list for each leaf and event, n * n of them: the reads stay
        // within a constant of each list, where a scan of every row for each
        // event is cubic.
        let [small, large] = [100_u64, 200].map(|n| {
            let probes = tried_probes(&inherited_rows(n as usize));
            assert!(probes >= n * n, "{probes} probes for {n} leaves");
            probes
        });
        println!("rows tried: {small} probes at 100 rows, {large} at 200");
        assert!(large <= 4 * small + 4, "{large} at 200 against {small}");
    }

    /// A parallel state of `n` regions, each going from its first state to
    /// its final state on an event of its own.
    fn finals_on_events_of_their_own(n: usize) -> crate::resolve::ResolvedChart {
        let regions = (0..n)
            .map(|i| {
                let mut a = State::atomic(format!("a{i}").as_str());
                a.transitions
                    .push(Transition::new(format!("e{i}"), format!("f{i}")));
                State::compound(
                    format!("r{i}").as_str(),
                    format!("a{i}").as_str(),
                    vec![a, State::final_state(format!("f{i}").as_str())],
                )
            })
            .collect();
        crate::resolve(&Statechart::new("p", vec![State::parallel("p", regions)]))
            .expect("the chart resolves")
    }

    #[test]
    fn the_search_for_a_row_that_takes_an_internal_event_is_linear() {
        // No row takes a `done.state` event of a region or of `p`: each row's
        // descriptor is looked up once among the internal names and their
        // parts before a `.`, so twice the regions cost at most twice the
        // probes, and a constant, where a match of each descriptor against
        // each name is quadratic.
        let [small, large] = [500, 1_000].map(|n| {
            let ir = finals_on_events_of_their_own(n);
            FOLLOW_UP_PROBES.with(|v| v.set(0));
            assert!(!follow_ups(&ir));
            FOLLOW_UP_PROBES.with(std::cell::Cell::get)
        });
        println!("follow-up probes: {small} at 500 regions, {large} at 1,000");
        assert!(large <= 2 * small + 4, "{large} at 1,000 against {small}");
    }

    #[test]
    fn the_internal_events_the_catalogue_lacks_are_found_in_linear_probes() {
        // The `done.state` event of each region and of `p` is an internal
        // event the catalogue of `e{i}` lacks: one walk reads the sorted
        // catalogue and the sorted internal events side by side, where a
        // search of the catalogue for each is quadratic.
        let [small, large] = [500, 1_000].map(|n| {
            let ir = finals_on_events_of_their_own(n);
            CATALOGUE_PROBES.with(|v| v.set(0));
            let source = generate(&ir, &CodegenOptions::default()).expect("generated");
            assert!(source.contains("done.state.p"));
            CATALOGUE_PROBES.with(std::cell::Cell::get)
        });
        println!("catalogue probes: {small} at 500 regions, {large} at 1,000");
        assert!(large <= 2 * small + 4, "{large} at 1,000 against {small}");
    }

    /// The states the typed view of `ir` reads to list children while it is
    /// generated.
    fn child_reads(ir: &crate::resolve::ResolvedChart) -> u64 {
        CHILD_READS.with(|v| v.set(0));
        let source = generate(ir, &CodegenOptions::default()).expect("generated");
        assert!(source.contains("pub struct TypedHistory"));
        CHILD_READS.with(std::cell::Cell::get)
    }

    /// A parallel state of `n` regions that fills every table of a module:
    /// each region has initial content and a deep history whose default it
    /// writes with an action, its first state entry and exit actions, a
    /// guarded row with a quorum and a delayed row, its second a raise and
    /// a row back through the history, and a final state.
    fn every_table(n: usize) -> crate::resolve::ResolvedChart {
        let log = || Action::log(Some("x".into()), None);
        let regions = (0..n)
            .map(|i| {
                let mut h = State::history(format!("h{i}").as_str(), HistoryKind::Deep);
                h.transitions
                    .push(Transition::eventless(format!("a{i}").as_str()).with_action(log()));
                let mut a = State::atomic(format!("a{i}").as_str());
                a.on_entry.push(log());
                a.on_exit.push(log());
                a.transitions.push(
                    Transition::new("go", format!("b{i}").as_str())
                        .with_guard(format!("g{i}").as_str())
                        .with_quorum(2),
                );
                a.transitions
                    .push(Transition::eventless(format!("b{i}").as_str()).with_delay("PT1H"));
                let mut b = State::atomic(format!("b{i}").as_str());
                b.on_entry.push(Action::raise(format!("e{i}").as_str()));
                b.transitions
                    .push(Transition::new("back", format!("h{i}").as_str()));
                b.transitions
                    .push(Transition::new("finish", format!("f{i}").as_str()));
                let mut r = State::compound(
                    format!("r{i}").as_str(),
                    format!("a{i}").as_str(),
                    vec![h, a, b, State::final_state(format!("f{i}").as_str())],
                );
                r.initial_actions.push(log());
                r
            })
            .collect();
        let chart = Statechart::new("p", vec![State::parallel("p", regions)]);
        crate::resolve(&chart).expect("the regions resolve")
    }

    /// The most arms of any `match` of `source`: the lines one level below
    /// a line that opens a `match`, up to its closing brace, that hold `=>`.
    fn widest_match(source: &str) -> usize {
        let lines: Vec<&str> = source.lines().collect();
        let indent = |l: &str| l.len() - l.trim_start().len();
        let mut widest = 0;
        for (at, line) in lines.iter().enumerate() {
            let trimmed = line.trim_start();
            if !(trimmed.starts_with("match ") || trimmed.contains(" match "))
                || !line.ends_with('{')
            {
                continue;
            }
            let arm = indent(line) + 4;
            let arms = lines[at + 1..]
                .iter()
                .take_while(|l| l.trim().is_empty() || indent(l) >= arm)
                .filter(|l| indent(l) == arm && l.contains("=>"))
                .count();
            widest = widest.max(arms);
        }
        widest
    }

    /// A tree of compound states of four children each, `depth` levels deep,
    /// whose leaves each have a guarded row on an event of their own and a
    /// row on `next` to the first leaf: a sequential chart, whose module
    /// writes `transition_with_actions`, with rows to try for each leaf,
    /// while each type of its typed view has four variants.
    fn every_leaf(depth: usize) -> crate::resolve::ResolvedChart {
        fn node(id: String, depth: usize, first: &str) -> State {
            if depth == 0 {
                let mut s = State::atomic(id.as_str());
                s.on_entry.push(Action::log(Some("x".into()), None));
                s.transitions.push(
                    Transition::new(format!("e{id}").as_str(), id.as_str())
                        .with_guard(format!("g{id}").as_str()),
                );
                s.transitions.push(Transition::new("next", first));
                return s;
            }
            let kids = (0..4)
                .map(|k| node(format!("{id}{k}"), depth - 1, first))
                .collect();
            State::compound(id.as_str(), format!("{id}0").as_str(), kids)
        }
        let first = format!("s{}", "0".repeat(depth));
        let chart = Statechart::new("s", vec![node("s".to_string(), depth, &first)]);
        crate::resolve(&chart).expect("the tree resolves")
    }

    #[test]
    fn no_match_of_a_generated_module_grows_with_its_chart() {
        // rustc checks a `match` in time that grows with the square of its
        // arms: a table of one arm per state, row or action keeps the module
        // of a chart of the largest admitted size from compiling. The wide
        // chart fills every table of the engine; the sequential one adds
        // `transition_with_actions`.
        let widest = |ir: crate::resolve::ResolvedChart, tables: &[&str]| {
            let source = generate(&ir, &CodegenOptions::default()).expect("generated");
            for table in tables {
                assert!(
                    source.contains(table),
                    "{table} at {} states",
                    ir.states.len()
                );
            }
            (ir.states.len(), widest_match(&source))
        };
        let engine = ["fn history_default(i: usize)", "fn raised(id: usize)"];
        let sequential = ["pub fn transition_with_actions<G: Guards>("];
        for (what, small, large) in [
            (
                "wide",
                widest(every_table(40), &engine),
                widest(every_table(120), &engine),
            ),
            (
                "sequential",
                widest(every_leaf(3), &sequential),
                widest(every_leaf(4), &sequential),
            ),
        ] {
            println!(
                "the widest match of the {what} chart: {} arms at {} states, {} at {}",
                small.1, small.0, large.1, large.0
            );
            assert!(large.0 > 2 * small.0, "{} states then {}", small.0, large.0);
            assert_eq!(
                large.1, small.1,
                "the widest match of the {what} chart at {} and {} states",
                small.0, large.0
            );
            // A table of one arm per region or leaf would hold forty at the
            // smaller size.
            assert!(small.1 < 40, "{what}: {} arms", small.1);
        }
    }

    #[test]
    fn the_typed_view_reads_each_state_a_bounded_number_of_times() {
        // A parallel state of n compound regions: listing each composite
        // state's children by a pass over the whole chart reads n squared
        // states.
        let (small, large) = (child_reads(&wide(500)), child_reads(&wide(1_000)));
        println!("{small} reads at n, {large} at 2n");
        assert!(small >= 1_000, "{small} reads for 500 regions");
        assert!(
            large <= 2 * small + 4,
            "{large} reads at 2n against {small} at n"
        );
    }

    #[test]
    fn the_timer_table_is_linear_in_the_delayed_rows() {
        let (small, large) = (
            timer_probes(&delayed_chain(500)),
            timer_probes(&delayed_chain(1_000)),
        );
        println!("{small} lookups at n, {large} at 2n");
        assert!(small >= 500, "{small} lookups for 500 rows");
        assert!(
            large <= 2 * small + 4,
            "{large} lookups at 2n against {small} at n"
        );
    }

    #[test]
    fn the_marking_table_is_linear_in_the_action_nodes() {
        for (shape, small, large) in [
            ("nested", visits(nested(15)), visits(nested(30))),
            (
                "wide",
                visits(wide_foreach(1_000)),
                visits(wide_foreach(2_000)),
            ),
        ] {
            println!("{shape}: {} visits at n, {} at 2n", small.0, large.0);
            assert!(!small.1 && !large.1, "{shape}: no raise, no mark");
            assert!(small.0 >= 16, "{shape}: {} visits", small.0);
            assert!(
                large.0 <= 2 * small.0 + 4,
                "{shape}: {} visits at 2n against {} at n",
                large.0,
                small.0
            );
        }
        // A raise below an `<if>` marks its action in the generated table.
        let mut raise = nested(2);
        if let ActionKind::If { actions, .. } = &mut raise.kind {
            actions.push(Action {
                kind: ActionKind::Raise { event: "go".into() },
            });
        }
        assert!(visits(raise).1, "a raise below an <if> marks its action");
        let mut s = State::atomic("s");
        s.on_entry.push(nested(1));
        let mut t = State::atomic("t");
        let mut r = nested(1);
        if let ActionKind::If { actions, .. } = &mut r.kind {
            actions.push(Action {
                kind: ActionKind::Raise { event: "go".into() },
            });
        }
        t.on_entry.push(r);
        let ir = crate::resolve(&Statechart::new("s", vec![s, t])).expect("resolves");
        let source = generate(&ir, &CodegenOptions::default()).expect("generated");
        let marked: Vec<usize> = (0..ir.actions.len())
            .filter(|&i| {
                matches!(&ir.actions[i].kind, ActionKind::If { actions, .. } if actions.len() == 2)
            })
            .collect();
        assert_eq!(marked.len(), 1);
        assert!(
            source.contains(&format!("const MARKED: &[usize] = &[{}];\n", marked[0])),
            "{source}"
        );
        assert!(
            source.contains(
                "pub fn needs_content(id: usize) -> bool {\n    MARKED.binary_search(&id).is_ok()\n}"
            ),
            "{source}"
        );
    }

    /// A compound state `c` of `children` atomic children: `children + 1`
    /// states.
    fn flat(children: usize) -> crate::resolve::ResolvedChart {
        let children = (0..children)
            .map(|i| State::atomic(format!("s{i}")))
            .collect();
        let chart = Statechart::new("c", vec![State::compound("c", "s0", children)]);
        crate::resolve::resolve(&chart).expect("resolves")
    }

    /// The atomic state `s` with `rows` targetless rows, the `i`th of the
    /// event `event(i)` and the guard `guard(i)`, and a row raising each of
    /// `raised`.
    fn rows_of(
        rows: usize,
        event: impl Fn(usize) -> String,
        guard: impl Fn(usize) -> Option<String>,
        raised: &[&str],
    ) -> crate::resolve::ResolvedChart {
        let mut s = State::atomic("s");
        for i in 0..rows {
            let mut row = Transition::new(event(i), "s");
            row.targets.clear();
            if let Some(g) = guard(i) {
                row = row.with_guard(g);
            }
            s.transitions.push(row);
        }
        for name in raised {
            let mut row = Transition::new("raise", "s").with_action(Action::raise(*name));
            row.targets.clear();
            s.transitions.push(row);
        }
        crate::resolve::resolve(&Statechart::new("s", vec![s])).expect("resolves")
    }

    #[test]
    fn generate_refuses_a_chart_past_the_size_a_module_is_measured_to_compile_with() {
        use crate::codegen::{CodegenError, MAX_CHART_SIZE, MAX_CHART_SIZE_WITH_SERDE, Namespace};
        let limit = MAX_CHART_SIZE;
        let opts = CodegenOptions::default();
        let refused_at = |namespace, count, limit| {
            Err::<String, _>(CodegenError::TooLargeToCompile {
                namespace,
                count,
                limit,
            })
        };
        let refused = |namespace, count| refused_at(namespace, count, limit);
        let event = |i: usize| format!("e{i}");
        let guard = |i: usize| Some(format!("g{i}"));
        let none = |_: usize| None;
        // States: a compound state of `limit - 1` children is `limit` states.
        let at = flat(limit - 1);
        assert_eq!(at.states.len(), limit);
        assert!(generate(&at, &opts).is_ok());
        assert_eq!(
            generate(&flat(limit), &opts),
            refused(Namespace::State, limit + 1)
        );
        // Events: the catalogue, then each raised event it lacks.
        let at = rows_of(limit, event, none, &[]);
        assert_eq!(at.events.len(), limit);
        assert!(generate(&at, &opts).is_ok());
        assert_eq!(
            generate(&rows_of(limit + 1, event, none, &[]), &opts),
            refused(Namespace::Event, limit + 1)
        );
        // `limit - 1` rows of their own events and the row of `raise` give
        // `limit` events; a raised event the catalogue holds adds none, and
        // one it lacks adds one.
        assert!(generate(&rows_of(limit - 1, event, none, &["e0"]), &opts).is_ok());
        assert_eq!(
            generate(&rows_of(limit - 1, event, none, &["e0", "past"]), &opts),
            refused(Namespace::Event, limit + 1)
        );
        // Guard texts.
        let at = rows_of(limit, |_| "go".to_string(), guard, &[]);
        assert_eq!(at.guards.len(), limit);
        assert!(generate(&at, &opts).is_ok());
        assert_eq!(
            generate(&rows_of(limit + 1, |_| "go".to_string(), guard, &[]), &opts),
            refused(Namespace::Guard, limit + 1)
        );
        // With serde, the limit is the lower one.
        let serde = CodegenOptions::default().with_derive_serde(true);
        let limit = MAX_CHART_SIZE_WITH_SERDE;
        assert!(generate(&flat(limit - 1), &serde).is_ok());
        assert_eq!(
            generate(&flat(limit), &serde),
            refused_at(Namespace::State, limit + 1, limit)
        );
        assert_eq!(
            generate(&rows_of(limit + 1, event, none, &[]), &serde),
            refused_at(Namespace::Event, limit + 1, limit)
        );
    }
}
