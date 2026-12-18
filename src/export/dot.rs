use std::fmt::{self, Write as _};

use std::borrow::Cow;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::ops::Range;

use compact_str::CompactString;

use super::{IndentCache, drawn_walk, note_inside};
use crate::model::{InvokeSource, State, StateKind, Statechart, Transition, ValueOrExpr, Visit};
use crate::resolve::{chart_default_entry, default_entry};

/// Export a statechart as a DOT graph, writing to an `impl fmt::Write` sink.
///
/// State colors follow lifecycle categories:
/// - Atomic: `#4A90D9` (blue)
/// - Compound: `#7B68EE` (purple)
/// - Parallel: `#FF8C00` (orange)
/// - Final: `#2ECC71` (green)
/// - History: `#95A5A6` (grey)
///
/// Every state is a node, named by its id unless an earlier state has the
/// same id (see below for two states of one id), and a compound or parallel
/// state a cluster. A transition from or to such a state starts or ends at the
/// boundary of its cluster (`ltail`, `lhead`), unless its other end is inside
/// the cluster or it goes from the state to itself: then it starts or ends at
/// a small ring drawn inside the cluster, which stands for the state. A
/// compound state has a point inside its cluster with an edge to each state
/// it enters by default that is drawn inside it, and the chart a start node
/// with an edge to each state it enters first, so that several initial
/// targets read as one entry, as a fork does. A transition is written in
/// the cluster of its source
/// when its target is inside that cluster too, and at the top level
/// otherwise, since Graphviz puts a node in every cluster whose statements
/// name it. A transition with several targets is drawn as one edge from its
/// source, carrying the label, to a small point, its fork, and one edge
/// without a label from the fork to each target, so one transition to two
/// targets never draws like two transitions; the fork stands beside its
/// source, in the cluster that holds the source. An edge's label is the
/// event, the guard in brackets, the delay after `⏱` and the quorum after
/// `⚡`, and inside each part `[`, `]`, `⏱` and `⚡` are shown as `\u{...}`, so
/// a drawn label decodes to exactly one event, guard, delay and quorum; an
/// internal transition has a hollow arrowhead. A leaf state shows the
/// summaries of its entry and exit actions on lines `entry/ ...` and `exit/
/// ...`, and then one summary `invoke(src)` per invocation, in the order
/// written, on a line `invoke/ ...` (summaries joined by `, `, with `(`, `)`
/// and `,` inside an argument or a custom action's name shown as
/// `\u{...}`, so a custom action never draws like a built-in one), and a
/// history state shows `H` (shallow) or `H*` (deep) on its last line. A
/// transition without a target, which changes no state, is no edge: it is
/// a line of its state, after the `invoke/` line of a leaf and on the label
/// of the cluster of a compound or parallel state, in UML's notation of an
/// internal transition: the text its edge would carry, then `/ ` and the
/// summaries of its actions when it has any (`tick [g] / raise(x)`), with
/// `/` inside the text shown as `\u{2F}`; one with neither text nor actions
/// is the line `/`.
///
/// In a node name a quotation mark is written as `\"`, a backslash as `\\`, a
/// control character, tab and line breaks included, as `\x` and two hex
/// digits, and a noncharacter (U+FFFE, U+FFFF and the 64 other code points
/// Unicode sets aside) as `\u{...}` with its hex code, so two different ids
/// are always two different nodes, and the picture Graphviz writes, which
/// holds the names, is well-formed XML. A label shows every character as it
/// is, except a backslash, shown as `\\`, a control character, shown as `\x`
/// and two hex digits, white space other than one space between two other
/// characters, a character that draws nothing or reorders what is drawn
/// (Unicode Default_Ignorable_Code_Point and Bidi_Control, Unicode 18.0.0)
/// and a noncharacter, shown as `\u{...}` with its hex code, and the empty
/// text, shown as `\(empty)`. The code points a label draws so decode to
/// exactly one text: two different texts never draw the same code points.
/// What a font makes of those code points is outside this: a glyph without
/// ink that neither property names, two sequences that Unicode holds
/// equivalent, and letters of different scripts that look alike may still
/// draw alike. These forms were checked against Graphviz 15.1 with the
/// repository's script `scripts/dot_oracle.py`, which runs Graphviz over the
/// DOT text of charts with hostile ids and texts (every ASCII punctuation
/// character at each place of a text, backslashes, entities, white space, the
/// export's own escape texts) and reads the drawn text from its SVG; the
/// tests of the crate assert the same forms without Graphviz. A target or an
/// initial that names no drawn state (no state has it, or it is a child of a
/// state that is neither compound nor parallel) is a node of the top level
/// with a label of its own.
///
/// Every state is drawn at every depth: the states are taken from one walk
/// of the chart that keeps its own stack, a cluster opens when the walk
/// enters its state and closes when it leaves it, and whether a name lies
/// inside a cluster is answered from the pre-order positions of the states
/// in constant steps, so a chart of any depth is drawn in time linear in
/// its states and targets. A line deeper than
/// [`Depth::CEILING`](crate::Depth::CEILING) +
/// [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH) + 5 levels is indented as
/// one that deep, so the text grows linearly with the depth.
///
/// The graph asks Graphviz for one ranking of the whole graph
/// (`newrank=true`). With its default ranking, cluster by cluster, Graphviz
/// 15.1 fails on some charts whose transitions run in a circle through two
/// compound or parallel states and a state outside them: it reports "trouble
/// in init_rank" and loses edges.
///
/// Two states with one id are two nodes: the first drawn state with the id
/// is named by it, and each later one by the id followed by `\@` and its
/// pre-order position (its cluster is `cluster_` and that name, its anchor
/// that name followed by `\@`); both are labelled with the id. A
/// transition, an initial or a default entry that names the id ends at the
/// first. `validate` refuses such a chart (`DuplicateStateId`).
/// [`write_dot_with`] draws chosen compound and parallel states folded,
/// each as one node.
///
/// What is not drawn, and what is assumed:
/// - The default-entry point of a compound state whose default state is a
///   state outside the compound state or is no state.
/// - The child states of a final, an atomic or a history state, with their
///   transitions, and the initial of such a state. `validate` refuses child
///   states on an atomic and a history state.
/// - The entry and exit actions of a compound or parallel state, and the
///   actions of a transition with a target (those of a transition without
///   a target are drawn on its state's line, as above).
/// - An action of a leaf state is drawn as its summary (`raise(e)`,
///   `send(e)`, `assign(location)`, `log(label)`, `cancel(id)`, `if(...)`,
///   `foreach(array)`, `script()`, or a custom action's name); its other
///   fields are not drawn. A send and a cancel show the value arm of their
///   event and send id, and nothing in the parentheses for an expression
///   arm or a message that is not an event.
/// - An invocation of a leaf state is drawn as `invoke(src)` with the value
///   arm of its `src`, and as `invoke()` otherwise; its other fields are not
///   drawn. The invocations of a compound or parallel state are not drawn.
/// - The chart's name, datamodel, binding, version and namespace.
pub fn write_dot(chart: &Statechart, out: &mut impl fmt::Write) -> fmt::Result {
    write_dot_with(chart, &DotOptions::default(), out)
}

/// The options of the DOT export: which compound and parallel states are
/// drawn folded.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DotOptions {
    /// The ids of the compound and parallel states drawn folded. An id that
    /// names no compound or parallel state, or no state, is ignored.
    pub fold: BTreeSet<CompactString>,
}

impl DotOptions {
    /// Options that fold the compound and parallel states with these ids.
    pub fn folding<I, S>(ids: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        Self {
            fold: ids.into_iter().map(Into::into).collect(),
        }
    }
}

/// Export a statechart as a DOT graph drawn with `options`, writing to an
/// `impl fmt::Write` sink.
///
/// The chart is drawn as [`write_dot`] draws it, except for the states
/// `options` folds. A folded compound or parallel state is one ordinary
/// node, a box in the colour of its kind, with no cluster and no anchor,
/// labelled as a leaf state is: its id, its `entry/`, `exit/` and `invoke/`
/// lines and the lines of its transitions without a target. The states
/// inside it are not drawn. An edge to or from a state inside it ends at its
/// node. A transition whose two ends both lie in the folded state (the state
/// itself or a state inside it) is not drawn, except a transition of the
/// folded state to itself, which is drawn as a loop; a transition with
/// several targets keeps the others. An edge to or from a folded state is
/// drawn once, however many transitions draw it alike. A folded state inside
/// another folded state is drawn by the outer one. When an id repeats,
/// every compound or parallel state with it is folded.
pub fn write_dot_with(
    chart: &Statechart,
    options: &DotOptions,
    out: &mut impl fmt::Write,
) -> fmt::Result {
    let cache = IndentCache::new();
    let layout = Layout::new(chart, options);
    // The edges to or from a folded state written so far.
    let mut once = Written::default();

    out.write_str("digraph statechart {\n")?;
    out.write_str("  rankdir=TB;\n")?;
    out.write_str("  node [fontname=\"Helvetica\", fontsize=11];\n")?;
    out.write_str("  edge [fontname=\"Helvetica\", fontsize=9];\n")?;
    out.write_str("  compound=true;\n")?;
    // One ranking of the whole graph: ranking cluster by cluster, Graphviz
    // fails on some transitions that run in a circle through two clusters.
    out.write_str("  newrank=true;\n\n")?;

    // Entry point.
    let start = layout.start.as_str();
    out.write_str("  ")?;
    out.write_str(start)?;
    out.write_str(" [shape=point, width=0.2, height=0.2];\n")?;
    // One edge from the start node to each state the chart enters first, so
    // that several initial targets read as one entry, as a fork does.
    for initial in chart_default_entry(chart) {
        let end = layout.resolve(initial);
        write_line(out, &mut once, layout.is_folded(end), |line| {
            line.write_str("  ")?;
            line.write_str(start)?;
            line.write_str(" -> ")?;
            layout.write_endpoint(line, end)?;
            if layout.is_cluster(end) {
                line.write_str(" [lhead=\"cluster_")?;
                line.write_str(&layout.end_name(end))?;
                line.write_str("\"]")?;
            }
            line.write_str(";\n")
        })?;
    }
    out.write_str("\n")?;

    // Emit states, in one walk of the drawn states: a compound or parallel
    // state opens its cluster when the walk enters it and closes it when the
    // walk leaves it, and the states inside a folded state are passed over.
    // A top-level state is at depth 0, as in the parser and every other
    // walker; the indentation is one level deeper than the depth.
    note_walk();
    for visit in drawn_walk(chart) {
        match visit {
            Visit::Enter { index, depth, .. } => {
                if let Some(drawn) = layout.drawn_at(index) {
                    open_state(out, drawn, depth, &cache, &layout, &mut once)?;
                }
            }
            Visit::Leave { index, depth, .. } => {
                if let Some(drawn) = layout.drawn_at(index) {
                    close_state(out, drawn, depth, &cache, &layout, &mut once)?;
                }
            }
        }
    }

    // Transitions whose target is outside the cluster of their source are
    // written at the top level, where naming a node puts it in no cluster.
    // A state at the top level writes every edge where it closes.
    for drawn in layout.drawn.iter().filter(|d| d.holder.is_some()) {
        for edge in layout.edges_of(drawn) {
            for &end in layout.ends(edge) {
                if !layout.written_in(drawn.holder, end) {
                    emit_edge_to(out, "  ", drawn, edge, end, &layout, &mut once)?;
                }
            }
        }
    }

    // A name that only the initial or a transition mentions (no drawn state
    // has it) is a node of the top level with a label of its own. Without
    // one Graphviz draws the node from its name, and its label rules drop
    // the backslash of the `\x` that `escape_dot` writes for a control
    // character, where the label form `\\x` is drawn as `\x`.
    let mut labelled: HashSet<&str> = HashSet::new();
    for &name in &layout.names {
        if labelled.insert(name) {
            out.write_str("  \"")?;
            out.write_str(&escape_dot(name))?;
            out.write_str("\" [label=\"")?;
            out.write_str(&escape_dot_label(name))?;
            out.write_str("\"];\n")?;
        }
    }

    out.write_str("}\n")
}

/// Export a statechart as a DOT graph for Graphviz rendering.
///
/// State colors follow lifecycle categories:
/// - Atomic: `#4A90D9` (blue)
/// - Compound: `#7B68EE` (purple)
/// - Parallel: `#FF8C00` (orange)
/// - Final: `#2ECC71` (green)
/// - History: `#95A5A6` (grey)
///
/// See [`write_dot`] for how states, transitions and names are written.
pub fn to_dot(chart: &Statechart) -> String {
    to_dot_with(chart, &DotOptions::default())
}

/// Export a statechart as a DOT graph drawn with `options`; see
/// [`write_dot_with`] for what the options change.
pub fn to_dot_with(chart: &Statechart, options: &DotOptions) -> String {
    let estimated_states = chart.states.len() * 4;
    let mut out = String::with_capacity(200 + estimated_states * 150);
    // Writing to a String never fails.
    let _ = write_dot_with(chart, options, &mut out);
    out
}

/// Write the line that `line` writes, straight into `out`, unless `folded`
/// is true: then the line is built first and written only when the same
/// line is not written already, so that an edge to or from a folded state is
/// drawn once.
fn write_line<W: fmt::Write>(
    out: &mut W,
    once: &mut Written,
    folded: bool,
    line: impl FnOnce(&mut dyn fmt::Write) -> fmt::Result,
) -> fmt::Result {
    if !folded {
        return line(out);
    }
    let mut text = std::mem::take(&mut once.line);
    text.clear();
    let written = line(&mut text).and_then(|()| {
        if once.keep(&text) {
            out.write_str(&text)
        } else {
            Ok(())
        }
    });
    once.line = text;
    written
}

/// The lines to or from a folded state written so far, each kept once.
///
/// The text of every line kept is one string, and the lines are found by a
/// hash of their text, so a line is built, looked up and kept with nothing
/// allocated for it alone: what is allocated grows only as the string, the
/// list and the table double.
#[derive(Default)]
struct Written {
    /// The line being built, kept between lines for its capacity.
    line: String,
    /// The text of every line kept, one after the other.
    text: String,
    /// Each line kept: its place in `text`, and the line kept before it
    /// with the same hash.
    kept: Vec<(Range<usize>, Option<usize>)>,
    /// The last line kept with each hash.
    last: HashMap<u64, usize>,
}

impl Written {
    /// Keep `line` and return `true`, or return `false` when the same line is
    /// kept already.
    fn keep(&mut self, line: &str) -> bool {
        let mut hasher = DefaultHasher::new();
        line.hash(&mut hasher);
        let hash = hasher.finish();
        let previous = self.last.get(&hash).copied();
        let mut at = previous;
        while let Some((place, before)) = at.and_then(|i| self.kept.get(i)) {
            if self.text.get(place.clone()) == Some(line) {
                return false;
            }
            at = *before;
        }
        let start = self.text.len();
        self.text.push_str(line);
        self.last.insert(hash, self.kept.len());
        self.kept.push((start..self.text.len(), previous));
        true
    }
}

/// Escape a string for use inside a DOT quoted string that names a node or
/// a cluster.
///
/// `"` is written as `\"` and `\` as `\\`, every control character as `\x`
/// and two hex digits, and every noncharacter (see `is_noncharacter`) as
/// `\u{`, its hex code and `}`. Graphviz reads `\"` in a quoted string as
/// `"` and keeps every other backslash, so in a name as Graphviz reads it
/// each backslash is followed by a second backslash, by `x` or by `u`: read
/// from the left, every backslash starts exactly one of the three forms, so
/// the escaping is one to one, and two different strings never name one
/// node.
///
/// A `%` at the start of a string is written `\%`. Graphviz takes a name
/// that starts with `%` for one of the names it makes itself for a node
/// without one, and calls the node something else (`%3`) in everything it
/// writes; the titles of its SVG then name the wrong nodes (seen with
/// Graphviz 15.1). No other form starts a name with `\%`, so the escaping
/// stays one to one. A name that
/// holds a backslash followed by any other character is no escaped string;
/// a later state of a repeated id, the anchor of a cluster, the
/// default-entry point of a compound state and the fork of a transition are
/// named so (see `Layout::name`, `Layout::write_endpoint`, `open_state` and
/// `Layout::write_fork`).
/// Returns `Cow::Borrowed` when no escaping is needed (the common case).
fn escape_dot(s: &str) -> Cow<'_, str> {
    if !s.starts_with('%') && (printable_ascii(s) || !s.contains(escaped_in_name)) {
        return Cow::Borrowed(s);
    }
    let mut out = String::with_capacity(s.len() + 8);
    for (i, ch) in s.chars().enumerate() {
        match ch {
            '%' if i == 0 => out.push_str("\\%"),
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            c if c.is_control() => {
                out.push_str("\\x");
                push_hex(&mut out, c);
            }
            c if is_noncharacter(c) => {
                out.push_str("\\u{");
                // Writing to a String never fails.
                let _ = write!(out, "{:X}", u32::from(c));
                out.push('}');
            }
            _ => out.push(ch),
        }
    }
    Cow::Owned(out)
}

/// Whether [`escape_dot`] writes a character of a name in an escaped form:
/// `"`, `\`, a control character and a noncharacter.
fn escaped_in_name(c: char) -> bool {
    note_weighed();
    matches!(c, '"' | '\\') || c.is_control() || is_noncharacter(c)
}

/// Whether `s` is printable ASCII (from a space to `~`) other than `"` and
/// `\`: a text that holds no character [`escaped_in_name`] escapes, found so
/// byte by byte, without decoding a character.
fn printable_ascii(s: &str) -> bool {
    s.bytes()
        .all(|b| matches!(b, b' '..=b'~') && b != b'"' && b != b'\\')
}

/// Escape a string for use inside a DOT quoted label, so that the code
/// points Graphviz draws for it decode to exactly this string.
///
/// Graphviz reads a label in three steps (Graphviz 15.1, checked by running
/// `dot` on hostile texts and reading the drawn text from its SVG): its lexer
/// turns `\"` into `"` and keeps every other backslash; it then decodes HTML
/// entities (`&amp;`, `&#92;`); and it then draws `\\` as one backslash, `\n`,
/// `\l` and `\r` as line breaks, `\N` and its kin as the node's name, and
/// any other backslash pair as its second character. Its SVG writer also
/// draws the second of two spaces as U+00A0. So the label is written as an
/// allow-list: an ASCII letter, digit, punctuation character other than `\`,
/// `"` and `&`, a space between two characters that are not white space, and
/// a character outside ASCII that is neither a control character, white
/// space, a character of `DEFAULT_IGNORABLE` nor a noncharacter are written
/// as they are. `"` is written `\"` and `&` as `&amp;`. The
/// rest is drawn in a visible form that starts with a backslash: a backslash
/// as `\\`, a control character (tab and line breaks included) as `\x` and
/// two hex digits, other white space, the characters of `DEFAULT_IGNORABLE`
/// and the noncharacters as `\u{...}` with their hex code, and
/// the empty text as `\(empty)`. A drawn backslash therefore always starts
/// `\\`, `\x`, `\u{` or `\(empty)`, and two different texts never draw
/// the same code points. A character outside those named here is drawn by
/// its glyph, whatever a font makes of it.
fn escape_dot_label(s: &str) -> Cow<'_, str> {
    escape_dot_label_part(s, &[])
}

/// As [`escape_dot_label`], and every character of `reserved` is drawn as
/// `\u{...}` too. A label made of several parts reserves the characters
/// that join them, so that no part draws one of them as it is.
fn escape_dot_label_part<'s>(s: &'s str, reserved: &[char]) -> Cow<'s, str> {
    if s.is_empty() {
        return Cow::Borrowed("\\\\(empty)");
    }
    let plain = |before, c, after| drawn_as_it_is(before, c, after, reserved);
    if plain_ascii(s, reserved)
        || with_neighbours(s).all(|(before, c, after)| plain(before, c, after))
    {
        return Cow::Borrowed(s);
    }
    let mut out = String::with_capacity(s.len() + 8);
    for (before, c, after) in with_neighbours(s) {
        if plain(before, c, after) {
            out.push(c);
            continue;
        }
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\\\\\"),
            '&' => out.push_str("&amp;"),
            c if c.is_control() => {
                out.push_str("\\\\x");
                push_hex(&mut out, c);
            }
            c => {
                out.push_str("\\\\u{");
                // Writing to a String never fails.
                let _ = write!(out, "{:X}", u32::from(c));
                out.push('}');
            }
        }
    }
    Cow::Owned(out)
}

/// Whether [`escape_dot_label_part`] draws `c`, between `before` and
/// `after`, as it is with `reserved`.
fn drawn_as_it_is(before: Option<char>, c: char, after: Option<char>, reserved: &[char]) -> bool {
    note_weighed();
    // U+FEFF is no white space to this rule: like every character that
    // draws nothing it is shown by its row of `DEFAULT_IGNORABLE`.
    let is_space = char::is_whitespace;
    match c {
        '"' | '\\' | '&' => false,
        c if reserved.contains(&c) || is_default_ignorable(c) || is_noncharacter(c) => false,
        ' ' => before.is_some_and(|p| !is_space(p)) && after.is_some_and(|n| !is_space(n)),
        c => !c.is_control() && !is_space(c),
    }
}

/// Whether `s` is ASCII that [`escape_dot_label_part`] draws as it is with
/// `reserved`: letters, digits and punctuation other than `"`, `\`, `&` and
/// the characters of `reserved`, with no space. Every character of such a
/// text is drawn as it is by [`drawn_as_it_is`]; it is found so byte by
/// byte, without decoding a character.
fn plain_ascii(s: &str, reserved: &[char]) -> bool {
    s.bytes().all(|b| {
        b.is_ascii_graphic()
            && !matches!(b, b'"' | b'\\' | b'&')
            && !reserved.contains(&char::from(b))
    })
}

/// Each character of `s` with the one before it and the one after it.
fn with_neighbours(s: &str) -> impl Iterator<Item = (Option<char>, char, Option<char>)> + '_ {
    let mut before = None;
    let mut rest = s.chars().peekable();
    std::iter::from_fn(move || {
        let c = rest.next()?;
        let item = (before, c, rest.peek().copied());
        before = Some(c);
        Some(item)
    })
}

/// The code points the exporters show as a code because, by their Unicode
/// properties, they draw nothing or reorder what is drawn: the union of
/// the Unicode properties Default_Ignorable_Code_Point and Bidi_Control, at
/// Unicode 18.0.0, taken from DerivedCoreProperties-18.0.0.txt and
/// PropList-18.0.0.txt with adjacent ranges merged (Bidi_Control lies inside
/// Default_Ignorable_Code_Point). Both exporters show such a character as
/// `\u{...}`. The variation selectors (U+180B to U+180D, U+180F, U+FE00 to
/// U+FE0F, U+E0100 to U+E01EF) are in the set as well: after most characters
/// they draw nothing, so a text with one would draw like the text without,
/// and the exporters keep two different texts apart even where the selector
/// changes an emoji's look.
const DEFAULT_IGNORABLE: [(char, char); 17] = [
    ('\u{AD}', '\u{AD}'),
    ('\u{34F}', '\u{34F}'),
    ('\u{61C}', '\u{61C}'),
    ('\u{115F}', '\u{1160}'),
    ('\u{17B4}', '\u{17B5}'),
    ('\u{180B}', '\u{180F}'),
    ('\u{200B}', '\u{200F}'),
    ('\u{202A}', '\u{202E}'),
    ('\u{2060}', '\u{206F}'),
    ('\u{3164}', '\u{3164}'),
    ('\u{FE00}', '\u{FE0F}'),
    ('\u{FEFF}', '\u{FEFF}'),
    ('\u{FFA0}', '\u{FFA0}'),
    ('\u{FFF0}', '\u{FFF8}'),
    ('\u{1BCA0}', '\u{1BCA3}'),
    ('\u{1D173}', '\u{1D17A}'),
    ('\u{E0000}', '\u{E0FFF}'),
];

/// Whether a character is in [`DEFAULT_IGNORABLE`].
pub(super) fn is_default_ignorable(c: char) -> bool {
    DEFAULT_IGNORABLE
        .binary_search_by(|&(lo, hi)| {
            if hi < c {
                std::cmp::Ordering::Less
            } else if lo > c {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        })
        .is_ok()
}

/// Whether a code point is a noncharacter: U+FDD0 to U+FDEF, and the last
/// two code points of each of the seventeen planes (U+FFFE and U+FFFF,
/// U+1FFFE and U+1FFFF, up to U+10FFFF), 66 in all (the Unicode Standard,
/// section 23.7, the property Noncharacter_Code_Point). None has a glyph,
/// and U+FFFE and U+FFFF are no characters of XML (XML 1.0, production 2,
/// Char): Graphviz copies a name and a label into its SVG as they are, and
/// an SVG that holds one of the two is not well-formed (checked with
/// Graphviz 15.1). Both exporters show a noncharacter as `\u{...}`, and
/// `escape_dot` writes it so in a name.
pub(super) fn is_noncharacter(c: char) -> bool {
    let code = u32::from(c);
    (0xFDD0..=0xFDEF).contains(&code) || code & 0xFFFE == 0xFFFE
}

/// The characters that join the parts of an edge's label: the brackets of
/// the guard, the mark before the delay and the mark before the quorum.
const EDGE_JOINERS: [char; 4] = ['[', ']', '\u{23F1}', '\u{26A1}'];

/// The characters that join an action's summary: the parentheses around its
/// argument and the comma between summaries.
const SUMMARY_JOINERS: [char; 3] = ['(', ')', ','];

/// Two upper-case hex digits of a control character (at most U+009F).
fn push_hex(out: &mut String, c: char) {
    let code = u32::from(c);
    for shift in [4, 0] {
        let digit = (code >> shift) & 0xF;
        out.push(char::from_digit(digit, 16).map_or('0', |d| d.to_ascii_uppercase()));
    }
}

/// The name of the start node when no name of the chart has it.
const START_NODE: &str = "__start";

/// The names of the form `__start`, `__start_`, `__start__` and so on that
/// a state id, a transition target or the chart's initial takes, for the
/// name of the start node.
///
/// Only the names of that form count, each by its number of appended
/// underscores, so that the common chart, which has none, is read without
/// a table of its names, in the walk that lays the drawing out.
#[derive(Default)]
struct StartNames {
    /// The numbers of underscores after `__start` of the names taken.
    taken: Vec<usize>,
}

impl StartNames {
    /// Note a name, when it has the form.
    fn note(&mut self, name: &str) {
        if let Some(rest) = name.strip_prefix(START_NODE)
            && rest.bytes().all(|b| b == b'_')
        {
            self.taken.push(rest.len());
        }
    }

    /// Note the id of a state and the targets of its transitions.
    fn note_state(&mut self, state: &State) {
        self.note(&state.id);
        for t in &state.transitions {
            for target in &t.targets {
                self.note(target);
            }
        }
    }

    /// Note every state below `state`, with its targets: the states below a
    /// state that is neither compound nor parallel, which the drawing leaves
    /// out and its walk passes over, on a stack of their own.
    fn note_below(&mut self, state: &State) {
        let mut below: Vec<&State> = state.children.iter().collect();
        while let Some(state) = below.pop() {
            self.note_state(state);
            below.extend(&state.children);
        }
    }

    /// The name of the start node: `__start`, with underscores appended
    /// while a state id, a transition target or the chart's initial already
    /// names a node so, since DOT does not tell a quoted name from an
    /// unquoted one. Comparing the ids as they are is exact: `escape_dot` is
    /// one to one and leaves `__start` and its longer forms as they are, so
    /// an escaped name equals one of them only when the id does.
    fn name(mut self) -> String {
        let taken = &mut self.taken;
        taken.sort_unstable();
        taken.dedup();
        // The fewest underscores no name has: the first gap in the sorted list.
        let extra = taken
            .iter()
            .enumerate()
            .find(|&(i, &n)| i != n)
            .map_or(taken.len(), |(i, _)| i);
        let mut name = String::with_capacity(START_NODE.len() + extra);
        name.push_str(START_NODE);
        name.extend(std::iter::repeat_n('_', extra));
        name
    }
}

/// A node an edge ends at: the drawn state at a pre-order position, with
/// its id, or a name that no drawn state has.
#[derive(Clone, Copy, PartialEq, Eq)]
enum End<'a> {
    State(usize, &'a str),
    Name(&'a str),
}

/// A drawn state: a node, or the cluster of a compound or parallel state.
struct Drawn<'a> {
    state: &'a State,
    /// Its pre-order position.
    at: usize,
    /// The position of the cluster that holds it, `None` at the top level.
    holder: Option<usize>,
    /// Whether it is drawn folded, as one node.
    folded: bool,
    /// The states whose transitions it draws, each with its position, in
    /// document order, as a range of `Layout::walked`: itself, and for a
    /// folded state every state inside it.
    members: Range<usize>,
    /// The transitions it draws, as a range of `Layout::edges`.
    edges: Range<usize>,
}

/// One transition as drawn: the drawn state that draws it, by its place in
/// `Layout::drawn`, the state that has it, with its position, its place
/// among the transitions of that state, and the nodes it ends at, as a range
/// of `Layout::ends`.
struct Edge<'a> {
    slot: usize,
    member: &'a State,
    member_at: usize,
    index: usize,
    t: &'a Transition,
    ends: Range<usize>,
}

/// What the layout knows of the state at one pre-order position.
#[derive(Clone, Copy, Default)]
struct Spot {
    /// Its place in `Layout::drawn`, when it is drawn.
    place: Option<usize>,
    /// The position of the state it is drawn as: itself, or the folded
    /// state that holds it. `None` for a state the drawing leaves out.
    node: Option<usize>,
    /// For a drawn compound or parallel state that is a cluster, the
    /// position of the last state inside it.
    last: Option<usize>,
    /// For a cluster, whether a transition starts or ends at it without
    /// crossing its boundary: one to or from a state inside it, or from the
    /// state to itself. Its anchor is then drawn, so that such a transition
    /// has a visible end.
    handle: bool,
    /// Whether it is the first state with its id that the walk enters,
    /// whose node the id alone names (see `Layout::name`).
    first: bool,
}

/// Where the drawn states are: every state at every depth, and the children
/// of compound and parallel states only, as `write_dot` draws them; the
/// states inside a folded state are drawn by it. Each drawn state's
/// transitions are resolved to the nodes they end at once, here, and read
/// by every pass of the drawing.
struct Layout<'a> {
    /// Every drawn state, in document order.
    drawn: Vec<Drawn<'a>>,
    /// Every state the walk enters, with its position, in document order.
    walked: Vec<(&'a State, usize)>,
    /// What is known of each state, by its position.
    spots: Vec<Spot>,
    /// The position of the first state with each id, drawn or inside a
    /// folded state: the state a name stands for.
    first: HashMap<&'a str, usize>,
    /// The transitions the drawn states draw, in the order of `drawn`.
    edges: Vec<Edge<'a>>,
    /// The nodes the transitions of `edges` end at.
    ends: Vec<End<'a>>,
    /// The names no drawn state has, in the order the initial and the
    /// transitions mention them, each as often as it is mentioned.
    names: Vec<&'a str>,
    /// The name of the start node, taken in the walk that lays the drawing
    /// out (see `StartNames`).
    start: String,
}

impl<'a> Layout<'a> {
    fn new(chart: &'a Statechart, options: &DotOptions) -> Self {
        let mut drawn: Vec<Drawn<'a>> = Vec::with_capacity(chart.states.len());
        let mut walked: Vec<(&'a State, usize)> = Vec::with_capacity(chart.states.len());
        let mut spots: Vec<Spot> = Vec::with_capacity(chart.states.len());
        let mut first: HashMap<&'a str, usize> = HashMap::with_capacity(chart.states.len());
        // Whether any drawn state is a cluster.
        let mut clustered = false;
        // The clusters the walk is inside, the innermost last.
        let mut open: Vec<usize> = Vec::new();
        // The folded state the walk is inside, by its position and its
        // place in `drawn`.
        let mut folded_at: Option<(usize, usize)> = None;
        let mut last = 0;
        // The transitions and the targets of the states walked: the most
        // edges and ends the drawing resolves.
        let (mut transitions, mut targets) = (0, 0);
        let mut start = StartNames::default();
        for id in chart_default_entry(chart) {
            start.note(id);
        }
        note_walk();
        for visit in drawn_walk(chart) {
            match visit {
                Visit::Enter { state, index, .. } => {
                    start.note_state(state);
                    if !state.is_composite() {
                        start.note_below(state);
                    }
                    note_lookup();
                    let first_at = *first.entry(state.id.as_str()).or_insert(index);
                    last = index;
                    if spots.len() <= index {
                        spots.resize(index + 1, Spot::default());
                    }
                    walked.push((state, index));
                    transitions += state.transitions.len();
                    targets += state
                        .transitions
                        .iter()
                        .map(|t| t.targets.len())
                        .sum::<usize>();
                    let Some(spot) = spots.get_mut(index) else {
                        continue;
                    };
                    spot.first = first_at == index;
                    if let Some((at, slot)) = folded_at {
                        spot.node = Some(at);
                        if let Some(holder) = drawn.get_mut(slot) {
                            holder.members.end = walked.len();
                        }
                        continue;
                    }
                    spot.node = Some(index);
                    spot.place = Some(drawn.len());
                    let folded = state.is_composite() && options.fold.contains(state.id.as_str());
                    if folded {
                        folded_at = Some((index, drawn.len()));
                    }
                    drawn.push(Drawn {
                        state,
                        at: index,
                        holder: open.last().copied(),
                        folded,
                        members: walked.len() - 1..walked.len(),
                        edges: 0..0,
                    });
                    if state.is_composite() && !folded {
                        open.push(index);
                    }
                }
                Visit::Leave { state, index, .. } => {
                    if let Some((at, _)) = folded_at {
                        if at == index {
                            folded_at = None;
                        }
                        continue;
                    }
                    if state.is_composite() {
                        open.pop();
                        if let Some(spot) = spots.get_mut(index) {
                            spot.last = Some(last);
                            clustered = true;
                        }
                    }
                }
            }
        }
        let mut layout = Self {
            drawn,
            walked,
            spots,
            first,
            edges: Vec::new(),
            ends: Vec::new(),
            names: Vec::new(),
            start: start.name(),
        };

        // Every transition resolved once, with the names no drawn state has
        // in the order they are mentioned: the initial first.
        let mut edges = Vec::with_capacity(transitions);
        let mut ends = Vec::with_capacity(targets);
        let mut names = Vec::new();
        for id in chart_default_entry(chart) {
            if let End::Name(name) = layout.resolve(id) {
                names.push(name);
            }
        }
        for (slot, drawn) in layout.drawn.iter().enumerate() {
            layout.collect_edges(slot, drawn, &mut edges, &mut ends, &mut names);
        }
        for (i, edge) in edges.iter().enumerate() {
            if let Some(drawn) = layout.drawn.get_mut(edge.slot) {
                if drawn.edges.is_empty() {
                    drawn.edges.start = i;
                }
                drawn.edges.end = i + 1;
            }
        }
        layout.edges = edges;
        layout.ends = ends;
        layout.names = names;

        // The anchors drawn: a chart without a cluster has none.
        if clustered {
            let mut handles = Vec::new();
            for drawn in &layout.drawn {
                let source = layout.own_end(drawn);
                for edge in layout.edges_of(drawn) {
                    let ends = layout.ends(edge);
                    // The edges of a transition with several targets start
                    // at its fork, which stands outside the cluster of its
                    // source.
                    let forked = ends.len() > 1;
                    for &end in ends {
                        if !forked && layout.is_cluster_at(drawn.at) && layout.inside(end, drawn.at)
                        {
                            handles.push(drawn.at);
                        }
                        if let End::State(target, _) = end
                            && layout.is_cluster_at(target)
                        {
                            let from_inside = if forked {
                                layout.holds_fork(drawn.at, target)
                            } else {
                                layout.inside(source, target)
                            };
                            if from_inside {
                                handles.push(target);
                            }
                        }
                    }
                }
            }
            for at in handles {
                if let Some(spot) = layout.spots.get_mut(at) {
                    spot.handle = true;
                }
            }
        }
        layout
    }

    /// Resolve the transitions the drawn state at `slot` draws, each with
    /// the nodes it ends at, onto `edges` and `ends`, and the names among
    /// those nodes that no drawn state has onto `names`. Those of a folded
    /// state are its own and those of every state inside it: an end inside
    /// the folded state is the folded state, a transition both of whose ends
    /// lie in it is left out but for the folded state's own transition to
    /// itself, and an end it reaches twice is drawn once. A transition
    /// without a target draws no edge.
    fn collect_edges(
        &self,
        slot: usize,
        drawn: &Drawn<'a>,
        edges: &mut Vec<Edge<'a>>,
        ends: &mut Vec<End<'a>>,
        names: &mut Vec<&'a str>,
    ) {
        let own = self.own_end(drawn);
        let members = self.walked.get(drawn.members.clone()).unwrap_or(&[]);
        for &(member, member_at) in members {
            for (index, t) in member.transitions.iter().enumerate() {
                let start = ends.len();
                for target in &t.targets {
                    let end = self.resolve(target.as_str());
                    if drawn.folded && end == own {
                        note_lookup();
                        let to_itself = member_at == drawn.at
                            && self.first.get(target.as_str()) == Some(&drawn.at);
                        if !to_itself {
                            continue;
                        }
                    }
                    if (drawn.folded || self.is_folded(end))
                        && ends.get(start..).is_some_and(|e| e.contains(&end))
                    {
                        continue;
                    }
                    ends.push(end);
                    if let End::Name(name) = end {
                        names.push(name);
                    }
                }
                if ends.len() > start {
                    edges.push(Edge {
                        slot,
                        member,
                        member_at,
                        index,
                        t,
                        ends: start..ends.len(),
                    });
                }
            }
        }
    }

    /// The transitions a drawn state draws.
    fn edges_of(&self, drawn: &Drawn<'a>) -> &[Edge<'a>] {
        self.edges.get(drawn.edges.clone()).unwrap_or(&[])
    }

    /// The nodes a transition ends at.
    fn ends(&self, edge: &Edge<'a>) -> &[End<'a>] {
        self.ends.get(edge.ends.clone()).unwrap_or(&[])
    }

    /// The drawn state at a position, unless the position is inside a
    /// folded state or no drawn state has it.
    fn drawn_at(&self, at: usize) -> Option<&Drawn<'a>> {
        self.spots
            .get(at)
            .and_then(|s| s.place)
            .and_then(|p| self.drawn.get(p))
    }

    /// The node a drawn state is.
    fn own_end(&self, drawn: &Drawn<'a>) -> End<'a> {
        End::State(drawn.at, drawn.state.id.as_str())
    }

    /// The node a name stands for: the node of the first state with it, or
    /// the name itself when no drawn state has it.
    fn resolve(&self, name: &'a str) -> End<'a> {
        note_lookup();
        self.first
            .get(name)
            .and_then(|&at| self.spots.get(at))
            .and_then(|s| s.node)
            .and_then(|at| self.drawn_at(at))
            .map_or(End::Name(name), |drawn| self.own_end(drawn))
    }

    /// Whether a node is a folded state.
    fn is_folded(&self, end: End<'_>) -> bool {
        matches!(end, End::State(at, _) if self.drawn_at(at).is_some_and(|d| d.folded))
    }

    /// Whether the state at a position is drawn as a cluster.
    fn is_cluster_at(&self, at: usize) -> bool {
        self.spots.get(at).is_some_and(|s| s.last.is_some())
    }

    /// Whether a node is drawn as a cluster.
    fn is_cluster(&self, end: End<'_>) -> bool {
        matches!(end, End::State(at, _) if self.is_cluster_at(at))
    }

    /// Whether the anchor of the cluster at a position is drawn.
    fn has_handle(&self, at: usize) -> bool {
        self.spots.get(at).is_some_and(|s| s.handle)
    }

    /// Whether a node is inside the cluster at position `cluster`: the
    /// cluster's own anchor, or a drawn state below it. It is answered from
    /// the pre-order positions of the drawn states, in constant steps, never
    /// by walking up.
    fn inside(&self, end: End<'_>, cluster: usize) -> bool {
        note_inside(1);
        match (end, self.spots.get(cluster).and_then(|s| s.last)) {
            (End::State(at, _), Some(last)) => cluster <= at && at <= last,
            _ => false,
        }
    }

    /// Whether the fork of a transition drawn by the state at `source` is
    /// inside the cluster at `cluster`. A fork stands beside its source, in
    /// the cluster that holds the source: inside every cluster the source is
    /// inside, and outside the cluster of the source itself.
    fn holds_fork(&self, source: usize, cluster: usize) -> bool {
        source != cluster
            && self
                .drawn_at(source)
                .is_some_and(|d| self.inside(self.own_end(d), cluster))
    }

    /// Whether an edge to `end` can be written in `cluster` (the top level
    /// when `None`) without putting its end in it.
    fn written_in(&self, cluster: Option<usize>, end: End<'_>) -> bool {
        cluster.is_none_or(|c| self.inside(end, c))
    }

    /// The name of the node of the state with `id` at `at`, escaped (see
    /// [`escape_dot`]): the id for the first state with it, and for each
    /// later one the id followed by `\@` and its pre-order position. A
    /// backslash followed by `@` is in no escaped name, so the name of a
    /// later state is no other state's, and the first `\@` of a name ends
    /// the id. The layout records at each position whether the state is the
    /// first with its id, so naming a state looks no name up.
    fn name(&self, id: &'a str, at: usize) -> Cow<'a, str> {
        if self.spots.get(at).is_some_and(|s| s.first) {
            escape_dot(id)
        } else {
            Cow::Owned(format!("{}\\@{at}", escape_dot(id)))
        }
    }

    /// The name of a node, escaped: a drawn state's (see `name`), or the
    /// escaped name itself.
    fn end_name(&self, end: End<'a>) -> Cow<'a, str> {
        match end {
            End::State(at, id) => self.name(id, at),
            End::Name(name) => escape_dot(name),
        }
    }

    /// Write, quoted, the node an edge ends at: the anchor of the cluster of
    /// a compound or parallel state drawn as one, the name of the node of
    /// any other state, or the escaped name. The anchor is the name followed
    /// by `\@`, which no other node's name ends with: a later state of a
    /// repeated id has digits after its `\@`.
    fn write_endpoint<W: fmt::Write + ?Sized>(&self, out: &mut W, end: End<'a>) -> fmt::Result {
        out.write_char('"')?;
        out.write_str(&self.end_name(end))?;
        if self.is_cluster(end) {
            out.write_str("\\@")?;
        }
        out.write_char('"')
    }

    /// Write, quoted, the name of the fork of a transition with several
    /// targets: the name of the state that has the transition (see `name`),
    /// `\f` and the place of the transition among its transitions. Like the
    /// anchor's `\@` and the default-entry point's `\i`, `\f` is in no
    /// escaped name; read from the left, the first `\f` that is no part of
    /// an escape ends the name, so the forks of different transitions
    /// differ, and a fork is no state's node.
    fn write_fork<W: fmt::Write + ?Sized>(&self, out: &mut W, edge: &Edge<'a>) -> fmt::Result {
        out.write_char('"')?;
        out.write_str(&self.name(edge.member.id.as_str(), edge.member_at))?;
        out.write_str("\\f")?;
        write!(out, "{}", edge.index)?;
        out.write_char('"')
    }
}

/// The lines of a drawn state written as the walk enters it: the opening of
/// the cluster of a compound or parallel state, with its label, style,
/// anchor and default-entry point, or the node of any other state and of a
/// folded state.
fn open_state<'a>(
    out: &mut impl fmt::Write,
    drawn: &Drawn<'a>,
    depth: usize,
    cache: &IndentCache,
    layout: &Layout<'a>,
    once: &mut Written,
) -> fmt::Result {
    let indent = cache.get(depth + 1);
    let state = drawn.state;
    let name = layout.name(state.id.as_str(), drawn.at);
    let label = escape_dot_label(&state.id);

    if state.is_composite() && !drawn.folded {
        // Subgraph for compound/parallel states.
        out.write_str(indent)?;
        out.write_str("subgraph \"cluster_")?;
        out.write_str(&name)?;
        out.write_str("\" {\n")?;
        out.write_str(indent)?;
        out.write_str("  label=\"")?;
        out.write_str(&label)?;
        write_targetless_lines(out, state)?;
        out.write_str("\";\n")?;

        let (style, color) = match state.kind {
            StateKind::Parallel => ("dashed", "#FF8C00"),
            _ => ("solid", "#7B68EE"),
        };
        out.write_str(indent)?;
        out.write_str("  style=")?;
        out.write_str(style)?;
        out.write_str("; color=\"")?;
        out.write_str(color)?;
        out.write_str("\";\n")?;

        // The anchor that transitions from and to this state end at. It is
        // drawn, as a small ring in the colour of the cluster, when a
        // transition ends at it without crossing the cluster's boundary.
        out.write_str(indent)?;
        out.write_str("  \"")?;
        out.write_str(&name)?;
        out.write_str("\\@\"")?;
        if layout.has_handle(drawn.at) {
            out.write_str(
                " [shape=circle, label=\"\", width=0.15, height=0.15, fixedsize=true, color=\"",
            )?;
            out.write_str(color)?;
            out.write_str("\"];\n")?;
        } else {
            out.write_str(" [shape=point, style=invis, width=0, height=0];\n")?;
        }

        // The default entry of a compound state: a point inside its cluster,
        // named by the state's name followed by `\i` (which, like the
        // anchor's `\@`, no escaped name holds), with an edge to each state
        // entered by default that is drawn inside the cluster. A folded state
        // entered twice has one edge: its second line is the first's, which
        // `write_line` writes once.
        let own = layout.own_end(drawn);
        let entries = default_entry(state)
            .iter()
            .map(|id| layout.resolve(id.as_str()))
            .filter(|&end| end != own && layout.inside(end, drawn.at));
        if entries.clone().next().is_some() {
            out.write_str(indent)?;
            out.write_str("  \"")?;
            out.write_str(&name)?;
            out.write_str("\\i\" [shape=point, width=0.12, height=0.12];\n")?;
        }
        for entry in entries {
            write_line(out, once, layout.is_folded(entry), |line| {
                line.write_str(indent)?;
                line.write_str("  \"")?;
                line.write_str(&name)?;
                line.write_str("\\i\" -> ")?;
                layout.write_endpoint(line, entry)?;
                if layout.is_cluster(entry) {
                    line.write_str(" [lhead=\"cluster_")?;
                    line.write_str(&layout.end_name(entry))?;
                    line.write_str("\"]")?;
                }
                line.write_str(";\n")
            })?;
        }
    } else {
        // Leaf node, or a folded state drawn as one in the colour of its
        // kind.
        let (shape, color) = match state.kind {
            StateKind::Final => ("doublecircle", "#2ECC71"),
            StateKind::History(_) => ("diamond", "#95A5A6"),
            StateKind::Compound if drawn.folded => ("box", "#7B68EE"),
            StateKind::Parallel if drawn.folded => ("box", "#FF8C00"),
            _ => ("box", "#4A90D9"),
        };

        out.write_str(indent)?;
        out.write_char('"')?;
        out.write_str(&name)?;
        out.write_str("\" [shape=")?;
        out.write_str(shape)?;
        out.write_str(", style=filled, fillcolor=\"")?;
        out.write_str(color)?;
        out.write_str("\", fontcolor=white, label=\"")?;
        write_state_label(out, state, &label)?;
        // A history state shows its kind on a second line: H for shallow, H*
        // for deep, as in UML.
        if let StateKind::History(kind) = state.kind {
            out.write_str(match kind {
                crate::model::HistoryKind::Shallow => "\\nH",
                crate::model::HistoryKind::Deep => "\\nH*",
            })?;
        }
        out.write_str("\"];\n")?;
    }
    Ok(())
}

/// The lines of a drawn state written as the walk leaves it, when every
/// state inside it is written: the end of the cluster of a compound or
/// parallel state, then the edges of the transitions it draws whose end is
/// in the cluster that holds the state (the top level when it has none);
/// the others are written at the top level by `write_dot_with`. A
/// transition with several targets has its fork here, beside its source.
fn close_state<'a>(
    out: &mut impl fmt::Write,
    drawn: &Drawn<'a>,
    depth: usize,
    cache: &IndentCache,
    layout: &Layout<'a>,
    once: &mut Written,
) -> fmt::Result {
    let indent = cache.get(depth + 1);
    if drawn.state.is_composite() && !drawn.folded {
        out.write_str(indent)?;
        out.write_str("}\n")?;
    }
    for edge in layout.edges_of(drawn) {
        let ends = layout.ends(edge);
        if ends.len() > 1 {
            emit_fork(out, indent, drawn, edge, layout)?;
        }
        for &end in ends {
            if layout.written_in(drawn.holder, end) {
                emit_edge_to(out, indent, drawn, edge, end, layout, once)?;
            }
        }
    }
    Ok(())
}

/// The label of a leaf state: its id, then a line `entry/ ...` and a line
/// `exit/ ...` with the summaries of its entry and exit actions, and a line
/// `invoke/ ...` with one `invoke(src)` per invocation.
fn write_state_label<W: fmt::Write + ?Sized>(
    out: &mut W,
    state: &State,
    id_label: &str,
) -> fmt::Result {
    out.write_str(id_label)?;
    for (prefix, actions) in [
        ("\\nentry/ ", &state.on_entry),
        ("\\nexit/ ", &state.on_exit),
    ] {
        if !actions.is_empty() {
            out.write_str(prefix)?;
            write_actions(out, actions)?;
        }
    }
    if !state.invokes.is_empty() {
        out.write_str("\\ninvoke/ ")?;
        for (i, invoke) in state.invokes.iter().enumerate() {
            if i > 0 {
                out.write_str(", ")?;
            }
            out.write_str("invoke(")?;
            if let Some(InvokeSource::Src(ValueOrExpr::Value(src))) = &invoke.source {
                out.write_str(&escape_dot_label_part(src, &SUMMARY_JOINERS))?;
            }
            out.write_char(')')?;
        }
    }
    write_targetless_lines(out, state)
}

/// The characters that join the parts of the line of a transition without
/// a target: those of an edge's label, and the `/` before its actions.
const LINE_JOINERS: [char; 5] = ['[', ']', '\u{23F1}', '\u{26A1}', '/'];

/// One line for each transition of `state` without a target, each after a
/// line break, in UML's notation of an internal transition: the text an
/// edge of the transition would carry (with `/` drawn as `\u{2F}` inside
/// it), then `/ ` and the summaries of its actions when it has any, after a
/// space when the text is not empty. A transition with neither text nor
/// actions is the line `/`. The first raw `/` of a line therefore ends its
/// text, so the line decodes to exactly one transition.
fn write_targetless_lines<W: fmt::Write + ?Sized>(out: &mut W, state: &State) -> fmt::Result {
    for t in state.transitions.iter().filter(|t| t.targets.is_empty()) {
        out.write_str("\\n")?;
        let text = write_edge_text(out, t, &LINE_JOINERS)?;
        if !t.actions.is_empty() {
            if text {
                out.write_char(' ')?;
            }
            out.write_str("/ ")?;
            write_actions(out, &t.actions)?;
        } else if !text {
            out.write_char('/')?;
        }
    }
    Ok(())
}

/// A sink that passes every write on to `inner` and notes whether any of
/// them was not empty.
struct Noting<'w, W: fmt::Write + ?Sized> {
    inner: &'w mut W,
    any: bool,
}

impl<W: fmt::Write + ?Sized> fmt::Write for Noting<'_, W> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.any |= !s.is_empty();
        self.inner.write_str(s)
    }
}

/// The text of a transition as the label of its edge shows it: the event,
/// the guard in brackets, the delay after `⏱` and the quorum after `⚡`,
/// each part with the characters of `reserved` drawn as `\u{...}`; empty
/// when it has none of them. Written to `out`; the answer is whether the
/// text is not empty.
fn write_edge_text<W: fmt::Write + ?Sized>(
    out: &mut W,
    t: &Transition,
    reserved: &[char],
) -> Result<bool, fmt::Error> {
    let mut text = Noting {
        inner: out,
        any: false,
    };
    if let Some(ref event) = t.event {
        text.write_str(&escape_dot_label_part(event, reserved))?;
    }
    if let Some(ref guard) = t.guard {
        if text.any {
            text.write_char(' ')?;
        }
        text.write_char('[')?;
        text.write_str(&escape_dot_label_part(guard, reserved))?;
        text.write_char(']')?;
    }
    if let Some(ref delay) = t.delay {
        if text.any {
            text.write_char(' ')?;
        }
        text.write_char('\u{23F1}')?;
        text.write_str(&escape_dot_label_part(delay, reserved))?;
    }
    if let Some(quorum) = t.quorum {
        if text.any {
            text.write_char(' ')?;
        }
        text.write_char('\u{26A1}')?;
        write!(text, "{quorum}")?;
    }
    Ok(text.any)
}

/// The summaries of actions, joined by `, `. A summary is a keyword and its
/// argument in parentheses (`raise(e)`, `log()`, `if(...)`, `script()`),
/// and a custom action is its name; in an argument and in a custom action's
/// name, `(`, `)` and `,` are drawn as `\u{...}`. So a raw `,` only ever
/// joins two summaries, every built-in summary holds a raw `(` and no custom
/// name does: a custom action never draws the text of a built-in one, and
/// two different lists of actions never draw the same text.
fn write_actions<W: fmt::Write + ?Sized>(
    label: &mut W,
    actions: &[crate::model::Action],
) -> fmt::Result {
    use crate::model::{ActionKind, SendMessage};
    for (i, action) in actions.iter().enumerate() {
        if i > 0 {
            label.write_str(", ")?;
        }
        let (keyword, argument): (&str, Option<&str>) = match &action.kind {
            ActionKind::Raise { event } => ("raise", Some(event.as_str())),
            ActionKind::Send { message, .. } => match message {
                SendMessage::Event {
                    event: ValueOrExpr::Value(event),
                    ..
                } => ("send", Some(event.as_str())),
                _ => ("send", None),
            },
            ActionKind::Assign { location, .. } => ("assign", Some(location.as_str())),
            ActionKind::Log { label: text, .. } => ("log", text.as_deref()),
            ActionKind::Cancel { sendid } => match sendid {
                ValueOrExpr::Value(sendid) => ("cancel", Some(sendid.as_str())),
                ValueOrExpr::Expr(_) => ("cancel", None),
            },
            ActionKind::If { .. } => ("if", None),
            ActionKind::Foreach { array, .. } => ("foreach", Some(array.as_str())),
            ActionKind::Script { .. } => ("script", None),
            ActionKind::Custom { name, .. } => {
                label.write_str(&escape_dot_label_part(name, &SUMMARY_JOINERS))?;
                continue;
            }
        };
        label.write_str(keyword)?;
        label.write_char('(')?;
        match (&action.kind, argument) {
            (ActionKind::If { .. }, _) => label.write_str("...")?,
            (_, Some(argument)) => {
                label.write_str(&escape_dot_label_part(argument, &SUMMARY_JOINERS))?
            }
            (_, None) => {}
        }
        label.write_char(')')?;
    }
    Ok(())
}

/// The attributes of an edge, written as ` [first, second]`, or as nothing
/// when there is none.
struct EdgeAttributes {
    any: bool,
}

impl EdgeAttributes {
    /// Start the next attribute.
    fn next<W: fmt::Write + ?Sized>(&mut self, out: &mut W) -> fmt::Result {
        out.write_str(if self.any { ", " } else { " [" })?;
        self.any = true;
        Ok(())
    }

    /// The label of a transition, when it has one: the event, the guard in
    /// brackets, the delay after `⏱` and the quorum after `⚡`.
    fn label<W: fmt::Write + ?Sized>(&mut self, out: &mut W, t: &Transition) -> fmt::Result {
        if t.event.is_none() && t.guard.is_none() && t.delay.is_none() && t.quorum.is_none() {
            return Ok(());
        }
        self.next(out)?;
        out.write_str("label=\"")?;
        write_edge_text(out, t, &EDGE_JOINERS)?;
        out.write_char('"')
    }

    /// How a transition is drawn: dashed for a delay, and with a hollow
    /// arrowhead when it is internal. Every edge of a transition with
    /// several targets is drawn so.
    fn style<W: fmt::Write + ?Sized>(&mut self, out: &mut W, t: &Transition) -> fmt::Result {
        if t.delay.is_some() {
            self.next(out)?;
            out.write_str("style=dashed, color=\"#E74C3C\"")?;
        }
        if t.transition_type == crate::model::TransitionType::Internal {
            self.next(out)?;
            out.write_str("arrowhead=onormal")?;
        }
        Ok(())
    }

    /// `ltail` or `lhead`: the edge ends at the boundary of the cluster of
    /// the node with this name, escaped.
    fn clip<W: fmt::Write + ?Sized>(&mut self, out: &mut W, end: &str, name: &str) -> fmt::Result {
        self.next(out)?;
        out.write_str(end)?;
        out.write_str("=\"cluster_")?;
        out.write_str(name)?;
        out.write_char('"')
    }

    /// Close the attributes and the statement.
    fn end<W: fmt::Write + ?Sized>(self, out: &mut W) -> fmt::Result {
        if self.any {
            out.write_char(']')?;
        }
        out.write_str(";\n")
    }
}

/// The edge of a transition to one of the nodes it ends at: from the node
/// of its source when it ends at one node, from its fork when it ends at
/// several (see `emit_fork`).
fn emit_edge_to<'a>(
    out: &mut impl fmt::Write,
    indent: &str,
    drawn: &Drawn<'a>,
    edge: &Edge<'a>,
    end: End<'a>,
    layout: &Layout<'a>,
    once: &mut Written,
) -> fmt::Result {
    let forked = layout.ends(edge).len() > 1;
    let source = layout.own_end(drawn);
    // An edge from or to a cluster ends at its boundary, unless the other end
    // is inside that cluster. A fork is outside the cluster of its source.
    let tail = !forked && layout.is_cluster(source) && !layout.inside(end, drawn.at);
    let from_inside = match end {
        End::State(target, _) if layout.is_cluster(end) => {
            if forked {
                layout.holds_fork(drawn.at, target)
            } else {
                layout.inside(source, target)
            }
        }
        _ => false,
    };
    let head = layout.is_cluster(end) && !from_inside;

    write_line(out, once, drawn.folded || layout.is_folded(end), |line| {
        line.write_str(indent)?;
        if forked {
            layout.write_fork(line, edge)?;
        } else {
            layout.write_endpoint(line, source)?;
        }
        line.write_str(" -> ")?;
        layout.write_endpoint(line, end)?;

        let mut attributes = EdgeAttributes { any: false };
        if !forked {
            attributes.label(line, edge.t)?;
        }
        attributes.style(line, edge.t)?;
        if tail {
            attributes.clip(line, "ltail", &layout.end_name(source))?;
        }
        if head {
            attributes.clip(line, "lhead", &layout.end_name(end))?;
        }
        attributes.end(line)
    })
}

/// The fork of a transition that ends at several nodes, and the edge from
/// the source to it, which carries the label of the transition. The fork is
/// a small point beside its source; `emit_edge_to` writes one edge without a
/// label from it to each node. One transition to two targets is so drawn
/// as one labelled edge that splits, and two transitions as two labelled
/// edges.
fn emit_fork<'a>(
    out: &mut impl fmt::Write,
    indent: &str,
    drawn: &Drawn<'a>,
    edge: &Edge<'a>,
    layout: &Layout<'a>,
) -> fmt::Result {
    let source = layout.own_end(drawn);
    out.write_str(indent)?;
    layout.write_fork(out, edge)?;
    out.write_str(" [shape=point, width=0.1, height=0.1];\n")?;

    out.write_str(indent)?;
    layout.write_endpoint(out, source)?;
    out.write_str(" -> ")?;
    layout.write_fork(out, edge)?;
    let mut attributes = EdgeAttributes { any: false };
    attributes.label(out, edge.t)?;
    attributes.style(out, edge.t)?;
    // The fork is outside the cluster of its source.
    if layout.is_cluster(source) {
        attributes.clip(out, "ltail", &layout.end_name(source))?;
    }
    attributes.end(out)
}

#[cfg(test)]
thread_local! {
    /// The lookups of a name in the table of first positions on this
    /// thread.
    static LOOKUPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The characters an escape weighed by its general rule on this thread.
    static WEIGHED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// The walks of a chart on this thread.
    static WALKS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Add one to a counter of this thread.
#[cfg(test)]
fn count(counter: &'static std::thread::LocalKey<std::cell::Cell<u64>>) {
    counter.with(|c| c.set(c.get() + 1));
}

/// What a counter of this thread counted since the last call.
#[cfg(test)]
fn taken(counter: &'static std::thread::LocalKey<std::cell::Cell<u64>>) -> u64 {
    counter.with(|c| c.replace(0))
}

/// Count a lookup of a name in the table of first positions, in unit
/// tests; nothing outside them.
#[cfg(test)]
fn note_lookup() {
    count(&LOOKUPS);
}

#[cfg(not(test))]
#[inline(always)]
fn note_lookup() {}

/// Count a character an escape weighs by its general rule, in unit tests;
/// nothing outside them.
#[cfg(test)]
fn note_weighed() {
    count(&WEIGHED);
}

#[cfg(not(test))]
#[inline(always)]
fn note_weighed() {}

/// Count a walk of the chart, in unit tests; nothing outside them.
#[cfg(test)]
fn note_walk() {
    count(&WALKS);
}

#[cfg(not(test))]
#[inline(always)]
fn note_walk() {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{Action, Invoke, State, Transition};

    /// A chain of 2,000 states, `s0` to `s1999`, whose deepest state has a
    /// transition to `s0`.
    fn deep_chain() -> Statechart {
        let mut state = State::atomic("s1999");
        state.transitions.push(Transition::new("up", "s0"));
        for i in (0..1999).rev() {
            let child = state.id.clone();
            state = State::compound(format!("s{i}"), child, vec![state]);
        }
        Statechart::new("s0", vec![state])
    }

    /// `n` states in a row, `s0` to `s{n-1}`, each with a transition to
    /// the next and the last one final: the chain of the benchmarks.
    fn chain(n: usize) -> Statechart {
        let mut states: Vec<State> = (0..n - 1)
            .map(|i| {
                let mut s = State::atomic(format!("s{i}"));
                s.transitions
                    .push(Transition::new("next", format!("s{}", i + 1)));
                s
            })
            .collect();
        states.push(State::final_state(format!("s{}", n - 1)));
        Statechart::new("s0", states)
    }

    #[test]
    fn a_drawn_state_is_named_from_its_position_without_a_lookup() {
        // The table of first positions is asked once for each state the
        // walk enters and once for each name resolved: the chart's initial,
        // in the layout and in the drawing, and each target. Naming a drawn
        // state, as a node or as an end of an edge, asks it nothing.
        let chart = chain(500);
        let _ = taken(&LOOKUPS);
        let drawn = to_dot(&chart);
        let lookups = taken(&LOOKUPS);
        assert!(drawn.contains("\"s499\""), "the last state is drawn");
        assert!(
            lookups <= 500 + 499 + 2,
            "{lookups} lookups for 500 states and 499 targets"
        );
    }

    #[test]
    fn plain_ascii_text_is_escaped_without_weighing_a_character() {
        // Every id and event of the chain is ASCII that no rule escapes:
        // each is written as it is, with no character weighed by the
        // general rule.
        let chart = chain(500);
        let _ = taken(&WEIGHED);
        let drawn = to_dot(&chart);
        assert!(drawn.contains("label=\"next\""), "the events are drawn");
        assert_eq!(taken(&WEIGHED), 0, "characters weighed");
    }

    #[test]
    fn the_ascii_shortcuts_agree_with_the_general_rules() {
        // Every text of one and two ASCII characters, and every text of
        // three over the characters the rules treat apart: a text the
        // shortcut passes is one the general rule writes as it is.
        let apart = [
            ' ', '!', '"', '%', '&', '(', ')', ',', '/', '[', '\\', ']', 'a', '~', '\t', '\x7f',
        ];
        let mut texts: Vec<String> = (0..=0x7f_u8).map(|b| char::from(b).to_string()).collect();
        for a in 0..=0x7f_u8 {
            for b in 0..=0x7f_u8 {
                texts.push([char::from(a), char::from(b)].iter().collect());
            }
        }
        for a in apart {
            for b in apart {
                for c in apart {
                    texts.push([a, b, c].iter().collect());
                }
            }
        }
        let reserved: [&[char]; 4] = [&[], &EDGE_JOINERS, &SUMMARY_JOINERS, &LINE_JOINERS];
        for text in &texts {
            if printable_ascii(text) {
                assert!(!text.contains(escaped_in_name), "{text:?} in a name");
            }
            for reserved in reserved {
                if plain_ascii(text, reserved) {
                    assert!(
                        with_neighbours(text).all(|(b, c, a)| drawn_as_it_is(b, c, a, reserved)),
                        "{text:?} in a label reserving {reserved:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_dot_export_walks_the_chart_twice() {
        // Once to lay the drawing out, the start node's name taken in the
        // same walk, and once to write it.
        let chart = chain(50);
        let _ = taken(&WALKS);
        let _ = to_dot(&chart);
        assert_eq!(taken(&WALKS), 2, "walks of the chart");
    }

    #[test]
    fn the_start_node_steps_past_the_ids_of_states_the_drawing_leaves_out() {
        // `__start` is the id of a state below a final state, which is not
        // drawn: the start node is still named past it, as before.
        let mut done = State::final_state("done");
        done.children.push(State::atomic("__start"));
        let mut a = State::atomic("a");
        a.transitions.push(Transition::new("go", "__start_"));
        let dot = to_dot(&Statechart::new("a", vec![a, done]));
        assert!(dot.contains("  __start__ [shape=point"), "{dot}");
    }

    #[test]
    fn ancestry_is_answered_in_constant_steps() {
        // A counter of the questions whether a name lies inside a state,
        // and of the steps taken to answer them: each takes the same few
        // steps however deep the chart, where a walk up the parents takes
        // one step per level.
        let chart = deep_chain();
        let _ = crate::export::take_inside_counts();
        let drawn = to_dot(&chart);
        let (questions, steps) = crate::export::take_inside_counts();
        assert!(drawn.contains("s1999"), "the deepest state is drawn");
        assert!(
            questions > 0,
            "the drawing asks whether a state holds another"
        );
        assert!(
            steps <= 2 * questions,
            "{steps} steps for {questions} questions"
        );
    }

    #[test]
    fn a_leaf_draws_its_invokes_on_their_own_line() {
        let mut a = State::atomic("a");
        a.on_entry.push(Action::raise("e"));
        a.invokes.push(Invoke {
            source: Some(InvokeSource::Src(ValueOrExpr::Value("a".into()))),
            ..Invoke::default()
        });
        a.invokes.push(Invoke::new());
        let dot = to_dot(&Statechart::new("a", vec![a]));
        assert!(
            dot.contains("\\nentry/ raise(e)\\ninvoke/ invoke(a), invoke()\""),
            "{dot}"
        );
    }

    #[test]
    fn dot_output_has_structure() {
        let chart = Statechart::new(
            "draft",
            vec![
                {
                    let mut s = State::atomic("draft");
                    s.transitions.push(Transition::new("submit", "review"));
                    s
                },
                {
                    let mut s = State::atomic("review");
                    s.transitions
                        .push(Transition::new("approve", "done").with_guard("manager_ok"));
                    s
                },
                State::final_state("done"),
            ],
        );

        let dot = to_dot(&chart);
        assert!(dot.contains("digraph statechart"));
        assert!(dot.contains("__start"));
        assert!(dot.contains("\"draft\""));
        assert!(dot.contains("\"review\""));
        assert!(dot.contains("\"done\""));
        assert!(dot.contains("[manager_ok]"));
        assert!(dot.contains("doublecircle"));
    }

    #[test]
    fn write_dot_matches_to_dot() {
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions.push(Transition::new("go", "b"));
                    s
                },
                State::final_state("b"),
            ],
        );

        let from_to = to_dot(&chart);
        let mut from_write = String::new();
        write_dot(&chart, &mut from_write).unwrap();
        assert_eq!(from_to, from_write);
    }
}
