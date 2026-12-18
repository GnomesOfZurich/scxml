//! Export a statechart as a Mermaid stateDiagram-v2.
//!
//! Mermaid renders natively on GitHub, GitLab, Notion, and many other platforms.
//!
//! Every state is declared in the block it belongs to: the top level, the
//! block of its compound parent, or the region of its parallel parent.
//! Mermaid puts a state in the block of the statements that name it, so a
//! transition is written in the block of its source when its target is
//! declared in that block too, and at the top level otherwise, where naming
//! a state does not move it.
//!
//! A transition with several targets is drawn as one edge from its source,
//! with the edge text, to a fork (`state s3 [[fork]]`, Mermaid's fork bar,
//! under an identifier that is no name of the diagram), and one edge without
//! a text from the fork to each target, so one transition to two targets
//! never draws like two transitions. The fork is declared in the block of
//! the source.
//!
//! A transition between a state drawn with a block and a state inside that
//! block, in either direction, is drawn through a fork as well: the fork
//! stands outside the block, beside the state that has it, so the
//! transition is drawn as leaving the block and entering it again. Mermaid
//! draws no line for an edge that joins a block with a state inside it. A
//! transition from a state with a block to itself is written as it is:
//! Mermaid draws that one as a loop outside the block.
//!
//! Every state is declared before any line that only mentions it, because
//! Mermaid gives a state its shape at the first statement that names it. A
//! block therefore holds the declarations of its states first (each
//! compound or parallel state with its own block, each history state with
//! its note), then its default marker `[*] --> <child>`, then its
//! transitions; the top level ends with one entry `[*] --> <initial>` for
//! each state the chart enters first and the transitions written there.
//!
//! A state whose id is a plain token (`[A-Za-z][A-Za-z0-9]*`, with single
//! `_` between letters and digits) is written under its id, unless Mermaid
//! would read that token as something else: a keyword of its state diagram
//! in any letter case (`note`, `state`, `class`, `default`, ...), a token
//! that holds `direction` in any letter case, one of the identifiers
//! Mermaid makes itself (`root`, and tokens ending in `_start` or `_end`),
//! or the name of a property every JavaScript object has (`constructor`,
//! `toString`, ...), since Mermaid is a JavaScript program that keeps what
//! it draws by identifier.
//! Every other state is declared under an alias, `state "<id>" as s0`, and
//! only the alias is used in transitions, blocks and notes; two ids never
//! share an identifier.
//!
//! Mermaid shows a label, and an edge text, as Markdown and HTML. The forms
//! below follow a reading of the source of Mermaid 11.9.0 (its state diagram
//! lexer, its entity passes, its sanitiser and its Markdown step) and of
//! marked 16.0.0; they are not checked against a Mermaid renderer. By that
//! reading, Mermaid shows every text the export writes as it is, with these
//! forms, which start with a backslash, so that the characters shown decode
//! to exactly one text: a backslash is shown as `\\`; a control character,
//! tab and line breaks included, as `\x` and two hex digits (`\x0A` for a
//! line feed); white space at either end of a text, in a run, or other than a
//! space, as `\u{...}` with its code (`\u{20}`); `¶` before `ß` and `ﬂ`
//! before `°` (which Mermaid would draw as `;` and `&`), a `$` after a `$`
//! (which would start KaTeX), a `:` before `fa-` (which would start an icon)
//! and a `"` after `marker-end=` (which Mermaid's last pass over the picture
//! would take for an arrow's attribute and rewrite) as `\u{...}` too; a
//! character that draws nothing or reorders what is drawn (the Unicode
//! properties Default_Ignorable_Code_Point and Bidi_Control, Unicode 18.0.0)
//! and a noncharacter (U+FFFE, U+FFFF and the 64 other code points Unicode
//! sets aside) as `\u{...}`; and the empty text as `\(empty)`. An edge text
//! is the event, the guard in brackets and the delay after `⏱`, and inside
//! each part `[`, `]` and `⏱` are shown as `\u{...}`, so an edge text decodes
//! to exactly one event, guard and delay. What a font makes of the characters
//! shown is outside this: a glyph without ink that neither property names,
//! two sequences that Unicode holds equivalent, and letters of different
//! scripts that look alike may still show alike. In the written text,
//! letters, digits, single inner spaces, `_` between letters or digits and
//! characters outside ASCII stand as they are, and every other character is
//! written as an entity code (`#35;`) or a Markdown escape (`\*`), which
//! Mermaid, by that reading, shows as the character.
//!
//! Every state is drawn at every depth. The states are taken from one walk
//! of the chart that keeps its own stack: a block opens when the walk enters
//! its state and closes when it leaves it, and whether a state holds
//! another is answered from the pre-order positions of the states in
//! constant steps, so a chart of any depth is drawn in time linear in its
//! states and targets. A line deeper than
//! [`Depth::CEILING`](crate::Depth::CEILING) +
//! [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH) + 5 levels is indented as
//! one that deep, so the text grows linearly with the depth.
//!
//! A transition without a target, which changes no state, is no edge: it
//! is a line of its state, in UML's notation of an internal transition
//! (see `write_line`): the edge text it would carry, then `/ ` and the
//! summaries of its actions when it has any (`tick #91;g#93; / raise(x)`),
//! or `/` for one with neither. A plain state shows the line as a
//! description, `<ident> : <line>`, after its declaration, which keeps its
//! shape a rectangle; a state drawn with a block shows it on a note of its
//! own, `note left of <ident> : <line>`, after the block, since the reading
//! of Mermaid 11.9.0 this module rests on covers the descriptions of a
//! node only. A note is drawn outside the block, as for a history state.
//!
//! Two states with one id are two states of the diagram: the first drawn
//! state with the id is named by it (or by its alias), and each later one
//! by the next alias `sN`, declared `state "<id>" as sN`, with a block of
//! its own when it has one. A transition, an initial or a default marker
//! that names the id names the first. `validate` refuses such a chart
//! (`DuplicateStateId`).
//!
//! What is not drawn, and what is assumed:
//! - The entry and exit actions of a state, the actions of a transition
//!   with a target, whether a transition is internal, its quorum (also on
//!   the line of a transition without a target), and whether a history
//!   state is shallow or deep (its note says `history`).
//! - The note of a history state inside the block of its parent. The note
//!   is written in that block, right after the state, but Mermaid gives
//!   every note a group of its own that has no parent, whatever the form or
//!   the side of the note, so it draws the note outside the block, joined
//!   to the state by a line; the state itself is drawn in its block.
//! - The chart's name, datamodel, binding, version and namespace.
//! - The block of a compound or parallel state without children: such a
//!   state is drawn as a plain state, because Mermaid cannot draw a block
//!   that holds no state. A name that no drawn state has (a target or the
//!   chart's initial that names no state) and that a transition or the
//!   chart's initial names is drawn as a state of the top level, under a
//!   declared alias when it needs one.
//! - The child states of a final, an atomic or a history state, with their
//!   transitions, and the initial of such a state. `validate` refuses child
//!   states on an atomic and a history state. A transition to such a child
//!   ends at a state of the top level, as for a name that no state has.
//! - The default entry of a compound state where it names a state outside
//!   the compound state or no state: Mermaid draws a marker only to a state
//!   of the same block. Where it names a state below one of its children,
//!   the block holds the marker `[*] --> <child>` to the child that holds
//!   it, and a note `note right of <child> : initial <ids>` after it naming
//!   the states entered below the child, written as an edge text is and
//!   joined by `, `; the note is drawn outside the block, as for a history
//!   state.
//!
//! ```rust
//! use scxml::export::mermaid::to_mermaid;
//! use scxml::model::{State, Statechart, Transition};
//!
//! let chart = Statechart::new("draft", vec![
//!     { let mut s = State::atomic("draft");
//!       s.transitions.push(Transition::new("submit", "done"));
//!       s },
//!     State::final_state("done"),
//! ]);
//!
//! let diagram = to_mermaid(&chart);
//! assert!(diagram.contains("stateDiagram-v2"));
//! ```

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::ptr;

use super::{IndentCache, Spans, drawn_walk};
use crate::model::{State, StateKind, Statechart, Transition, Visit};
use crate::resolve::{chart_default_entry, default_entry};

/// Export a statechart as a Mermaid stateDiagram-v2, writing to an `impl fmt::Write` sink.
///
/// Produces output suitable for embedding in Markdown:
/// ````markdown
/// ```mermaid
/// stateDiagram-v2
///   draft
///   review
///   done
///   [*] --> draft
///   draft --> review : submit
///   review --> done : approve #91;manager_ok#93;
///   done --> [*]
/// ```
/// ````
///
/// See the [module documentation](crate::export::mermaid) for how ids and
/// texts are written.
pub fn write_mermaid(chart: &Statechart, out: &mut impl fmt::Write) -> fmt::Result {
    let cache = IndentCache::new();
    let names = Identifiers::new(chart);

    out.write_str("stateDiagram-v2\n")?;

    // Every state is declared before any line that only mentions it (see
    // `enter_state`). First the names that no drawn state has as its
    // id: they are states of the top level.
    for name in &names.undeclared {
        declare(out, "  ", name, &names, Path::Node)?;
    }

    // Then the states, each in its block, in one walk of the drawn states:
    // a block opens when the walk enters its state and closes when it
    // leaves it. A top-level state is at depth 0, as in the parser and every
    // other walker; the indentation is one level deeper than the depth.
    let mut open: Vec<Open<'_>> = Vec::new();
    // The default markers of the compound state being left, kept from one
    // state to the next (see `markers_of`).
    let mut markers = Vec::new();
    for visit in drawn_walk(chart) {
        match visit {
            Visit::Enter { state, depth, .. } => {
                let place = open.last_mut().map(|o| {
                    o.entered += 1;
                    (o.state, o.entered - 1)
                });
                enter_state(out, state, depth, place, &cache, &names)?;
                open.push(Open { state, entered: 0 });
            }
            Visit::Leave { state, depth, .. } => {
                open.pop();
                let place = open.last().map(|o| (o.state, o.entered - 1));
                leave_state(out, state, depth, place, &cache, &names, &mut markers)?;
            }
        }
    }

    // Entry point: one `[*] -->` to each state the chart enters first.
    for initial in chart_default_entry(chart) {
        out.write_str("  [*] --> ")?;
        out.write_str(names.get(initial))?;
        out.write_char('\n')?;
    }

    // The transitions of the top-level states, and those whose target is
    // not declared in the block of their source.
    for &(state, block) in &names.drawn {
        write_transitions(out, "  ", state, block, Block::Root, &names)?;
    }

    Ok(())
}

/// Export a statechart as a Mermaid stateDiagram-v2 string.
///
/// Produces output suitable for embedding in Markdown:
/// ````markdown
/// ```mermaid
/// stateDiagram-v2
///   draft
///   review
///   done
///   [*] --> draft
///   draft --> review : submit
///   review --> done : approve #91;manager_ok#93;
///   done --> [*]
/// ```
/// ````
///
/// See the [module documentation](crate::export::mermaid) for how ids and
/// texts are written.
pub fn to_mermaid(chart: &Statechart) -> String {
    let estimated_states = chart.states.len() * 4;
    let mut out = String::with_capacity(100 + estimated_states * 80);
    // Writing to a String never fails.
    let _ = write_mermaid(chart, &mut out);
    out
}

// The rules below are read from Mermaid's state diagram grammar,
// packages/mermaid/src/diagrams/state/parser/stateDiagram.jison, at mermaid
// 11.9.0. Its lexer ignores letter case and takes the first rule in the file
// that matches at the current position (it has no `flex` option); a rule
// written as a bare word gets `\b` appended. Before it lexes, Mermaid
// rewrites the source: it removes `%%` comment lines and `%%{...}%%`
// directives, turns `<tag attr="x">` into `<tag attr='x'>`, and turns each
// `#name;` into a placeholder (`ﬂ°name¶ß`, or `ﬂ°°name¶ß` for digits) that
// it decodes into `&name;` after rendering.

/// The words a plain token must not be, in lower case: each starts a rule
/// that comes before the identifier rule `[^:\n\s\-\{]+` and matches the
/// token where the diagram writes an identifier (a token is followed by a
/// space, a line break or ` {`).
/// - `click`, `href`, `default`: bare words, matched as whole words.
/// - `note`, `state`, `class`, `classdef`, `style`, `scale`,
///   `statediagram`: matched when white space follows.
/// - `acctitle`, `accdescr`: matched before a colon (`accDescr` also before
///   a brace), as in `a --> accTitle : go`.
/// - `as`: after `state ` the rule `\s*"as"\s+` comes before the composite
///   name rule, so `state as {` reads `as` as the keyword.
/// - `hide`: begins the rule `"hide empty description"`; no line the
///   exporter writes continues a token so, but the word is kept out all the
///   same.
///
/// The rules for `direction` are written `.*direction\s+TB[^\n]*` (and BT,
/// RL, LR) and match anywhere in a line; they are kept out by `is_raw` and
/// `write_label`, not by this list.
const MERMAID_KEYWORDS: [&str; 14] = [
    "accdescr",
    "acctitle",
    "as",
    "class",
    "classdef",
    "click",
    "default",
    "hide",
    "href",
    "note",
    "scale",
    "state",
    "statediagram",
    "style",
];

/// The names of the properties of `Object.prototype`, which every ordinary
/// JavaScript object inherits: ECMA-262, 16th edition (ECMAScript 2025),
/// section 20.1.3, Properties of the Object Prototype Object: 20.1.3.1 to
/// 20.1.3.7, `__proto__` (20.1.3.8) and the legacy accessor methods
/// (20.1.3.9, Annex B.2.2 up to the 12th edition). The set is closed by the
/// standard, and its names are matched as they are spelled: JavaScript
/// tells letter case apart.
///
/// A state whose id is one of these names is never written under its id.
/// Mermaid and the layout library under it are JavaScript programs that
/// keep nodes and edges by identifier; where one of them uses a plain
/// object for that, such a name finds the inherited property before any
/// node is stored. The export does not depend on which places do: the id
/// gets an alias like any other id outside the raw form. The names with
/// underscores are no plain tokens; they are listed so that the list is the
/// standard's.
const OBJECT_PROTOTYPE_NAMES: [&str; 12] = [
    "constructor",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toLocaleString",
    "toString",
    "valueOf",
    "__proto__",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
];

/// Whether a name can be written as a Mermaid identifier as it is. The rule
/// is an allow-list: an ASCII letter, then ASCII letters and digits, with
/// single `_` between two of them (`[A-Za-z][A-Za-z0-9]*(_[A-Za-z0-9]+)*`).
/// The identifier rule `[^:\n\s\-\{]+` reads such a token whole, and Mermaid
/// shows a state written so with its id as the label: through Markdown on a
/// node (shapes/util.ts labelHelper, createText.ts) and as HTML in the title
/// of a compound or parallel state (createLabel.js). Markdown reads no syntax
/// in it: letters and digits start no rule, and marked 16.0.0 refuses an `_`
/// between two letters or digits as emphasis (Tokenizer.emStrong); a leading
/// or trailing `_`, or a run like `___`, would be read as emphasis or a rule.
/// Further, the token is no keyword in any letter case, holds no
/// `direction` in any letter case, and cannot be an identifier Mermaid makes
/// itself. Mermaid calls its top-level document `root` and gives the `[*]`
/// of a block the identifier `<block>_start` or `<block>_end` (stateDb.ts,
/// `docTranslator`), so `root` and every token ending in `_start` or `_end`
/// is kept out; no alias `sN` ends so. Last, the token is no name of
/// [`OBJECT_PROTOTYPE_NAMES`].
fn is_raw(name: &str) -> bool {
    let mut chars = name.chars();
    if !chars.next().is_some_and(|c| c.is_ascii_alphabetic()) {
        return false;
    }
    let mut after_underscore = false;
    for c in chars {
        if c == '_' {
            if after_underscore {
                return false;
            }
            after_underscore = true;
        } else if c.is_ascii_alphanumeric() {
            after_underscore = false;
        } else {
            return false;
        }
    }
    if after_underscore {
        return false;
    }
    // The name is ASCII here, so its letter case is ignored byte by byte,
    // without a lower-case copy.
    let bytes = name.as_bytes();
    let ends_with = |word: &[u8]| {
        bytes
            .len()
            .checked_sub(word.len())
            .and_then(|at| bytes.get(at..))
            .is_some_and(|end| end.eq_ignore_ascii_case(word))
    };
    !(OBJECT_PROTOTYPE_NAMES.contains(&name)
        || MERMAID_KEYWORDS
            .iter()
            .any(|word| name.eq_ignore_ascii_case(word))
        || bytes
            .windows(DIRECTION.len())
            .any(|w| w.eq_ignore_ascii_case(DIRECTION))
        || name.eq_ignore_ascii_case("root")
        || ends_with(b"_start")
        || ends_with(b"_end"))
}

/// Whether a state is drawn with a block: a compound or parallel state that
/// has children. One without children is drawn as a plain state, because
/// Mermaid cannot draw a block that holds no state (mermaid 11.9.0, read
/// from its source and not run): `state p {` and `}` with nothing between
/// them parse into an empty document (stateDiagram.jison:167-168 and
/// :211-215), which still makes the node a group of shape
/// `roundedWithTitle` (dataFetcher.ts:268-275); a group without a child is
/// handed to `insertNode` (layout-algorithms/dagre/index.js:111-129), and
/// that shape is a cluster's, not a node's (rendering-elements/nodes.ts:30-34,
/// "No such shape"). The `--` between regions that hold no state stay plain
/// nodes of shape `divider` (stateDb.ts:335-359), which fail the same way.
fn has_block(state: &State) -> bool {
    state.is_composite() && !state.children.is_empty()
}

/// A state whose block the walk is inside, with the number of its children
/// entered so far.
struct Open<'a> {
    state: &'a State,
    entered: usize,
}

/// The block of a diagram a statement is written in: the top level, the
/// block of a compound state, or one region of a parallel state. Mermaid
/// splits the block of a parallel state at each `--` into regions, and each
/// region is a block of its own.
#[derive(Clone, Copy)]
enum Block<'a> {
    Root,
    Compound(&'a State),
    Region(&'a State, usize),
}

/// Two blocks are one when they belong to the same state (by its address:
/// the chart is borrowed while it is drawn, so its states do not move), so
/// that two states of one id have two blocks.
impl PartialEq for Block<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Block::Root, Block::Root) => true,
            (Block::Compound(a), Block::Compound(b)) => ptr::eq(*a, *b),
            (Block::Region(a, i), Block::Region(b, j)) => ptr::eq(*a, *b) && i == j,
            _ => false,
        }
    }
}

impl Eq for Block<'_> {}

impl std::hash::Hash for Block<'_> {
    fn hash<H: std::hash::Hasher>(&self, hasher: &mut H) {
        match self {
            Block::Root => 0u8.hash(hasher),
            Block::Compound(state) => {
                1u8.hash(hasher);
                ptr::from_ref(*state).hash(hasher);
            }
            Block::Region(state, i) => {
                2u8.hash(hasher);
                ptr::from_ref(*state).hash(hasher);
                i.hash(hasher);
            }
        }
    }
}

/// The Mermaid identifier of every name a diagram mentions, and the block
/// every drawn state is declared in.
struct Identifiers<'a> {
    /// The alias of every name that cannot be written as it is.
    aliases: HashMap<&'a str, String>,
    /// The names that no drawn state has as its id, in order of mention.
    undeclared: Vec<&'a str>,
    /// The fork of every drawn transition that has one (see `fork_home`),
    /// by the address of the transition: the chart is borrowed while it is
    /// drawn, so its transitions do not move.
    forks: HashMap<*const Transition, Fork<'a>>,
    /// The transitions whose fork is declared in another block than their
    /// source, with the source and its block, by the block the fork is
    /// declared in, each list in document order.
    lifted: HashMap<Block<'a>, Vec<(&'a State, Block<'a>, &'a Transition)>>,
    /// The block of every drawn state, by id (the first state with an id,
    /// when ids repeat).
    blocks: HashMap<&'a str, Block<'a>>,
    /// Every drawn state with its block, in document order: every state at
    /// every depth, and the children of the states drawn with a block only
    /// (see `has_block`), as `write_mermaid` draws them.
    drawn: Vec<(&'a State, Block<'a>)>,
    /// Where each drawn state lies in the walk, so that whether a state
    /// holds another is answered in constant steps.
    spans: Spans<'a>,
    /// The alias of every drawn state that repeats the id of a drawn state
    /// before it, by the address of the state.
    repeats: HashMap<*const State, String>,
    /// The pre-order position of every drawn state, by its address.
    positions: HashMap<*const State, usize>,
}

impl<'a> Identifiers<'a> {
    /// Aliases `s0`, `s1`, ... in document order for the drawn state ids
    /// that cannot be written as they are, then for the other names written
    /// (the chart's initial and targets that name no drawn state), then for
    /// each drawn state that repeats the id of a drawn state before it,
    /// skipping every alias that is itself a name of the diagram. Other
    /// names keep their name, so two different names never share an
    /// identifier. The forks of the transitions that have one take
    /// the next aliases, in document order, so a fork shares its identifier
    /// with no name and no other fork.
    fn new(chart: &'a Statechart) -> Self {
        let mut drawn = Vec::with_capacity(chart.states.len());
        let mut spans = Spans::new();
        let mut positions = HashMap::with_capacity(chart.states.len());
        let mut last = 0;
        // The children entered so far of each state whose block the walk is
        // inside, for the region a child of a parallel state is.
        let mut entered: Vec<usize> = Vec::new();
        for visit in drawn_walk(chart) {
            match visit {
                Visit::Enter {
                    state,
                    parent,
                    index,
                    ..
                } => {
                    let place = entered.last_mut().map(|n| {
                        *n += 1;
                        *n - 1
                    });
                    let block = match (parent, place) {
                        (Some(p), Some(i)) if p.kind == StateKind::Parallel => Block::Region(p, i),
                        (Some(p), _) => Block::Compound(p),
                        (None, _) => Block::Root,
                    };
                    drawn.push((state, block));
                    positions.insert(ptr::from_ref(state), index);
                    spans.enter(&state.id, index);
                    last = index;
                    entered.push(0);
                }
                Visit::Leave { state, index, .. } => {
                    entered.pop();
                    if has_block(state) {
                        spans.leave(index, last);
                    }
                }
            }
        }

        let mut blocks = HashMap::with_capacity(drawn.len());
        let mut names: HashSet<&'a str> = HashSet::with_capacity(drawn.len());
        let mut order: Vec<&'a str> = Vec::with_capacity(drawn.len());
        // The drawn states that repeat the id of a drawn state before them,
        // in document order.
        let mut repeated: Vec<&'a State> = Vec::new();
        for &(state, block) in &drawn {
            blocks.entry(state.id.as_str()).or_insert(block);
            if names.insert(state.id.as_str()) {
                order.push(state.id.as_str());
            } else {
                repeated.push(state);
            }
        }
        // Then the names the chart's initial and the transitions mention, in
        // that order.
        let mentioned = chart_default_entry(chart).iter().chain(
            drawn
                .iter()
                .flat_map(|&(state, _)| &state.transitions)
                .flat_map(|t| &t.targets),
        );
        for name in mentioned {
            if names.insert(name.as_str()) {
                order.push(name.as_str());
            }
        }

        let mut aliases = HashMap::new();
        let mut undeclared = Vec::new();
        let mut next = 0usize;
        let mut fresh = || loop {
            let candidate = format!("s{next}");
            next += 1;
            if !names.contains(candidate.as_str()) {
                break candidate;
            }
        };
        for name in order {
            if !blocks.contains_key(name) {
                undeclared.push(name);
            }
            if is_raw(name) {
                continue;
            }
            aliases.insert(name, fresh());
        }
        // A drawn state that repeats the id of a drawn state before it is a
        // state of its own, under the next alias.
        let mut repeats = HashMap::new();
        for state in repeated {
            repeats.insert(ptr::from_ref(state), fresh());
        }
        let mut forks = HashMap::new();
        let mut lifted: HashMap<Block<'a>, Vec<_>> = HashMap::new();
        for &(state, block) in &drawn {
            for t in &state.transitions {
                let at = positions.get(&ptr::from_ref(state)).copied();
                if let Some(home) = fork_home(at, block, t, &blocks, &spans) {
                    let ident = fresh();
                    forks.insert(ptr::from_ref(t), Fork { ident, home });
                    if home != block {
                        lifted.entry(home).or_default().push((state, block, t));
                    }
                }
            }
        }
        Self {
            aliases,
            undeclared,
            forks,
            lifted,
            blocks,
            drawn,
            spans,
            repeats,
            positions,
        }
    }

    /// The identifier a drawn state is written as: the identifier of its id,
    /// or its own alias when it repeats the id of a drawn state before it.
    fn ident<'s>(&'s self, state: &'s State) -> &'s str {
        match self.repeats.get(&ptr::from_ref(state)) {
            Some(alias) => alias.as_str(),
            None => self.get(&state.id),
        }
    }

    /// The alias a drawn state is declared with, if it has one.
    fn alias_of(&self, state: &State) -> Option<&str> {
        self.repeats
            .get(&ptr::from_ref(state))
            .or_else(|| self.aliases.get(state.id.as_str()))
            .map(String::as_str)
    }

    /// Whether a drawn state is the first drawn state named `name`.
    fn is(&self, state: &State, name: &str) -> bool {
        let at = self.positions.get(&ptr::from_ref(state)).copied();
        at.is_some() && at == self.spans.first(name)
    }

    /// Whether a drawn state is, or holds, the first drawn state named
    /// `name`: two lookups and two comparisons, whatever the depth.
    fn is_or_holds(&self, state: &State, name: &str) -> bool {
        match (
            self.positions.get(&ptr::from_ref(state)),
            self.spans.first(name),
        ) {
            (Some(&holder), Some(at)) => holder == at || self.spans.holds(holder, at),
            _ => false,
        }
    }

    /// The identifier a name is written as.
    fn get<'s>(&'s self, name: &'s str) -> &'s str {
        self.aliases.get(name).map_or(name, String::as_str)
    }

    /// Whether a statement in `block` may name `target`: naming a state at
    /// the top level never moves it, and naming it in its own block keeps it
    /// there.
    fn in_block(&self, block: Block<'a>, target: &str) -> bool {
        block == Block::Root || self.blocks.get(target) == Some(&block)
    }
}

/// The fork a transition is drawn through: its identifier, and the block it
/// is declared in.
struct Fork<'a> {
    ident: String,
    home: Block<'a>,
}

/// The block the fork of a transition is declared in, or `None` when the
/// transition is drawn as one edge from its source to its target.
///
/// `source` is the pre-order position of the source.
///
/// A transition has a fork when it has several targets (see
/// `write_transitions`), and when it joins a state drawn with a block and a
/// state inside that block, in either direction. Mermaid draws no line for
/// such an edge (mermaid 11.9.0, read from its source and not run). Its
/// layout swaps the end that is a block for a state inside the block and
/// marks the edge `fromCluster` or `toCluster`
/// (layout-algorithms/dagre/mermaid-graphlib.js:223-288); the drawn path is
/// then cut where it first meets the box of the block, walking from the
/// other end (rendering-elements/edges.js:470-486 and :319-353). When that
/// other end is inside the box, the first point of the walk is inside
/// already: the cut keeps that one point and drops the rest (edges.js:327-349,
/// with :283-288 and :308-313 for a segment of no length), so the edge is a
/// path of one point with its text beside it. An edge with a fork outside
/// the block has both of its parts cross the border of the block, which is
/// the case the cut is made for.
///
/// A transition from a state with a block to itself needs no fork: Mermaid
/// replaces every edge from a node to itself by two small nodes beside the
/// node and three edges, and marks the outer two as leaving and entering
/// the block when the node is one (layout-algorithms/dagre/index.js:307-361,
/// :353-356).
///
/// The fork is declared in the block of the source. When targets hold the
/// source, it is declared in the block of the outermost of them instead, so
/// that it stands outside every block the transition enters or leaves: no
/// target then holds the fork, and the source, if it has a block, does not
/// either.
///
/// Whether a state holds another is answered from the pre-order positions
/// of the drawn states (see `Spans`), in constant steps for each target,
/// never by walking up the blocks.
fn fork_home<'a>(
    source: Option<usize>,
    block: Block<'a>,
    t: &'a Transition,
    blocks: &HashMap<&'a str, Block<'a>>,
    spans: &Spans<'a>,
) -> Option<Block<'a>> {
    // The first drawn state each target names, by its position.
    let targets = || {
        t.targets
            .iter()
            .filter_map(|target| spans.first(target).map(|at| (target.as_str(), at)))
    };
    // The outermost target that holds the source: of the targets that hold
    // it, the one the walk entered first.
    let around = targets()
        .filter(|&(_, at)| source.is_some_and(|s| spans.holds(at, s)))
        .min_by_key(|&(_, at)| at)
        .map(|(target, _)| target);
    // A target that the source holds.
    let within = targets().any(|(_, at)| source.is_some_and(|s| spans.holds(s, at)));
    if t.targets.len() < 2 && around.is_none() && !within {
        return None;
    }
    Some(match around {
        Some(holder) => blocks.get(holder).copied().unwrap_or(Block::Root),
        None => block,
    })
}

/// The block an edge is written in: the block both of its ends are declared
/// in, and the top level when they are declared in two blocks, where naming
/// a state does not move it.
fn shared<'a>(from: Block<'a>, to: Block<'a>) -> Block<'a> {
    if from == to { from } else { Block::Root }
}

/// The default markers of a compound state drawn with a block, in the
/// order of its default entry (the declared initial, otherwise the first
/// child that is not a history state): for each id of it, the child of the
/// state that is that state or holds it, each child once, with the ids
/// below the child that it holds, for a note. The default entry is a legal
/// set, so one child holds all its ids; if several do, each has a marker.
/// An id that names a state outside the compound state, or no state, has
/// no marker: a statement in this block that named it would move that
/// state here, and a name that no state has would be drawn as a state
/// inside the block.
///
/// Each drawn child's subtree is a range of the walk after the child, and
/// the children are drawn in document order, the order of their positions,
/// so the only child that can hold an id is the last one at or before the
/// id's place: one binary search over the children and one question per
/// id, whatever the number of children.
///
/// The markers are written into `markers`, which the caller keeps from one
/// compound state to the next, so that they take no allocation of their
/// own. A default entry is held by one child as a rule, so the table of the
/// marked children is made only when a second child is marked.
fn markers_of<'a>(
    state: &'a State,
    names: &Identifiers<'a>,
    markers: &mut Vec<(&'a State, Vec<&'a str>)>,
) {
    markers.clear();
    let position = |c: &State| names.positions.get(&ptr::from_ref(c)).copied();
    let mut marker_of: HashMap<*const State, usize> = HashMap::new();
    for entry in default_entry(state) {
        let holder = names.spans.first(entry).and_then(|at| {
            let k = state
                .children
                .partition_point(|c| position(c).is_some_and(|p| p <= at));
            state.children.get(k.checked_sub(1)?)
        });
        let Some(child) = holder.filter(|c| names.is_or_holds(c, entry)) else {
            continue;
        };
        let found = match markers.as_slice() {
            [] => None,
            [(only, _)] => ptr::eq(*only, child).then_some(0),
            _ => marker_of.get(&ptr::from_ref(child)).copied(),
        };
        let at = match found {
            Some(at) => at,
            None => {
                if let [(only, _)] = markers.as_slice() {
                    marker_of.insert(ptr::from_ref(*only), 0);
                }
                let at = markers.len();
                if at > 0 {
                    marker_of.insert(ptr::from_ref(child), at);
                }
                markers.push((child, Vec::new()));
                at
            }
        };
        if !names.is(child, entry)
            && let Some((_, deep)) = markers.get_mut(at)
        {
            deep.push(entry.as_str());
        }
    }
}

/// Declares a name as a state in the block being written: `state "<label>"
/// as <alias>` when the name has an alias, the label written for the path
/// it takes, and the name on a line of its own otherwise.
fn declare(
    out: &mut impl fmt::Write,
    indent: &str,
    name: &str,
    names: &Identifiers<'_>,
    path: Path,
) -> fmt::Result {
    declare_as(
        out,
        indent,
        name,
        names.aliases.get(name).map(String::as_str),
        path,
    )
}

/// Declares a name as a state under `alias` when it has one, as `declare`
/// does.
fn declare_as(
    out: &mut impl fmt::Write,
    indent: &str,
    name: &str,
    alias: Option<&str>,
    path: Path,
) -> fmt::Result {
    out.write_str(indent)?;
    if let Some(alias) = alias {
        out.write_str("state \"")?;
        write_label(out, name, path, &[])?;
        out.write_str("\" as ")?;
        out.write_str(alias)?;
    } else {
        out.write_str(name)?;
    }
    out.write_char('\n')
}

/// The text a label or an edge text shows: the text itself, with the few
/// characters Mermaid cannot show as they are written in a visible form that
/// starts with a backslash. Every other backslash is shown doubled, so the
/// form is one to one: a shown backslash always starts `\\`, `\x` and two
/// hex digits, `\u{...}` or `\(empty)`.
/// - A backslash is shown as `\\`.
/// - A control character, tab and line breaks included, is shown as `\x`
///   and two upper-case hex digits.
/// - White space other than one space between two characters that are not
///   white space is shown as `\u{...}` with its hex code: Mermaid trims a
///   label, Markdown reads four leading spaces as code, and HTML draws a run
///   of spaces as one.
/// - `¶` before `ß`, and `ﬂ` before `°`, are shown as `\u{B6}` and
///   `\u{FB02}`: Mermaid decodes these pairs into `;` and `&` in the drawn
///   picture (utils.ts decodeEntities, run over the SVG text in
///   mermaidAPI.ts cleanUpSvgCode).
/// - A `$` after a `$` is shown as `\u{24}`: Mermaid draws `$$...$$` as KaTeX
///   (common.ts katexRegex, createText.ts addHtmlSpan).
/// - A `:` before `fa-` is shown as `\u{3A}`: Mermaid replaces
///   `fa:fa-name` with an icon (createText.ts replaceIconSubstring,
///   createLabel.js).
/// - A `"` after `marker-end=` is shown as `\u{22}`. Mermaid's last pass
///   over the drawn picture, taken as text, replaces every
///   `marker-end="url(<address>#` by `marker-end="url(#` (mermaidAPI.ts:190-195,
///   in the default configuration), and a `"` inside a drawn text stands in
///   that text as it is (mermaidAPI.ts:444 takes `innerHTML`, which writes
///   only `&`, `<`, `>` and U+00A0 of a text as entities), so a text that
///   held the pattern would be shown with its address removed. The pattern
///   needs `marker-end="`, and no shown text holds that: every form above
///   starts with a backslash and goes on with `\`, `x`, `u`, `{`, `}`, `(`,
///   `)`, hex digits or `empty`, so none can end where the `m` of
///   `marker-end=` begins, and the shown text holds `marker-end=` before a
///   `"` only where the text itself does, where that `"` is shown as
///   `\u{22}`. Nor can the pattern form across two parts of an edge text: a
///   space, `[` or `⏱` stands between them. The same pass replaces `<br>`
///   (mermaidAPI.ts:200); the `<` of a drawn text is an entity there.
/// - A character that draws nothing or reorders what is drawn (Unicode
///   Default_Ignorable_Code_Point and Bidi_Control, see
///   `dot::DEFAULT_IGNORABLE`) is shown as `\u{...}`, and so is a
///   noncharacter (see `dot::is_noncharacter`), which has no glyph and
///   which XML, and so an SVG, cannot hold when it is U+FFFE or U+FFFF.
/// - A character of `reserved` is shown as `\u{...}`: an edge text reserves
///   the characters that join its parts.
/// - The empty text is shown as `\(empty)`.
fn display(text: &str, reserved: &[char]) -> String {
    if text.is_empty() {
        return String::from("\\(empty)");
    }
    let chars: Vec<char> = text.chars().collect();
    // U+FEFF, which the trim Mermaid applies to a label takes for white
    // space, is no white space to this rule: like every character that
    // draws nothing it is shown by its row of `dot::DEFAULT_IGNORABLE`.
    let is_space = char::is_whitespace;
    let mut out = String::with_capacity(text.len() + 4);
    for (i, &c) in chars.iter().enumerate() {
        let prev = i.checked_sub(1).and_then(|j| chars.get(j)).copied();
        let next = chars.get(i + 1).copied();
        let rest = &chars[i + 1..];
        if c == '\\' {
            out.push_str("\\\\");
        } else if c.is_control() {
            out.push_str("\\x");
            out.push(hex_digit(u32::from(c) >> 4));
            out.push(hex_digit(u32::from(c)));
        } else if is_space(c)
            && !(c == ' '
                && prev.is_some_and(|p| !is_space(p))
                && next.is_some_and(|n| !is_space(n)))
            || (c == '\u{B6}' && next == Some('\u{DF}'))
            || (c == '\u{FB02}' && next == Some('\u{B0}'))
            || (c == '$' && prev == Some('$'))
            || (c == ':' && rest.starts_with(&['f', 'a', '-']))
            || (c == '"' && chars[..i].ends_with(&MARKER_END))
            || reserved.contains(&c)
            || super::dot::is_default_ignorable(c)
            || super::dot::is_noncharacter(c)
        {
            out.push_str("\\u{");
            let code = u32::from(c);
            let mut started = false;
            for shift in (0..8).rev().map(|n| n * 4) {
                let digit = (code >> shift) & 0xF;
                if digit != 0 || started || shift == 0 {
                    started = true;
                    out.push(hex_digit(digit));
                }
            }
            out.push('}');
        } else {
            out.push(c);
        }
    }
    out
}

/// The text before the quotation mark of the attribute that Mermaid's last
/// pass over the drawn picture rewrites (see [`display`]).
const MARKER_END: [char; 11] = ['m', 'a', 'r', 'k', 'e', 'r', '-', 'e', 'n', 'd', '='];

/// The upper-case hex digit of the low four bits of `n`.
fn hex_digit(n: u32) -> char {
    char::from_digit(n & 0xF, 16).map_or('0', |d| d.to_ascii_uppercase())
}

/// The path a written text takes through Mermaid (mermaid 11.9.0, read from
/// its source and not run). Both paths start with Mermaid's entity pass,
/// which turns each `#<decimal>;` into a placeholder, and with the lexer.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Path {
    /// The label of a state drawn as a node (a leaf state, or a name no
    /// drawn state has). shapes/util.ts labelHelper (:43) turns each
    /// placeholder into the entity text `&#<decimal>;` (utils.ts
    /// decodeEntities, :924-926) and hands the text to the sanitiser, which
    /// gives a text without `<` back as it is (dompurify 3.2.5, the version
    /// Mermaid's lockfile names, purify.ts:1510-1521; no written label holds
    /// a `<`). createText.ts then reads that text as Markdown
    /// (handle-markdown-text.ts markdownToHTML, marked 16.0.0) and inserts
    /// what Markdown prints as HTML, which turns each `&#<decimal>;` into
    /// its character.
    Node,
    /// An edge text (edges.js insertEdgeLabel), read as Markdown while its
    /// placeholders are still in it and decoded only after, and the title
    /// of a compound or parallel state (clusters.js roundedWithTitle,
    /// createLabel.js), whose placeholders are decoded and inserted as HTML
    /// without Markdown.
    Text,
}

/// The ASCII punctuation that a Mermaid lexer rule, the entity pass, the
/// comment and directive passes, or the markup pass acts on, wherever it
/// stands in a label: written as a code in both paths.
const LEXER_PUNCTUATION: &str = "\"#%&:;<>[]{}|";

/// Write a label (the text of `state "<label>" as sN`) or an edge text
/// (after ` : `) so that Mermaid reads it as one token and shows the text
/// that [`display`] gives for it, for any text.
///
/// The written form is an allow-list. Of the shown text, an ASCII letter or
/// digit, one space between two other characters, an `_` between two ASCII
/// letters or digits, and a character outside ASCII other than `ﬂ` and `¶`
/// are written as they are; every other character is written in a form
/// Mermaid gives back as it:
/// - on the Node path an ASCII punctuation character `p` is written `\p`,
///   or `\` and the code of `p` when `p` is in [`LEXER_PUNCTUATION`].
///   Markdown reads `\p` as an escape and prints `p` (marked rules.ts:252,
///   `escape`, takes every ASCII punctuation character). A code reaches
///   Markdown as the entity text `&#<decimal>;` (see [`Path::Node`]): of
///   `\&#<decimal>;` Markdown reads `\&` as an escape and `#<decimal>;` as
///   text and prints `&#<decimal>;`, which the HTML insertion turns into
///   `p`;
/// - on the Text path it is written as its code, `#<decimal>;`, whose
///   placeholder Markdown reads as plain text and which becomes the
///   character only in the HTML;
/// - `ﬂ` and `¶` are written as codes on both paths, so that every
///   placeholder the entity pass makes comes from a code written here. On
///   the Node path such a code, and the code of a letter that would
///   complete `direction`, reaches Markdown as `&#<decimal>;` without a
///   backslash before it, which is text to Markdown as well.
///
/// Why the raw characters are inert, stage by stage:
/// - Lexer (stateDiagram.jison): a declaration label is read by
///   STATE_STRING, `[^"]*`, and an edge text by DESCR, `\s*":"[^:\n;]+`;
///   neither holds a raw `"`, `:`, `;` or line break. The STATE rules
///   `.*"<<fork>>"` and kin need `<` or `[`; the comment rules need `#` or
///   `%`; the rules `.*direction\s+(TB|BT|RL|LR)` need the word
///   `direction`, whose completing letter is written as a code (see
///   `LabelWriter`).
/// - Entity pass (utils.ts encodeEntities): its `#\w+;` matches only the
///   codes written here, and its `style.*:\S*#.*;` needs a raw `:`.
/// - Markdown (marked 16.0.0): the raw characters are letters, digits,
///   single inner spaces, `_` before a letter or digit, characters outside
///   ASCII and, on the Node path, the `&`, `#`, digits and `;` of an
///   entity, which start no block or inline rule where they stand (a `#`
///   opens a heading at the start of a line only, and no entity starts
///   with it). A raw `_` stands between two ASCII letters or digits of the
///   shown text and is followed by a raw letter or digit: the letter that
///   completes `direction`, the only one written as a code, follows an
///   `o`. Tokenizer.emStrong refuses a `_` between two letters or digits
///   as the start of emphasis, and closes emphasis only at a `_` that
///   white space, punctuation or the end follows (rules.ts:305-316,
///   emStrongRDelimUnd), so no `_` written here closes any, and without a
///   closing `_` there is no emphasis (Tokenizer.ts:691-757).
///   markdownToHTML prints text and escape tokens as they are.
/// - Icons and KaTeX run on the HTML after Markdown; [`display`] breaks
///   `fa:fa-` and `$$`.
/// - Mermaid's final decode over the SVG text acts on `ﬂ°`, `ﬂ°°` and `¶ß`;
///   [`display`] breaks those pairs. Its rewrite of `marker-end="url(...#`
///   needs `marker-end="`, which [`display`] breaks as well.
fn write_label(
    out: &mut impl fmt::Write,
    text: &str,
    path: Path,
    reserved: &[char],
) -> fmt::Result {
    if shown_as_written(text, reserved) {
        return write_shown(out, text.as_bytes(), path);
    }
    let shown: Vec<char> = display(text, reserved).chars().collect();
    write_shown(out, &shown, path)
}

/// Whether [`display`] shows `text` as it is written with `reserved`, found
/// byte by byte: a text that is not empty, of ASCII letters, digits and
/// punctuation other than `\`, `$`, `:`, `"` and the characters of
/// `reserved`, with no space. No rule of `display` acts on such a text: it
/// holds no backslash, control character, white space, `$`, `:`, `"`,
/// character of `reserved`, character outside ASCII or empty text.
fn shown_as_written(text: &str, reserved: &[char]) -> bool {
    !text.is_empty()
        && text.bytes().all(|b| {
            b.is_ascii_graphic()
                && !matches!(b, b'\\' | b'$' | b':' | b'"')
                && !reserved.contains(&char::from(b))
        })
}

/// Write the text a label shows (see [`write_label`]), one character of it
/// at a time, as bytes of ASCII or as characters.
fn write_shown<C: Copy + Into<char>>(
    out: &mut impl fmt::Write,
    shown: &[C],
    path: Path,
) -> fmt::Result {
    let mut writer = LabelWriter { out, matched: 0 };
    for (i, c) in shown.iter().map(|&c| Into::<char>::into(c)).enumerate() {
        let alnum_at = |j: Option<usize>| {
            j.and_then(|j| shown.get(j))
                .is_some_and(|&c| Into::<char>::into(c).is_ascii_alphanumeric())
        };
        if c.is_ascii_alphanumeric()
            || c == ' '
            || (c == '_' && alnum_at(i.checked_sub(1)) && alnum_at(Some(i + 1)))
        {
            writer.raw(c)?;
        } else if c.is_ascii_punctuation() {
            match path {
                Path::Node if LEXER_PUNCTUATION.contains(c) => {
                    writer.raw('\\')?;
                    writer.decimal(c)?;
                }
                Path::Node => {
                    writer.raw('\\')?;
                    writer.raw(c)?;
                }
                Path::Text => writer.decimal(c)?,
            }
        } else if c == '\u{FB02}' || c == '\u{B6}' {
            writer.decimal(c)?;
        } else {
            writer.raw(c)?;
        }
    }
    Ok(())
}

/// Writes a label and keeps the word `direction` out of it: `matched` is how
/// many letters of the word the output ends with, and a raw letter that
/// would complete the word is written as a code instead. The word repeats
/// no part of itself, so after a letter that breaks the match only a `d`
/// starts a new one. A code (`#<decimal>;`) holds no letter, so it ends a
/// match.
struct LabelWriter<'o, W> {
    out: &'o mut W,
    matched: usize,
}

/// The word the rules `.*direction\s+(TB|BT|RL|LR)[^\n]*` look for.
const DIRECTION: &[u8] = b"direction";

impl<W: fmt::Write> LabelWriter<'_, W> {
    fn raw(&mut self, c: char) -> fmt::Result {
        let lower = c.to_ascii_lowercase();
        let continues = DIRECTION
            .get(self.matched)
            .is_some_and(|&w| char::from(w) == lower);
        if continues && self.matched + 1 == DIRECTION.len() {
            return self.decimal(c);
        }
        self.matched = if continues {
            self.matched + 1
        } else if lower == 'd' {
            1
        } else {
            0
        };
        self.out.write_char(c)
    }

    fn decimal(&mut self, c: char) -> fmt::Result {
        self.matched = 0;
        write!(self.out, "#{};", u32::from(c))
    }
}

/// The lines of a state written as the walk enters it: the `--` before a
/// region of a parallel state after the first, its declaration in the
/// block being written, and what belongs to the state alone: the opening of
/// its own block when it is drawn with one (see `has_block`), and its note
/// when it is a history state. Its transitions are written after the
/// declarations of its block, by `leave_state` and `write_transitions`.
///
/// A state is declared before any line that only mentions it (a
/// transition, a default marker, a note), because Mermaid fixes the shape
/// of a node at the first statement that names it (mermaid 11.9.0, read
/// from its source and not run): dataFetcher.ts:219-227 stores a node on
/// its first mention only, with the shape of that statement, and a later
/// statement changes the shape only through a description
/// (dataFetcher.ts:235-265, back to `rect` for the one description a
/// declaration gives) or a block (dataFetcher.ts:268-275, a group). A
/// declaration is a statement whose parsed form carries `type: 'default'`,
/// which gives the shape `rect` (dataFetcher.ts:207-216):
/// - the identifier on a line of its own (stateDiagram.jison:188 and
///   :312-316);
/// - `state "<label>" as <alias>` (stateDiagram.jison:216-226);
/// - `state <id> {`, the line that opens the block of a state drawn with
///   one, when it has no alias (stateDiagram.jison:211-215).
///
/// A note carries no type (stateDiagram.jison:244-248): a state first
/// named by its note gets the shape `undefined`, which Mermaid cannot draw
/// (rendering-elements/nodes.ts:30-34, "No such shape"). The two ends of a
/// transition are parsed as an identifier line is (stateDiagram.jison:196-207
/// and :312-320), so by that reading only a note can leave a node without a
/// shape; the export does not rest on it and puts the declaration first for
/// every state.
fn enter_state<'a>(
    out: &mut impl fmt::Write,
    state: &'a State,
    depth: usize,
    place: Option<(&'a State, usize)>,
    cache: &IndentCache,
    names: &Identifiers<'a>,
) -> fmt::Result {
    let indent = cache.get(depth + 1);
    let ident = names.ident(state);
    let block = has_block(state);

    // A region of a parallel state after the first is set off from the one
    // before it.
    if let Some((parent, i)) = place
        && parent.kind == StateKind::Parallel
        && i > 0
    {
        out.write_str(indent)?;
        out.write_str("--\n")?;
    }

    // The declaration. A state drawn with a block and without an alias is
    // declared by the line that opens its block.
    if !block || names.alias_of(state).is_some() {
        let path = if block { Path::Text } else { Path::Node };
        declare_as(out, indent, &state.id, names.alias_of(state), path)?;
    }
    // A plain state shows each of its transitions without a target as a
    // description, `<ident> : <line>`, after its declaration.
    if !block {
        for t in state.transitions.iter().filter(|t| t.targets.is_empty()) {
            out.write_str(indent)?;
            out.write_str(ident)?;
            out.write_str(" : ")?;
            write_line(out, t, Path::Node)?;
            out.write_char('\n')?;
        }
    }

    match state.kind {
        StateKind::Compound | StateKind::Parallel if block => {
            out.write_str(indent)?;
            out.write_str("state ")?;
            out.write_str(ident)?;
            out.write_str(" {\n")?;
        }
        StateKind::History(_) => {
            // Mermaid draws this note outside the block the state is in
            // (mermaid 11.9.0, read from its source and not run). A note
            // of either side and of either form, on one line or ended by
            // `end note`, is the same statement (stateDiagram.jison:244-248,
            // lexed at :124-125 and :131-133), for which dataFetcher.ts
            // makes a group that holds the note (:310-325, :346) and gets
            // no parent (:327-340; the state keeps the block as its
            // parent, :301-304), and the layout gives a node a parent only
            // from that field (layout-algorithms/dagre/index.js:299-304).
            // A note without a state (`note "..." as id`, :249) makes no
            // statement at all. So no form of the note stays in the
            // block; the module documentation says where it is drawn.
            out.write_str(indent)?;
            out.write_str("note right of ")?;
            out.write_str(ident)?;
            out.write_str(" : history\n")?;
        }
        StateKind::Atomic | StateKind::Final | StateKind::Compound | StateKind::Parallel => {}
    }
    Ok(())
}

/// The lines of a state written as the walk leaves it, when every state
/// inside it is written: for a compound state with a block, its default
/// marker `[*] --> <child>`, the transitions of its children and the forks
/// lifted into it, and the end of its block; for a parallel state with a
/// block, the end of its block. A child of a parallel state is a region:
/// its transitions that stay in the region and the forks lifted into it
/// follow it, before the next region. `place` is the state's parent and its
/// position among the parent's children, `None` at the top level.
fn leave_state<'a>(
    out: &mut impl fmt::Write,
    state: &'a State,
    depth: usize,
    place: Option<(&'a State, usize)>,
    cache: &IndentCache,
    names: &Identifiers<'a>,
    markers: &mut Vec<(&'a State, Vec<&'a str>)>,
) -> fmt::Result {
    let indent = cache.get(depth + 1);
    let inner_indent = cache.get(depth + 2);
    match state.kind {
        StateKind::Compound if has_block(state) => {
            // The default markers, then a note on each child that holds a
            // state entered by default below it, naming those states.
            markers_of(state, names, markers);
            for (child, _) in markers.iter() {
                out.write_str(inner_indent)?;
                out.write_str("[*] --> ")?;
                out.write_str(names.ident(child))?;
                out.write_char('\n')?;
            }
            for (child, deep) in markers.iter().filter(|(_, deep)| !deep.is_empty()) {
                out.write_str(inner_indent)?;
                out.write_str("note right of ")?;
                out.write_str(names.ident(child))?;
                out.write_str(" : initial ")?;
                for (i, id) in deep.iter().enumerate() {
                    if i > 0 {
                        out.write_str(", ")?;
                    }
                    write_label(out, id, Path::Text, &[','])?;
                }
                out.write_char('\n')?;
            }
            // The transitions of each child, once: a child's own block
            // holds the transitions of its children.
            let inner = Block::Compound(state);
            for child in &state.children {
                write_transitions(out, inner_indent, child, inner, inner, names)?;
            }
            write_lifted_forks(out, inner_indent, inner, names)?;
            out.write_str(indent)?;
            out.write_str("}\n")?;
        }
        StateKind::Parallel if has_block(state) => {
            out.write_str(indent)?;
            out.write_str("}\n")?;
        }
        _ => {}
    }
    // A state drawn with a block shows each of its transitions without a
    // target on a note of its own, after its block: the module's reading of
    // Mermaid covers the descriptions of a node only.
    if has_block(state) {
        let ident = names.ident(state);
        for t in state.transitions.iter().filter(|t| t.targets.is_empty()) {
            out.write_str(indent)?;
            out.write_str("note left of ")?;
            out.write_str(ident)?;
            out.write_str(" : ")?;
            write_line(out, t, Path::Text)?;
            out.write_char('\n')?;
        }
    }
    // A region holds one child: its declaration, then its transitions to
    // itself.
    if let Some((parent, i)) = place
        && parent.kind == StateKind::Parallel
    {
        let region = Block::Region(parent, i);
        write_transitions(out, indent, state, region, region, names)?;
        write_lifted_forks(out, indent, region, names)?;
    }
    Ok(())
}

/// Writes the lines of a state, declared in `block`, that mention other
/// states and belong in the block `here`, which is the state's own block or
/// the top level: the `<state> --> [*]` of a final state, in its own block,
/// and its transitions. A transition is written in the block of its source
/// when its target is declared in that block too, and at the top level
/// otherwise (see the module documentation). A history state's transition
/// is its default target.
///
/// A transition with several targets goes through a fork: `state <fork>
/// [[fork]]` in the block of its source, one edge with the edge text from
/// the source to the fork, and one edge without a text from the fork to
/// each target, each edge written in the block both of its ends are
/// declared in, or at the top level. So does a transition between a state
/// with a block and a state inside it; `fork_home` says why, and where its
/// fork is declared. `[[fork]]` after `state ` is the fork state of Mermaid's
/// grammar (mermaid 11.9.0, read from its source and not run:
/// stateDiagram.jison:102 gives the token FORK and :232-234 a state of type
/// `fork`); the type is the node's shape (dataFetcher.ts:214-216), a bar
/// that draws no label (rendering-elements/shapes.ts:240-246,
/// shapes/forkJoin.ts:14). A fork is a node as a state is: it lies in the
/// block of the statements that name it, and naming it at the top level
/// does not move it, so an edge from it to a state of another block is
/// written at the top level as any transition is. The grammar has the form
/// `<<fork>>` too; the bracket form keeps `<` out of the diagram.
fn write_transitions<'a>(
    out: &mut impl fmt::Write,
    indent: &str,
    state: &'a State,
    block: Block<'a>,
    here: Block<'a>,
    names: &Identifiers<'a>,
) -> fmt::Result {
    let ident = names.ident(state);
    let home = here == block;
    if home && state.kind == StateKind::Final {
        out.write_str(indent)?;
        out.write_str(ident)?;
        out.write_str(" --> [*]\n")?;
    }
    for t in &state.transitions {
        if names.forks.contains_key(&ptr::from_ref(t)) {
            write_fork(out, indent, state, block, t, here, names)?;
            continue;
        }
        for target in &t.targets {
            if names.in_block(block, target) == home {
                write_edge(out, indent, ident, names.get(target), Some(t))?;
            }
        }
    }
    Ok(())
}

/// Writes the lines of the fork of a transition that belong in the block
/// `here`: its declaration, in the block it is declared in; the edge from
/// the source to it, with the edge text; and the edge from it to each
/// target. An edge is written in the block both of its ends are declared
/// in, or at the top level (see `shared`); a name that no drawn state has
/// is declared at the top level.
fn write_fork<'a>(
    out: &mut impl fmt::Write,
    indent: &str,
    source: &'a State,
    source_block: Block<'a>,
    t: &'a Transition,
    here: Block<'a>,
    names: &Identifiers<'a>,
) -> fmt::Result {
    let Some(fork) = names.forks.get(&ptr::from_ref(t)) else {
        return Ok(());
    };
    if here == fork.home {
        out.write_str(indent)?;
        out.write_str("state ")?;
        out.write_str(&fork.ident)?;
        out.write_str(" [[fork]]\n")?;
    }
    if shared(source_block, fork.home) == here {
        write_edge(out, indent, names.ident(source), &fork.ident, Some(t))?;
    }
    for target in &t.targets {
        let target_block = names.blocks.get(target.as_str()).copied();
        if shared(fork.home, target_block.unwrap_or(Block::Root)) == here {
            write_edge(out, indent, &fork.ident, names.get(target), None)?;
        }
    }
    Ok(())
}

/// Writes, in the block `here`, the lines of the forks declared in it whose
/// source is declared in another block: a fork stands in the block of a
/// target that holds its source (see `fork_home`).
fn write_lifted_forks<'a>(
    out: &mut impl fmt::Write,
    indent: &str,
    here: Block<'a>,
    names: &Identifiers<'a>,
) -> fmt::Result {
    for &(source, source_block, t) in names.lifted.get(&here).into_iter().flatten() {
        write_fork(out, indent, source, source_block, t, here, names)?;
    }
    Ok(())
}

/// The characters that join the parts of the line of a transition without
/// a target: those of an edge text, and the `/` before its actions.
const LINE_JOINERS: [char; 4] = ['[', ']', '\u{23F1}', '/'];

/// The characters that join the summaries of actions: the parentheses
/// around an argument and the comma between summaries.
const SUMMARY_JOINERS: [char; 3] = ['(', ')', ','];

/// The line of a transition without a target, in UML's notation of an
/// internal transition: its edge text as [`write_edge`] writes it, with
/// `/` shown as `\u{2F}` inside it, then `/ ` and the summaries of its
/// actions when it has any, after a space when the text is not empty; `/`
/// alone for a transition with neither. The first raw `/` ends the text,
/// so the line decodes to exactly one transition. A summary is a keyword
/// and its argument in parentheses (`raise(e)`, `if(...)`, `script()`), or
/// a custom action's name, with `(`, `)` and `,` shown as `\u{...}` inside
/// an argument or a name, as the DOT export draws them.
fn write_line(out: &mut impl fmt::Write, t: &Transition, path: Path) -> fmt::Result {
    let text = t.event.is_some() || t.guard.is_some() || t.delay.is_some();
    if text {
        write_edge_text(out, t, path, &LINE_JOINERS)?;
    }
    if t.actions.is_empty() {
        if !text {
            out.write_char('/')?;
        }
        return Ok(());
    }
    if text {
        out.write_char(' ')?;
    }
    out.write_str("/ ")?;
    write_summaries(out, &t.actions, path)
}

/// The summaries of actions, joined by `, `.
fn write_summaries(
    out: &mut impl fmt::Write,
    actions: &[crate::model::Action],
    path: Path,
) -> fmt::Result {
    use crate::model::{ActionKind, SendMessage, ValueOrExpr};
    for (i, action) in actions.iter().enumerate() {
        if i > 0 {
            out.write_str(", ")?;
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
            ActionKind::Log { label, .. } => ("log", label.as_deref()),
            ActionKind::Cancel { sendid } => match sendid {
                ValueOrExpr::Value(sendid) => ("cancel", Some(sendid.as_str())),
                ValueOrExpr::Expr(_) => ("cancel", None),
            },
            ActionKind::If { .. } => ("if", Some("...")),
            ActionKind::Foreach { array, .. } => ("foreach", Some(array.as_str())),
            ActionKind::Script { .. } => ("script", None),
            ActionKind::Custom { name, .. } => {
                write_label(out, name, path, &SUMMARY_JOINERS)?;
                continue;
            }
        };
        out.write_str(keyword)?;
        out.write_char('(')?;
        match (&action.kind, argument) {
            (ActionKind::If { .. }, _) => out.write_str("...")?,
            (_, Some(argument)) => write_label(out, argument, path, &SUMMARY_JOINERS)?,
            (_, None) => {}
        }
        out.write_char(')')?;
    }
    Ok(())
}

/// The characters that join the parts of an edge text: the brackets of the
/// guard and the mark before the delay.
const EDGE_JOINERS: [char; 3] = ['[', ']', '\u{23F1}'];

/// `<source> --> <target> : <event> [<guard>] ⏱<delay>`, with the label left
/// out when the transition has no event, guard or delay, and when `text` is
/// `None`: an edge from a fork to a target carries no text.
///
/// The edge text is one to one. Its shown form is `E`, `E [G]`, `E ⏱D`,
/// `E [G] ⏱D`, `[G]`, `[G] ⏱D` or `⏱D`, where `E`, `G` and `D` are the shown
/// forms of the event, the guard and the delay. Each of those is never empty
/// (the empty text shows as `\(empty)`), holds no white space at its ends,
/// and shows `[`, `]` and `⏱` as `\u{...}` (see [`display`]). So a raw `[`
/// opens the guard, the next raw `]` closes it, a raw `⏱` starts the delay,
/// and what stands before them is the event: two different triples of
/// event, guard and delay never show the same text.
fn write_edge(
    out: &mut impl fmt::Write,
    indent: &str,
    source: &str,
    target: &str,
    text: Option<&Transition>,
) -> fmt::Result {
    out.write_str(indent)?;
    out.write_str(source)?;
    out.write_str(" --> ")?;
    out.write_str(target)?;

    if let Some(t) = text.filter(|t| t.event.is_some() || t.guard.is_some() || t.delay.is_some()) {
        out.write_str(" : ")?;
        write_edge_text(out, t, Path::Text, &EDGE_JOINERS)?;
    }

    out.write_char('\n')
}

/// The edge text of a transition: `<event> [<guard>] ⏱<delay>`, each part
/// that it has, with the characters of `reserved` shown as `\u{...}`.
fn write_edge_text(
    out: &mut impl fmt::Write,
    t: &Transition,
    path: Path,
    reserved: &[char],
) -> fmt::Result {
    let mut need_space = false;
    if let Some(event) = &t.event {
        write_label(out, event, path, reserved)?;
        need_space = true;
    }
    if let Some(guard) = &t.guard {
        if need_space {
            out.write_char(' ')?;
        }
        // The brackets are codes too, so Markdown reads no link syntax.
        out.write_str("#91;")?;
        write_label(out, guard, path, reserved)?;
        out.write_str("#93;")?;
        need_space = true;
    }
    if let Some(delay) = &t.delay {
        if need_space {
            out.write_char(' ')?;
        }
        out.write_char('\u{23F1}')?;
        write_label(out, delay, path, reserved)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::Transition;

    /// The reading of `is_raw` through a lower-case copy of the name: the
    /// reference its reading in place is held to.
    fn is_raw_by_a_lower_case_copy(name: &str) -> bool {
        let mut chars = name.chars();
        if !chars.next().is_some_and(|c| c.is_ascii_alphabetic()) {
            return false;
        }
        let mut after_underscore = false;
        for c in chars {
            if c == '_' {
                if after_underscore {
                    return false;
                }
                after_underscore = true;
            } else if c.is_ascii_alphanumeric() {
                after_underscore = false;
            } else {
                return false;
            }
        }
        if after_underscore {
            return false;
        }
        let lower = name.to_ascii_lowercase();
        !(OBJECT_PROTOTYPE_NAMES.contains(&name)
            || MERMAID_KEYWORDS.contains(&lower.as_str())
            || lower.contains("direction")
            || lower == "root"
            || lower.ends_with("_start")
            || lower.ends_with("_end"))
    }

    #[test]
    fn a_label_shown_as_written_is_what_display_shows() {
        // Every text of one and two ASCII characters, and every text of
        // three over the characters the rules of `display` treat apart: a
        // text the shortcut passes is shown as it is written.
        let apart = [
            ' ', '"', '$', '(', ',', '-', '/', ':', '[', '\\', '_', 'a', 'f', '\t',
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
        texts.push("fa:fa-x".to_string());
        texts.push("marker-end=\"".to_string());
        texts.push(String::new());
        let reserved: [&[char]; 5] = [&[], &[','], &EDGE_JOINERS, &SUMMARY_JOINERS, &LINE_JOINERS];
        for text in &texts {
            for reserved in reserved {
                if shown_as_written(text, reserved) {
                    assert_eq!(display(text, reserved), *text, "reserving {reserved:?}");
                }
            }
        }
    }

    #[test]
    fn is_raw_reads_letter_case_as_a_lower_case_copy_does() {
        // Every word the rule keeps out, in three letter cases, alone and
        // with letters, digits and underscores before and after it.
        let words = MERMAID_KEYWORDS
            .iter()
            .chain(&OBJECT_PROTOTYPE_NAMES)
            .chain(&[
                "direction",
                "root",
                "start",
                "end",
                "a_start",
                "b_end",
                "s0",
            ]);
        for word in words {
            for cased in [
                word.to_string(),
                word.to_ascii_uppercase(),
                word.char_indices()
                    .map(|(i, c)| {
                        if i % 2 == 0 {
                            c.to_ascii_uppercase()
                        } else {
                            c
                        }
                    })
                    .collect(),
            ] {
                for name in [
                    cased.clone(),
                    format!("x{cased}"),
                    format!("{cased}x"),
                    format!("x_{cased}"),
                    format!("{cased}_1"),
                    format!("a1_{cased}_b"),
                ] {
                    assert_eq!(is_raw(&name), is_raw_by_a_lower_case_copy(&name), "{name}");
                }
            }
        }
    }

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

    /// A compound state `c` of `n` atomic children and, last, a parallel
    /// state of `n` regions, whose initial list names the state of each
    /// region.
    fn initial_list_under_the_last_child(n: usize) -> Statechart {
        let mut children: Vec<State> = (0..n).map(|i| State::atomic(format!("x{i}"))).collect();
        let regions = (0..n)
            .map(|i| {
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![State::atomic(format!("r{i}a"))],
                )
            })
            .collect();
        children.push(State::parallel("p", regions));
        let mut c = State::compound("c", "x0", children);
        c.initial = (0..n).map(|i| format!("r{i}a").into()).collect();
        Statechart::new("c", vec![c])
    }

    #[test]
    fn the_default_markers_find_the_child_that_holds_each_initial_id_directly() {
        // Each id of `c`'s initial list lies below its last child, `p`: the
        // child that holds it is found by its position among the children's,
        // so twice the children and ids cost at most twice the questions,
        // and a constant, where a test of each child for each id is
        // quadratic.
        let [small, large] = [500_u64, 1_000].map(|n| {
            let chart = initial_list_under_the_last_child(n as usize);
            let _ = crate::export::take_inside_counts();
            let drawn = to_mermaid(&chart);
            let (questions, _) = crate::export::take_inside_counts();
            assert!(drawn.contains("[*] --> p"), "the marker names `p`");
            assert!(questions >= n, "{questions} questions for {n} ids");
            questions
        });
        println!("questions: {small} at 500 children and ids, {large} at 1,000");
        assert!(large <= 2 * small + 4, "{large} at 1,000 against {small}");
    }

    #[test]
    fn ancestry_is_answered_in_constant_steps() {
        // A counter of the questions whether a name lies inside a state,
        // and of the steps taken to answer them: each takes the same few
        // steps however deep the chart, where a walk up the parents takes
        // one step per level.
        let chart = deep_chain();
        let _ = crate::export::take_inside_counts();
        let drawn = to_mermaid(&chart);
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
    fn simple_mermaid() {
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
                    s.transitions.push(Transition::new("reject", "draft"));
                    s
                },
                State::final_state("done"),
            ],
        );

        let diagram = to_mermaid(&chart);
        assert!(diagram.contains("stateDiagram-v2"));
        assert!(diagram.contains("[*] --> draft"));
        assert!(diagram.contains("draft --> review : submit"));
        assert!(diagram.contains("review --> done : approve #91;manager_ok#93;"));
        assert!(diagram.contains("review --> draft : reject"));
        assert!(diagram.contains("done --> [*]"));
    }

    #[test]
    fn mermaid_with_delay() {
        let mut s = State::atomic("pending");
        s.transitions
            .push(Transition::new("timeout", "expired").with_delay("PT48H"));

        let chart = Statechart::new("pending", vec![s, State::final_state("expired")]);
        let diagram = to_mermaid(&chart);
        assert!(diagram.contains("\u{23F1}PT48H"));
    }

    #[test]
    fn mermaid_compound_state() {
        let chart = Statechart::new(
            "main",
            vec![State::compound(
                "main",
                "a",
                vec![
                    {
                        let mut s = State::atomic("a");
                        s.transitions.push(Transition::new("next", "b"));
                        s
                    },
                    State::final_state("b"),
                ],
            )],
        );

        let diagram = to_mermaid(&chart);
        assert!(diagram.contains("state main {"));
        assert!(diagram.contains("[*] --> a"));
        assert!(diagram.contains("a --> b : next"));
    }

    #[test]
    fn mermaid_parallel_state() {
        let chart = Statechart::new(
            "p",
            vec![State::parallel(
                "p",
                vec![
                    State::compound(
                        "r1",
                        "r1a",
                        vec![
                            {
                                let mut s = State::atomic("r1a");
                                s.transitions.push(Transition::new("done", "r1b"));
                                s
                            },
                            State::final_state("r1b"),
                        ],
                    ),
                    State::compound(
                        "r2",
                        "r2a",
                        vec![
                            {
                                let mut s = State::atomic("r2a");
                                s.transitions.push(Transition::new("done", "r2b"));
                                s
                            },
                            State::final_state("r2b"),
                        ],
                    ),
                ],
            )],
        );

        let diagram = to_mermaid(&chart);
        assert!(diagram.contains("state p {"));
        assert!(diagram.contains("--")); // parallel region separator
    }

    #[test]
    fn write_mermaid_matches_to_mermaid() {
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

        let from_to = to_mermaid(&chart);
        let mut from_write = String::new();
        write_mermaid(&chart, &mut from_write).unwrap();
        assert_eq!(from_to, from_write);
    }
}

#[cfg(test)]
mod edges_once {
    use super::to_mermaid;
    use crate::model::{State, Statechart, Transition};

    /// Every transition is drawn exactly once, however deep it sits.
    ///
    /// A compound state used to emit its children's transitions after the
    /// children had emitted their own, and a parallel state its grandchildren's
    /// again: an atomic state's edge came out twice, and a nested compound's
    /// once per level of nesting. A chart of twenty-one transitions rendered
    /// fifty-eight edges.
    #[test]
    fn nested_transitions_are_drawn_once() {
        let mut leaf = State::atomic("leaf");
        leaf.transitions.push(Transition::new("go", "other"));
        let other = State::atomic("other");
        let mut inner = State::compound("inner", "leaf", vec![leaf, other]);
        inner.transitions.push(Transition::new("up", "done"));
        let done = State::final_state("done");
        let outer = State::compound("outer", "inner", vec![inner, done]);
        let chart = Statechart::new("outer", vec![outer]);

        let diagram = to_mermaid(&chart);
        let edges = |needle: &str| diagram.matches(needle).count();
        assert_eq!(edges("leaf --> other : go"), 1, "{diagram}");
        assert_eq!(edges("inner --> done : up"), 1, "{diagram}");
    }

    #[test]
    fn regions_of_a_parallel_state_draw_their_edges_once() {
        let mut a1 = State::atomic("a1");
        a1.transitions.push(Transition::new("tick", "a2"));
        let a2 = State::atomic("a2");
        let region_a = State::compound("region_a", "a1", vec![a1, a2]);
        let mut b1 = State::atomic("b1");
        b1.transitions.push(Transition::new("tock", "b2"));
        let b2 = State::atomic("b2");
        let region_b = State::compound("region_b", "b1", vec![b1, b2]);
        let both = State::parallel("both", vec![region_a, region_b]);
        let chart = Statechart::new("both", vec![both]);

        let diagram = to_mermaid(&chart);
        assert_eq!(diagram.matches("a1 --> a2 : tick").count(), 1, "{diagram}");
        assert_eq!(diagram.matches("b1 --> b2 : tock").count(), 1, "{diagram}");
    }
}
