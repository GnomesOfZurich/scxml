//! A generator of valid hierarchical statecharts for property tests.
//!
//! A chart is drawn as a shrinkable description and built by a fixed rule.
//! The description holds a tree of state specs, each with a kind, an id
//! pattern, children, an optional declared initial, up to two shallow or
//! deep history children, transitions, entry and exit actions, initial content,
//! data and done data; and, for the chart, a name, a declared initial, data
//! items, a binding, a version, a namespace, a script and a data model
//! language. Every reference to a state (a target, an initial, a history
//! default) is a `prop::sample::Index` resolved against the ids of the final
//! tree, so shrinking removes states without leaving a reference that names
//! nothing.
//!
//! What the generator reaches, so that a property over its charts can see a
//! loss in any of these classes:
//!
//! - every action kind, with `<if>` (with conditions of any text that is
//!   not blank, with `<elseif>` and `<else>` branches) and `<foreach>`
//!   holding further actions up to three levels deep, and now and then a
//!   chart whose entry actions nest [`DEEP_ACTION_LEVELS`] (32) levels deep,
//!   the bound the XML reader, `validate` and `resolve` accept;
//! - every arm of every action and invocation field the model holds: a value
//!   or an expression for a send's event, target, type, id and delay, an
//!   invocation's id, type and source, and a cancel's send id; a send of
//!   content or of an event with a name list and params; an assign, a data
//!   item, a send and an invocation of inline content; an invocation's
//!   params or name list, autoforward and finalize actions;
//! - raises and sends to `#_internal` of the names the rows listen for, so
//!   raised events take rows, beside raises of free text;
//! - entry and exit actions on every kind of state but a history state,
//!   invocations and data on every kind but a history or a final state, and
//!   done data on final states;
//! - a data model, the late binding, a version and a namespace other than
//!   the defaults, a chart script and a data model language;
//! - a chart initial that is the first state, a later one, a nested one,
//!   several states that form a legal specification, or none;
//! - declared initials present and absent on compound states at every
//!   level, naming a child, a deeper descendant, a history state, or several
//!   states that form a legal specification, with initial content now and
//!   then;
//! - one or two history states in compound and parallel states, shallow and
//!   deep, with a default naming a child (a deep one also a deeper
//!   descendant, or several states) or the other history state of the
//!   parent, earlier or later in the document, with default content, and
//!   with no default;
//! - transitions with no target, one, two or three, external and internal
//!   (also internal without a target), with or without an event of one to
//!   three descriptors (wildcards among them, and prefixes of other drawn
//!   names), on the done event of their own state now and then, a guard, a
//!   delay (one of the standard ones or another that parses, with a
//!   fraction of a second now and then), a quorum and actions, each placed
//!   among its state's children, before them all, between two or after
//!   them all, no earlier than the transition written before it;
//! - ids made of the whole alphabet the identifier pass of
//!   `sanitize::check` admits (ASCII letters and digits, `_ - . :`, an id
//!   starting with a digit), and now and then ids outside it (with text
//!   beyond ASCII and a character XML must escape, never white space);
//! - free text (guards, delays, action fields, data, names) holding what XML
//!   must escape, tab, LF and CR, text beyond ASCII, controls and
//!   noncharacters, and any character now and then.
//!
//! The build rule:
//!
//! - an id is a prefix, a number unique in the chart, and a suffix, drawn
//!   from lists that hold no digit, so two states never share an id;
//! - the top level holds the generated states and then one final state; a
//!   top-level state is never final before that one; each top-level state
//!   has a row on `next` to the one after it, and the last generated one a
//!   row on `restart` to the first, so every top-level state is reachable
//!   whichever state the chart starts in;
//! - a compound state has a row on `to.<id>` to each child that is not its
//!   default entry (its first declared initial, else its first child that is
//!   not a history state), so every state is reachable;
//! - a history state's one row, when it has one, is an eventless default to
//!   states inside its parent that are not history states, for a shallow
//!   history state a child of the parent, or to one other history state of
//!   the parent alone, unless that state's default leads back to it, so
//!   that defaults never name one another in a cycle;
//! - a declared initial and initial content are kept on a compound state
//!   only, initial content only beside a declared initial, invocations and
//!   data are left out of a final state, and done data out of every other;
//! - a parallel state with no children is drawn as a compound state, one
//!   with one child stays a parallel state of one region, and a final child
//!   of a parallel state is drawn as an atomic one;
//! - a guardless row that shares a canonical descriptor (or, eventless, the
//!   lack of one) and a delay of the same interval or value with an earlier
//!   guardless row of the same state is dropped (the second could never
//!   fire for it);
//! - an internal row with targets takes them from the proper descendants of
//!   its state, and is drawn external when the state has none;
//! - a list of several targets or initial states is a legal state
//!   specification: each state after the first is drawn among the states
//!   that are not history states and whose nearest common ancestor with
//!   every earlier one is a parallel state, and left out when there is none;
//!   in the targets of a row, a history state may also follow a history
//!   state of the same parent when their defaults can be entered together
//!   (each followed through the history states it names, neither ends
//!   without one, or each target of one equals or can stand beside each
//!   target of the other) and their records always agree (the same kind, or
//!   a parent whose children are all atomic), so that one row can enter two
//!   history states of one parent through their defaults; and a deep history
//!   state may stand beside an atomic state inside its parent that every
//!   configuration below the parent holds and that each target of its
//!   default equals or can stand beside, so that a default in one region
//!   stands beside a listed state in another;
//! - an invocation id, a send id and a data id written as an earlier one's
//!   is dropped (the data item with it);
//! - in three charts of four, the free text holds no character XML 1.0
//!   cannot hold and inline content is text that is well-formed element
//!   content (markup escaped), so that most charts have an XML form; the
//!   fourth keeps the text as drawn.
//!
//! What `validate` refuses is not drawn: actions, children or an initial on
//! a history state, a data id declared twice, a blank condition, a delay
//! that does not parse, an id holding white space, and what the build rules
//! above leave out. The result is filtered through `validate`, which then
//! refuses only a chart that starts in its trailing final state (nothing
//! else is reachable then).

use compact_str::CompactString;
use proptest::option;
use proptest::prelude::*;
use proptest::sample::Index;
use scxml::model::{
    Action, ActionKind, Binding, Content, DataItem, DataModel, DataValue, DoneData, ElseIf,
    HistoryKind, Invoke, InvokeData, InvokeSource, Param, ParamValue, SendMessage, State,
    StateKind, Statechart, Transition, TransitionType, ValueOrExpr,
};
use scxml::{EventDescriptor, IsoDuration};
use std::collections::{HashMap, HashSet};

/// The descriptors an event is made of, one to three of them separated by a
/// space: names, wildcards, and prefixes of other names (`e` and `e.f` of
/// `e.f.g`, `done` and `done.state` of every done event). `next`, `restart`
/// and `to.<id>` are kept for the rows the build rule adds, so a generated
/// row never conflicts with them.
pub const DESCRIPTORS: &[&str] = &[
    "go",
    "back",
    "retry",
    "error.io",
    "done.state.x",
    "*",
    "error.*",
    "a:b",
    "_x-1",
    "e.f.g",
    "e",
    "e.f",
    "done",
    "done.state",
];

/// The names a `<raise>` or a send to `#_internal` puts on the internal
/// queue: the names of [`DESCRIPTORS`], two of them lengthened by a token,
/// and the names of the rows the build adds.
pub const RAISED: &[&str] = &[
    "go",
    "back",
    "retry",
    "error.io",
    "error.io.x",
    "done.state.x",
    "a:b",
    "_x-1",
    "e.f.g",
    "e.f.g.h",
    "e",
    "next",
    "restart",
];

/// The target of a send that puts its event on the internal queue.
pub const INTERNAL: &str = "#_internal";

/// The names a name list holds: data locations, which the XML form writes
/// as a list split at white space.
const NAMES: &[&str] = &["a", "b.c", "x_1", "loc:y"];

/// Data model languages a chart names now and then, beside free text.
const LANGUAGES: &[&str] = &["ecmascript", "null", "xpath"];

/// The start of an id, which starts an XML name without a colon: the
/// counter follows it, and `validate` refuses an id that is no NCName. No
/// entry holds a digit.
pub const ID_PREFIXES: &[&str] = &[
    "s", "S", "t", "_", "_-", "_.", "x.y", "a.b", "x-y", "_-_.", "Zz",
];

/// The end of an id. No entry holds a digit or a colon.
pub const ID_SUFFIXES: &[&str] = &["", "", "", ".", "-x", "_y", "_", ".a"];

/// What an id outside the ASCII identifier alphabet starts with: a letter
/// beyond ASCII and a name character beyond it (U+00B7). No white space
/// and no character XML must escape: `validate` refuses an id that is no
/// NCName.
pub const FOREIGN_ID_PREFIX: &str = "\u{e9}\u{b7}";

/// The ids a send, an invocation or a cancel writes as a value: NCNames,
/// which `validate` requires of them.
const SEND_IDS: &[&str] = &["sid", "_q", "x.y-1", "a_b", "Zz9", "\u{e9}t"];

/// The standard delays a row can carry; other delays that parse are drawn too.
pub const DELAYS: &[&str] = &["PT1S", "PT48H", "P1D", "PT0.5S"];

/// Pieces of free text.
const PLAIN: &[&str] = &["a", "b", "x", "1", " ", "=", ";", "ok", "x < 3", "a && b"];
const MARKUP: &[&str] = &["<", ">", "&", "\"", "'", "&amp;", "]]>", "<!--", "-->"];
const WHITE: &[&str] = &["\t", "\n", "\r", "\r\n", "  "];
const WIDE: &[&str] = &["\u{e9}", "\u{3042}", "\u{10000}", "\u{2028}"];
const CONTROL: &[&str] = &[
    "\u{0}", "\u{7}", "\u{1b}", "\u{7f}", "\u{85}", "\u{9f}", "\u{fffe}", "\u{ffff}",
];

/// How many levels of `<if>` wrap the entry actions of a chart drawn with
/// deep actions: the bound (32 levels) that the XML reader, `validate` and
/// `resolve` accept, one more being refused.
pub const DEEP_ACTION_LEVELS: usize = 32;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Shape {
    Atomic,
    Final,
    Compound,
    Parallel,
}

/// An id pattern: indices into [`ID_PREFIXES`] and [`ID_SUFFIXES`].
pub type IdSpec = (usize, usize);

#[derive(Debug, Clone)]
pub struct TransitionSpec {
    pub event: Option<String>,
    pub guard: Option<String>,
    pub targets: Vec<Index>,
    pub internal: bool,
    pub delay: Option<String>,
    pub quorum: Option<u32>,
    pub actions: Vec<Action>,
    /// On a compound or parallel state, the row's event is the state's own
    /// done event, `done.state.<id>`.
    pub done: bool,
    /// How many of the state's children are written before the row, among
    /// none to all of them; the build places a row no earlier than the one
    /// written before it, as the XML writer and `resolve` do.
    pub place: Index,
}

#[derive(Debug, Clone)]
pub struct HistorySpec {
    pub kind: HistoryKind,
    pub id: IdSpec,
    /// The state its default row targets, among the states inside its
    /// parent that are not history states and then the other history
    /// states of the parent; no row when `None`.
    pub default: Option<Index>,
    /// Further targets of a deep history state's default, each kept only
    /// where the list stays a legal specification.
    pub more: Vec<Index>,
    /// The content of the default row.
    pub actions: Vec<Action>,
    /// Where it stands among its siblings.
    pub position: Index,
}

#[derive(Debug, Clone)]
pub struct StateSpec {
    pub shape: Shape,
    pub id: IdSpec,
    pub children: Vec<StateSpec>,
    /// The declared initial, among the proper descendants of the state
    /// (history states included); kept on a compound state only.
    pub initial: Option<Index>,
    /// Further declared initials, each kept only where the list stays a
    /// legal specification.
    pub initial_more: Vec<Index>,
    /// The content of the `<initial>` element, kept beside a declared
    /// initial only.
    pub initial_actions: Vec<Action>,
    /// The history children, none, one or two.
    pub history: Vec<HistorySpec>,
    pub transitions: Vec<TransitionSpec>,
    pub on_entry: Vec<Action>,
    pub on_exit: Vec<Action>,
    pub invokes: Vec<Invoke>,
    /// Data items of the state, left out of a final state.
    pub data: Vec<DataSpec>,
    /// Done data, kept on a final state only.
    pub donedata: Option<DoneData>,
}

#[derive(Debug, Clone)]
pub struct DataSpec {
    /// The id pattern, and a number from 0 to 2; an item whose id repeats an
    /// earlier one is left out when the chart is built.
    pub id: (usize, usize, u8),
    pub value: Option<DataValue>,
}

#[derive(Debug, Clone)]
pub struct ChartSpec {
    pub top: Vec<StateSpec>,
    pub name: Option<String>,
    /// The chart's initial among all states; the first state when `None`.
    pub initial: Option<Index>,
    /// Further initial states, each kept only where the list stays a legal
    /// specification.
    pub initial_more: Vec<Index>,
    /// An empty initial list, which means the first state.
    pub empty_initial: bool,
    pub data: Vec<DataSpec>,
    pub binding: Binding,
    /// `None` for "1.0".
    pub version: Option<String>,
    /// `None` for the SCXML namespace.
    pub xmlns: Option<String>,
    pub script: Option<String>,
    pub datamodel_language: Option<String>,
    /// Wrap the first state's entry actions in [`DEEP_ACTION_LEVELS`] levels
    /// of `<if>`.
    pub deep_actions: bool,
    /// Start every id with [`FOREIGN_ID_PREFIX`].
    pub foreign_ids: bool,
    /// Keep in the free text the characters XML 1.0 cannot hold, and inline
    /// content as drawn; otherwise the build leaves those characters out and
    /// makes inline content text that is well-formed element content.
    pub hostile_text: bool,
}

// ── Strategies ─────────────────────────────────────────────────────────────

/// The four characters XML counts as white space.
const XML_WHITE_SPACE: [char; 4] = [' ', '\t', '\n', '\r'];

/// Free text: a few pieces, mostly plain, with markup, white space, text
/// beyond ASCII, controls and noncharacters, and any character now and then.
pub fn arb_text() -> BoxedStrategy<String> {
    prop::collection::vec(
        prop_oneof![
            8 => prop::sample::select(PLAIN).prop_map(str::to_owned),
            3 => prop::sample::select(MARKUP).prop_map(str::to_owned),
            2 => prop::sample::select(WHITE).prop_map(str::to_owned),
            2 => prop::sample::select(WIDE).prop_map(str::to_owned),
            1 => prop::sample::select(CONTROL).prop_map(str::to_owned),
            1 => any::<char>().prop_map(String::from),
        ],
        0..5,
    )
    .prop_map(|pieces| pieces.concat())
    .boxed()
}

fn arb_event() -> impl Strategy<Value = String> {
    prop::collection::vec(prop::sample::select(DESCRIPTORS), 1..=3).prop_map(|d| d.join(" "))
}

/// A delay that parses: a standard one, whole seconds, days and hours, or
/// seconds with a fraction.
fn arb_delay() -> impl Strategy<Value = String> {
    prop_oneof![
        3 => prop::sample::select(DELAYS).prop_map(str::to_owned),
        1 => (0u32..=3600).prop_map(|n| format!("PT{n}S")),
        1 => (1u32..=30, 0u32..=23).prop_map(|(d, h)| format!("P{d}DT{h}H")),
        1 => (0u32..=59, 1u32..=999).prop_map(|(s, f)| format!("PT{s}.{f:03}S")),
    ]
}

/// A value of free text, or now and then an expression.
fn arb_pair() -> impl Strategy<Value = ValueOrExpr> {
    prop_oneof![
        3 => arb_text().prop_map(|t| ValueOrExpr::Value(t.into())),
        1 => arb_text().prop_map(|t| ValueOrExpr::Expr(t.into())),
    ]
}

/// The id of a send or an invocation, or the send id of a cancel: an NCName
/// as a value, or free text as an expression.
fn arb_id_pair() -> impl Strategy<Value = ValueOrExpr> {
    prop_oneof![
        3 => prop::sample::select(SEND_IDS).prop_map(|t| ValueOrExpr::Value(t.into())),
        1 => arb_text().prop_map(|t| ValueOrExpr::Expr(t.into())),
    ]
}

/// A send delay: a value that parses, or now and then an expression.
fn arb_delay_pair() -> impl Strategy<Value = ValueOrExpr> {
    prop_oneof![
        3 => arb_delay().prop_map(|d| ValueOrExpr::Value(d.into())),
        1 => arb_text().prop_map(|t| ValueOrExpr::Expr(t.into())),
    ]
}

/// Content: an expression or inline text.
fn arb_content() -> impl Strategy<Value = Content> {
    prop_oneof![
        arb_text().prop_map(|t| Content::Expr(t.into())),
        arb_text().prop_map(|t| Content::Inline(t.into())),
    ]
}

/// Zero to two params, each an expression or a location. The readers read a
/// param's name without the XML white space around it.
fn arb_params() -> impl Strategy<Value = Vec<Param>> {
    prop::collection::vec(
        (arb_text(), any::<bool>(), arb_text()).prop_map(|(name, location, value)| Param {
            name: name.trim_matches(XML_WHITE_SPACE).into(),
            value: if location {
                ParamValue::Location(value.into())
            } else {
                ParamValue::Expr(value.into())
            },
        }),
        0..3,
    )
}

/// What a send sends: an event with a name list and params, or content.
fn arb_message() -> impl Strategy<Value = SendMessage> {
    prop_oneof![
        4 => (arb_pair(), prop::collection::vec(prop::sample::select(NAMES), 0..2), arb_params()).prop_map(
            |(event, namelist, params)| SendMessage::Event {
                event,
                namelist: namelist.into_iter().map(Into::into).collect(),
                params,
            }
        ),
        1 => arb_content().prop_map(SendMessage::Content),
    ]
}

/// A condition that is not blank: a blank one gets a name in front.
fn non_blank(cond: String) -> String {
    if cond.chars().all(|c| matches!(c, ' ' | '\t' | '\n' | '\r')) {
        format!("c{cond}")
    } else {
        cond
    }
}

fn arb_id_spec() -> impl Strategy<Value = IdSpec> {
    (0..ID_PREFIXES.len(), 0..ID_SUFFIXES.len())
}

/// An action of any kind; `<if>` and `<foreach>` hold further actions, up to
/// three levels deep. An `<if>` is drawn as a table of branches, each an
/// optional condition and its actions: the first is the `<if>` (a blank or
/// no condition gets a name in front), a later one with a condition is an
/// `<elseif>` (likewise), and the first later one without opens the
/// `<else>`, which takes the actions of every branch after it.
pub fn arb_action() -> BoxedStrategy<Action> {
    let text = arb_text;
    let leaf = prop_oneof![
        1 => text().prop_map(|event| ActionKind::Raise {
            event: event.into()
        }),
        2 => prop::sample::select(RAISED).prop_map(|event| ActionKind::Raise {
            event: event.into()
        }),
        1 => (
            arb_message(),
            option::of(arb_pair()),
            option::weighted(0.25, arb_pair()),
            option::weighted(0.25, arb_id_pair()),
            option::of(arb_delay_pair()),
        )
            .prop_map(|(message, target, send_type, id, delay)| ActionKind::Send {
                message,
                target,
                send_type,
                id,
                delay,
            }),
        1 => (
            prop::sample::select(RAISED),
            option::weighted(0.1, arb_delay_pair())
        )
            .prop_map(|(event, delay)| ActionKind::Send {
                message: SendMessage::event(event),
                target: Some(ValueOrExpr::Value(INTERNAL.into())),
                send_type: None,
                id: None,
                delay,
            }),
        1 => (text(), arb_content()).prop_map(|(location, value)| ActionKind::Assign {
            location: location.into(),
            value,
        }),
        1 => (option::of(text()), option::of(text())).prop_map(|(label, expr)| ActionKind::Log {
            label: label.map(Into::into),
            expr: expr.map(Into::into),
        }),
        1 => arb_id_pair().prop_map(|sendid| ActionKind::Cancel { sendid }),
        1 => text().prop_map(|content| ActionKind::Script {
            content: content.into()
        }),
        // The readers read a custom action's name and parameter names
        // without the XML white space around them.
        1 => (text(), prop::collection::vec((text(), text()), 0..3)).prop_map(|(name, params)| {
            ActionKind::Custom {
                name: name.trim_matches(XML_WHITE_SPACE).into(),
                params: params
                    .into_iter()
                    .map(|(k, v)| (k.trim_matches(XML_WHITE_SPACE).into(), v.into()))
                    .collect(),
            }
        }),
    ]
    .prop_map(|kind| Action { kind });
    leaf.prop_recursive(3, 12, 3, |inner| {
        prop_oneof![
            prop::collection::vec(
                (
                    option::of(arb_text()),
                    prop::collection::vec(inner.clone(), 0..3)
                ),
                1..4,
            )
            .prop_map(|table| {
                let mut rows = table.into_iter();
                let (cond, actions) = rows.next().unwrap_or_default();
                let mut else_ifs = Vec::new();
                let mut else_actions: Option<Vec<Action>> = None;
                for (guard, list) in rows {
                    match (&mut else_actions, guard) {
                        (Some(rest), _) => rest.extend(list),
                        (None, Some(cond)) => else_ifs.push(ElseIf {
                            cond: non_blank(cond).into(),
                            actions: list,
                        }),
                        (None, None) => else_actions = Some(list),
                    }
                }
                Action {
                    kind: ActionKind::If {
                        cond: non_blank(cond.unwrap_or_default()).into(),
                        actions,
                        else_ifs,
                        else_actions,
                    },
                }
            }),
            (
                arb_text(),
                arb_text(),
                option::of(arb_text()),
                prop::collection::vec(inner, 0..3),
            )
                .prop_map(|(array, item, index, actions)| Action {
                    kind: ActionKind::Foreach {
                        array: array.into(),
                        item: item.into(),
                        index: index.map(Into::into),
                        actions,
                    },
                }),
        ]
    })
    .boxed()
}

/// A list of actions, empty more often than not.
fn arb_actions() -> impl Strategy<Value = Vec<Action>> {
    prop_oneof![
        3 => Just(Vec::new()),
        2 => prop::collection::vec(arb_action(), 1..=3),
    ]
}

/// An action of `<finalize>`, which raises and sends nothing: an assign, a
/// log or a script.
fn arb_finalize_action() -> impl Strategy<Value = Action> {
    prop_oneof![
        (arb_text(), arb_content()).prop_map(|(location, value)| ActionKind::Assign {
            location: location.into(),
            value,
        }),
        (option::of(arb_text()), option::of(arb_text())).prop_map(|(label, expr)| {
            ActionKind::Log {
                label: label.map(Into::into),
                expr: expr.map(Into::into),
            }
        }),
        arb_text().prop_map(|content| ActionKind::Script {
            content: content.into()
        }),
    ]
    .prop_map(|kind| Action { kind })
}

pub fn arb_transition() -> impl Strategy<Value = TransitionSpec> {
    (
        option::weighted(0.9, arb_event()),
        option::weighted(0.4, arb_text()),
        prop::collection::vec(any::<Index>(), 0..=3),
        prop::bool::weighted(0.2),
        option::weighted(0.15, arb_delay()),
        option::weighted(0.1, prop_oneof![4 => 1u32..=5, 1 => Just(u32::MAX)]),
        prop_oneof![3 => Just(Vec::new()), 1 => prop::collection::vec(arb_action(), 1..=2)],
        prop::bool::weighted(0.1),
        any::<Index>(),
    )
        .prop_map(
            |(event, guard, targets, internal, delay, quorum, actions, done, place)| {
                TransitionSpec {
                    event,
                    guard,
                    targets,
                    internal,
                    delay,
                    quorum,
                    actions,
                    done,
                    place,
                }
            },
        )
}

fn arb_history() -> impl Strategy<Value = HistorySpec> {
    (
        prop_oneof![Just(HistoryKind::Shallow), Just(HistoryKind::Deep)],
        arb_id_spec(),
        option::weighted(0.75, any::<Index>()),
        prop_oneof![3 => Just(Vec::new()), 1 => prop::collection::vec(any::<Index>(), 1..=2)],
        arb_actions(),
        any::<Index>(),
    )
        .prop_map(|(kind, id, default, more, actions, position)| HistorySpec {
            kind,
            id,
            default,
            more,
            actions,
            position,
        })
}

/// An invocation with every arm of its fields: an id, a type and a source of
/// a value or an expression, or content as its source; params or a name
/// list; autoforward; and finalize actions.
pub fn arb_invoke() -> impl Strategy<Value = Invoke> {
    (
        option::of(arb_id_pair()),
        option::of(arb_pair()),
        option::of(prop_oneof![
            3 => arb_pair().prop_map(InvokeSource::Src),
            1 => arb_content().prop_map(InvokeSource::Content),
        ]),
        prop_oneof![
            3 => arb_params().prop_map(InvokeData::Params),
            1 => prop::collection::vec(prop::sample::select(NAMES), 1..3)
                .prop_map(|names| InvokeData::Namelist(names.into_iter().map(Into::into).collect())),
        ],
        prop::bool::weighted(0.2),
        prop_oneof![
            3 => Just(Vec::new()),
            1 => prop::collection::vec(arb_finalize_action(), 1..3),
        ],
    )
        .prop_map(
            |(invoke_type, id, source, data, autoforward, finalize)| Invoke {
                id,
                invoke_type,
                source,
                autoforward,
                data,
                finalize,
            },
        )
}

/// Done data: params, or content.
fn arb_donedata() -> impl Strategy<Value = DoneData> {
    prop_oneof![
        arb_params().prop_map(DoneData::Params),
        arb_content().prop_map(DoneData::Content),
    ]
}

/// Data items: none more often than not.
fn arb_data_list() -> impl Strategy<Value = Vec<DataSpec>> {
    prop_oneof![
        3 => Just(Vec::new()),
        1 => prop::collection::vec(arb_data(), 1..3),
    ]
}

/// A tree of state specs, at most four levels deep.
pub fn arb_state_spec() -> impl Strategy<Value = StateSpec> {
    let leaf = (
        prop_oneof![3 => Just(Shape::Atomic), 1 => Just(Shape::Final)],
        arb_id_spec(),
        prop::collection::vec(arb_transition(), 0..3),
        arb_actions(),
        arb_actions(),
        option::weighted(0.1, any::<Index>()),
        prop::collection::vec(arb_invoke(), 0..2),
        arb_data_list(),
        option::weighted(0.3, arb_donedata()),
    )
        .prop_map(
            |(shape, id, transitions, on_entry, on_exit, initial, invokes, data, donedata)| {
                StateSpec {
                    shape,
                    id,
                    children: Vec::new(),
                    initial,
                    initial_more: Vec::new(),
                    initial_actions: Vec::new(),
                    history: Vec::new(),
                    transitions,
                    on_entry,
                    on_exit,
                    invokes,
                    data,
                    donedata,
                }
            },
        );
    leaf.prop_recursive(3, 24, 4, |inner| {
        (
            prop_oneof![2 => Just(Shape::Compound), 1 => Just(Shape::Parallel)],
            arb_id_spec(),
            prop::collection::vec(inner, 1..4),
            option::weighted(0.5, any::<Index>()),
            prop_oneof![3 => Just(Vec::new()), 1 => prop::collection::vec(any::<Index>(), 1..=2)],
            arb_actions(),
            prop_oneof![
                13 => Just(Vec::new()),
                5 => prop::collection::vec(arb_history(), 1),
                2 => prop::collection::vec(arb_history(), 2),
            ],
            prop::collection::vec(arb_transition(), 0..3),
            arb_actions(),
            arb_actions(),
            prop::collection::vec(arb_invoke(), 0..2),
            arb_data_list(),
        )
            .prop_map(
                |(
                    shape,
                    id,
                    children,
                    initial,
                    initial_more,
                    initial_actions,
                    history,
                    transitions,
                    on_entry,
                    on_exit,
                    invokes,
                    data,
                )| {
                    StateSpec {
                        shape,
                        id,
                        children,
                        initial,
                        initial_more,
                        initial_actions,
                        history,
                        transitions,
                        on_entry,
                        on_exit,
                        invokes,
                        data,
                        donedata: None,
                    }
                },
            )
    })
}

fn arb_data() -> impl Strategy<Value = DataSpec> {
    (
        (0..ID_PREFIXES.len(), 0..ID_SUFFIXES.len(), 0u8..3),
        prop_oneof![
            1 => Just(None),
            4 => arb_text().prop_map(|t| Some(DataValue::Expr(t.into()))),
            1 => arb_text().prop_map(|t| Some(DataValue::Src(t.into()))),
            1 => arb_text().prop_map(|t| Some(DataValue::Content(t.into()))),
        ],
    )
        .prop_map(|(id, value)| DataSpec { id, value })
}

pub fn arb_chart_spec() -> impl Strategy<Value = ChartSpec> {
    (
        (
            prop::collection::vec(arb_state_spec(), 1..4),
            option::of(arb_text()),
            option::weighted(0.5, any::<Index>()),
            prop_oneof![4 => Just(Vec::new()), 1 => prop::collection::vec(any::<Index>(), 1..=2)],
            prop::bool::weighted(0.05),
        ),
        (
            prop_oneof![3 => Just(Vec::new()), 1 => prop::collection::vec(arb_data(), 1..4)],
            prop_oneof![3 => Just(Binding::Early), 1 => Just(Binding::Late)],
            option::weighted(0.1, arb_text()),
            option::weighted(0.05, arb_text()),
            option::weighted(0.1, arb_text()),
            option::weighted(
                0.1,
                prop_oneof![
                    3 => prop::sample::select(LANGUAGES).prop_map(str::to_owned),
                    1 => arb_text(),
                ],
            ),
            prop::bool::weighted(0.03),
            prop::bool::weighted(0.05),
            prop::bool::weighted(0.25),
        ),
    )
        .prop_map(
            |(
                (top, name, initial, initial_more, empty_initial),
                (
                    data,
                    binding,
                    version,
                    xmlns,
                    script,
                    datamodel_language,
                    deep_actions,
                    foreign_ids,
                    hostile_text,
                ),
            )| {
                ChartSpec {
                    top,
                    name,
                    initial,
                    initial_more,
                    empty_initial,
                    data,
                    binding,
                    version,
                    xmlns,
                    script,
                    datamodel_language,
                    deep_actions,
                    foreign_ids,
                    hostile_text,
                }
            },
        )
}

/// A valid hierarchical chart: the description built by the rule above and
/// filtered through `validate`.
pub fn arb_chart() -> impl Strategy<Value = Statechart> {
    arb_chart_spec()
        .prop_map(|spec| build(&spec))
        .prop_filter("the generated chart passes validate", |chart| {
            scxml::validate(chart).is_ok()
        })
}

// ── Building a chart from its description ──────────────────────────────────

/// A state of the chart being built, with its id assigned.
struct Node<'a> {
    id: String,
    kind: StateKind,
    spec: Option<&'a StateSpec>,
    history: Option<&'a HistorySpec>,
    children: Vec<Node<'a>>,
}

/// The id counter of the chart being built.
struct Ids {
    counter: usize,
    foreign: bool,
}

impl Ids {
    fn next(&mut self, (prefix, suffix): IdSpec) -> String {
        let id = format!(
            "{}{}{}{}",
            if self.foreign { FOREIGN_ID_PREFIX } else { "" },
            ID_PREFIXES[prefix],
            self.counter,
            ID_SUFFIXES[suffix]
        );
        self.counter += 1;
        id
    }
}

fn place<'a>(spec: &'a StateSpec, in_parallel: bool, top: bool, ids: &mut Ids) -> Node<'a> {
    let id = ids.next(spec.id);
    let mut shape = spec.shape;
    if shape == Shape::Final && (in_parallel || top) {
        shape = Shape::Atomic;
    }
    if shape == Shape::Parallel && spec.children.is_empty() {
        shape = Shape::Compound;
    }
    match shape {
        Shape::Atomic | Shape::Final => Node {
            id,
            kind: if shape == Shape::Final {
                StateKind::Final
            } else {
                StateKind::Atomic
            },
            spec: Some(spec),
            history: None,
            children: Vec::new(),
        },
        Shape::Compound | Shape::Parallel => {
            let parallel = shape == Shape::Parallel;
            let mut children: Vec<Node<'a>> = spec
                .children
                .iter()
                .map(|c| place(c, parallel, false, ids))
                .collect();
            for h in &spec.history {
                let node = Node {
                    id: ids.next(h.id),
                    kind: StateKind::History(h.kind),
                    spec: None,
                    history: Some(h),
                    children: Vec::new(),
                };
                let at = h.position.index(children.len() + 1);
                children.insert(at, node);
            }
            Node {
                id,
                kind: if parallel {
                    StateKind::Parallel
                } else {
                    StateKind::Compound
                },
                spec: Some(spec),
                history: None,
                children,
            }
        }
    }
}

/// The ids of `node` and its descendants, in document order; history states
/// left out when `history` is false.
fn collect_ids(node: &Node<'_>, history: bool, out: &mut Vec<String>) {
    if history || !matches!(node.kind, StateKind::History(_)) {
        out.push(node.id.clone());
    }
    for c in &node.children {
        collect_ids(c, history, out);
    }
}

fn descendants(node: &Node<'_>, history: bool) -> Vec<String> {
    let mut out = Vec::new();
    for c in &node.children {
        collect_ids(c, history, &mut out);
    }
    out
}

/// Where each state of the chart being built stands: its parent and its
/// kind, and the targets of each history state's default.
struct Tree {
    parent: HashMap<String, Option<String>>,
    kind: HashMap<String, StateKind>,
    /// The targets of each history state's default row, `None` for a
    /// history state that writes no row.
    defaults: HashMap<String, Option<Vec<String>>>,
}

impl Tree {
    /// The placed top-level states, and the trailing final state `last`.
    fn new(top: &[Node<'_>], last: &str) -> Self {
        let mut tree = Tree {
            parent: HashMap::new(),
            kind: HashMap::new(),
            defaults: HashMap::new(),
        };
        let mut stack: Vec<(&Node<'_>, Option<&str>)> = top.iter().map(|n| (n, None)).collect();
        while let Some((node, parent)) = stack.pop() {
            tree.parent
                .insert(node.id.clone(), parent.map(str::to_owned));
            tree.kind.insert(node.id.clone(), node.kind);
            stack.extend(node.children.iter().map(|c| (c, Some(node.id.as_str()))));
        }
        tree.parent.insert(last.to_owned(), None);
        tree.kind.insert(last.to_owned(), StateKind::Final);
        // The defaults, once every state stands where it does: a shallow
        // history state's among the children of its parent that are not
        // history states, a deep one's among every such state inside it, and
        // either's among the other history states of the parent. They are
        // drawn in document order, so a default that would name a history
        // state whose default already leads back to it is drawn among the
        // states that are not history states instead.
        let mut stack: Vec<&Node<'_>> = top.iter().collect();
        while let Some(node) = stack.pop() {
            let inside = descendants(node, false);
            let own: Vec<String> = node
                .children
                .iter()
                .filter(|c| !matches!(c.kind, StateKind::History(_)))
                .map(|c| c.id.clone())
                .collect();
            for child in &node.children {
                if let Some(h) = child.history {
                    let pool = if h.kind == HistoryKind::Shallow {
                        &own
                    } else {
                        &inside
                    };
                    let others: Vec<String> = node
                        .children
                        .iter()
                        .filter(|c| c.history.is_some() && c.id != child.id)
                        .map(|c| c.id.clone())
                        .collect();
                    let default = tree.history_default(&child.id, h, pool, &others);
                    tree.defaults.insert(child.id.clone(), default);
                }
            }
            stack.extend(node.children.iter());
        }
        tree
    }

    /// The targets of the default row of the history state `id`, drawn from
    /// `inside_parent` and then `others`, the other history states of its
    /// parent; `None` when it writes no row. A drawn history state is the
    /// one target, unless its default, followed through the history states
    /// it names, leads back to `id`: the default is then drawn from
    /// `inside_parent` alone.
    fn history_default(
        &self,
        id: &str,
        h: &HistorySpec,
        inside_parent: &[String],
        others: &[String],
    ) -> Option<Vec<String>> {
        let ix = h.default?;
        let at = ix.index(inside_parent.len() + others.len());
        if let Some(other) = at
            .checked_sub(inside_parent.len())
            .and_then(|i| others.get(i))
            && !self.chain_of_defaults(other).contains(&id)
        {
            return Some(vec![other.clone()]);
        }
        let first = &inside_parent[ix.index(inside_parent.len())];
        let more: &[Index] = if h.kind == HistoryKind::Deep {
            &h.more
        } else {
            &[]
        };
        Some(self.specification(first, more, inside_parent, false))
    }

    /// The history state `id` and the history states its default names in
    /// turn, each a default of one history state, as far as they are drawn,
    /// each once.
    fn chain_of_defaults<'a>(&'a self, id: &'a str) -> Vec<&'a str> {
        let mut chain = vec![id];
        let mut at = id;
        while let Some(Some(targets)) = self.defaults.get(at)
            && let [next] = targets.as_slice()
            && self.is_history(next)
            && !chain.contains(&next.as_str())
        {
            chain.push(next.as_str());
            at = next.as_str();
        }
        chain
    }

    /// The default of the history state `id` that its entry takes with
    /// nothing recorded: its own, or, when it names a history state, that
    /// state's in turn. `None` when the last history state of the chain
    /// writes no row and takes its parent's default entry.
    fn effective_default(&self, id: &str) -> Option<&Vec<String>> {
        let last = *self.chain_of_defaults(id).last()?;
        self.defaults.get(last)?.as_ref()
    }

    /// Whether the history state `b` can stand beside the history state `a`
    /// in the targets of a row: they share a parent and a kind, so that a
    /// run records the same states for both whenever it records either, and
    /// their defaults, each followed through the history states it names,
    /// can be entered together: neither ends without one, or each target of
    /// one equals or can stand beside each target of the other.
    fn histories_together(&self, a: &str, b: &str) -> bool {
        if a == b || !self.is_history(a) || !self.is_history(b) {
            return false;
        }
        let Some(Some(parent)) = self.parent.get(a) else {
            return false;
        };
        if self.parent.get(b) != self.parent.get(a)
            || (self.kind.get(a) != self.kind.get(b) && self.nonatomic_child(parent))
        {
            return false;
        }
        match (self.effective_default(a), self.effective_default(b)) {
            (None, None) => true,
            (Some(x), Some(y)) => x
                .iter()
                .all(|s| y.iter().all(|t| s == t || self.compatible(s, t))),
            _ => false,
        }
    }

    /// The children of `id` that are not history states.
    fn resting(&self, id: &str) -> Vec<&str> {
        self.parent
            .iter()
            .filter(|(c, p)| p.as_deref() == Some(id) && !self.is_history(c))
            .map(|(c, _)| c.as_str())
            .collect()
    }

    /// Whether a child of `id` that is not a history state has children of
    /// its own that are not.
    fn nonatomic_child(&self, id: &str) -> bool {
        self.resting(id).iter().any(|c| !self.resting(c).is_empty())
    }

    /// Whether the deep history state `h` can stand beside the state `w`:
    /// `w` is atomic, lies inside `h`'s parent below no compound state of
    /// two or more children from the parent down, so that every record
    /// holds it, and each target of `h`'s default equals or can stand beside
    /// it.
    fn history_beside(&self, h: &str, w: &str) -> bool {
        if self.kind.get(h) != Some(&StateKind::History(HistoryKind::Deep))
            || self.is_history(w)
            || !self.resting(w).is_empty()
        {
            return false;
        }
        let Some(Some(parent)) = self.parent.get(h) else {
            return false;
        };
        let up = self.chain(w);
        let Some(at) = up.iter().position(|x| x == parent) else {
            return false;
        };
        let no_fork = up[1..=at]
            .iter()
            .all(|x| self.kind.get(*x) != Some(&StateKind::Compound) || self.resting(x).len() == 1);
        no_fork
            && self
                .effective_default(h)
                .is_some_and(|d| d.iter().all(|t| t == w || self.compatible(t, w)))
    }

    /// The state and its ancestors, nearest first.
    fn chain<'a>(&'a self, id: &'a str) -> Vec<&'a str> {
        let mut out = vec![id];
        let mut at = id;
        while let Some(Some(parent)) = self.parent.get(at) {
            out.push(parent.as_str());
            at = parent.as_str();
        }
        out
    }

    fn is_history(&self, id: &str) -> bool {
        matches!(self.kind.get(id), Some(StateKind::History(_)))
    }

    /// Whether `b` can stand beside `a` in a legal state specification:
    /// neither is a history state, neither is the other or its ancestor, and
    /// their nearest common ancestor is a parallel state, so that each
    /// compound state on the way to either holds one of them at most.
    fn compatible(&self, a: &str, b: &str) -> bool {
        if a == b || self.is_history(a) || self.is_history(b) {
            return false;
        }
        let up_a = self.chain(a);
        let up_b = self.chain(b);
        if up_a.contains(&b) || up_b.contains(&a) {
            return false;
        }
        up_b.iter()
            .skip(1)
            .find(|x| up_a.contains(*x))
            .is_some_and(|x| self.kind.get(*x) == Some(&StateKind::Parallel))
    }

    /// A list of states that is a legal specification: `first`, then each
    /// of `more` drawn among the states of `pool` that can stand beside
    /// every state kept so far, and left out when none can. With
    /// `histories`, a history state stands beside history states as
    /// [`Tree::histories_together`] says, and beside states as
    /// [`Tree::history_beside`] says.
    fn specification(
        &self,
        first: &str,
        more: &[Index],
        pool: &[String],
        histories: bool,
    ) -> Vec<String> {
        let mut kept = vec![first.to_owned()];
        for ix in more {
            let candidates: Vec<&String> = pool
                .iter()
                .filter(|c| {
                    kept.iter().all(|k| {
                        self.compatible(k, c)
                            || (histories
                                && (self.histories_together(k, c)
                                    || self.history_beside(k, c)
                                    || self.history_beside(c, k)))
                    })
                })
                .collect();
            if !candidates.is_empty() {
                kept.push(candidates[ix.index(candidates.len())].clone());
            }
        }
        kept
    }
}

/// The delay of a guardless row as the conflict rule of `validate` compares
/// it: by interval when it has a fixed length, else by value.
#[derive(Clone, PartialEq, Eq, Hash)]
enum DelayKey {
    None,
    Interval(std::time::Duration),
    Value(IsoDuration),
}

fn delay_key(delay: Option<&str>) -> Option<DelayKey> {
    match delay {
        None => Some(DelayKey::None),
        Some(text) => {
            let delay = IsoDuration::parse(text).ok()?;
            Some(match delay.fixed() {
                Ok(interval) => DelayKey::Interval(interval),
                Err(_) => DelayKey::Value(delay),
            })
        }
    }
}

fn generated_rows(
    node: &Node<'_>,
    ids: &[String],
    descendants: &[String],
    tree: &Tree,
) -> Vec<Transition> {
    let Some(spec) = node.spec else {
        return Vec::new();
    };
    let composite = matches!(node.kind, StateKind::Compound | StateKind::Parallel);
    let mut rows = Vec::new();
    let mut guardless: HashSet<(Option<EventDescriptor>, DelayKey)> = HashSet::new();
    for t in &spec.transitions {
        let own_done = format!("done.state.{}", node.id);
        let event = if t.done && composite {
            Some(own_done.as_str())
        } else {
            t.event.as_deref()
        };
        let delay = t.delay.as_deref();
        if t.guard.is_none()
            && let Some(delay) = delay_key(delay)
        {
            let descriptors: Vec<Option<EventDescriptor>> = match event {
                None => vec![None],
                Some(event) => EventDescriptor::parse_list(event)
                    .map(|list| list.into_iter().map(Some).collect())
                    .unwrap_or_default(),
            };
            let keys: Vec<(Option<EventDescriptor>, DelayKey)> = descriptors
                .into_iter()
                .map(|d| (d, delay.clone()))
                .collect();
            if keys.iter().any(|key| guardless.contains(key)) {
                continue;
            }
            guardless.extend(keys);
        }
        let internal = t.internal && (t.targets.is_empty() || !descendants.is_empty());
        let pool = if internal { descendants } else { ids };
        let targets = match t.targets.split_first() {
            None => Vec::new(),
            Some((first, more)) => {
                tree.specification(&pool[first.index(pool.len())], more, pool, true)
            }
        };
        rows.push(Transition {
            event: event.map(Into::into),
            guard: t.guard.as_deref().map(Into::into),
            targets: targets.into_iter().map(Into::into).collect(),
            transition_type: if internal {
                TransitionType::Internal
            } else {
                TransitionType::External
            },
            actions: t.actions.clone(),
            delay: delay.map(Into::into),
            quorum: t.quorum,
            extensions: Vec::new(),
            children_before: u32::try_from(t.place.index(node.children.len() + 1))
                .unwrap_or(u32::MAX),
        });
    }
    rows
}

fn build_history(node: &Node<'_>, h: &HistorySpec, tree: &Tree) -> State {
    let mut state = State::history(node.id.as_str(), h.kind);
    if let Some(Some(targets)) = tree.defaults.get(&node.id) {
        state.transitions.push(Transition {
            event: None,
            guard: None,
            targets: targets.iter().map(|t| t.as_str().into()).collect(),
            transition_type: TransitionType::External,
            actions: h.actions.clone(),
            delay: None,
            quorum: None,
            extensions: Vec::new(),
            children_before: 0,
        });
    }
    state
}

fn build_state(node: &Node<'_>, ids: &[String], tree: &Tree, extra_rows: Vec<Transition>) -> State {
    let inside = descendants(node, false);
    let mut children = Vec::with_capacity(node.children.len());
    for child in &node.children {
        children.push(match child.history {
            Some(h) => build_history(child, h, tree),
            None => build_state(child, ids, tree, Vec::new()),
        });
    }
    let Some(spec) = node.spec else {
        unreachable!("a state that is not a history state has a spec");
    };

    let all_inside = descendants(node, true);
    let initial: Vec<String> = match spec.initial {
        Some(ix) if node.kind == StateKind::Compound => {
            let first = &all_inside[ix.index(all_inside.len())];
            tree.specification(first, &spec.initial_more, &inside, false)
        }
        _ => Vec::new(),
    };

    let mut transitions = Vec::new();
    if node.kind != StateKind::Final {
        transitions = generated_rows(node, ids, &all_inside, tree);
    }
    transitions.extend(extra_rows);
    if node.kind == StateKind::Compound {
        let default = initial.first().cloned().or_else(|| {
            node.children
                .iter()
                .find(|c| !matches!(c.kind, StateKind::History(_)))
                .map(|c| c.id.clone())
        });
        for child in &node.children {
            if Some(&child.id) != default.as_ref() {
                transitions.push(Transition::new(
                    format!("to.{}", child.id),
                    child.id.as_str(),
                ));
            }
        }
    }

    // Each row stands no earlier than the one written before it and at most
    // after the last child, the place the XML writer writes it at, so the
    // chart reads back equal.
    let slots = u32::try_from(children.len()).unwrap_or(u32::MAX);
    let mut reach = 0;
    for t in &mut transitions {
        reach = reach.max(t.children_before).min(slots);
        t.children_before = reach;
    }

    let final_state = node.kind == StateKind::Final;
    State {
        id: node.id.as_str().into(),
        kind: node.kind,
        transitions,
        on_entry: spec.on_entry.clone(),
        on_exit: spec.on_exit.clone(),
        children,
        initial_actions: if initial.is_empty() {
            Vec::new()
        } else {
            spec.initial_actions.clone()
        },
        initial: initial.into_iter().map(Into::into).collect(),
        invokes: if final_state {
            Vec::new()
        } else {
            spec.invokes.clone()
        },
        datamodel: DataModel {
            items: if final_state {
                Vec::new()
            } else {
                spec.data.iter().map(|d| data_item(d, false)).collect()
            },
        },
        donedata: match &spec.donedata {
            Some(done) if final_state => done.clone(),
            _ => DoneData::default(),
        },
        extensions: Vec::new(),
    }
}

/// The data item a description stands for.
fn data_item(d: &DataSpec, foreign: bool) -> DataItem {
    DataItem {
        id: format!(
            "{}{}{}{}",
            if foreign { FOREIGN_ID_PREFIX } else { "" },
            ID_PREFIXES[d.id.0],
            d.id.2,
            ID_SUFFIXES[d.id.1]
        )
        .into(),
        value: d.value.clone(),
    }
}

/// Leave out each invocation id, written as a value, that an earlier
/// invocation of the chart wrote, in document order: `validate` refuses an
/// invocation id declared twice.
fn drop_repeated_invoke_ids(states: &mut [State], seen: &mut HashSet<String>) {
    for state in states {
        for invoke in &mut state.invokes {
            let repeated = matches!(
                &invoke.id,
                Some(ValueOrExpr::Value(id)) if !seen.insert(id.to_string())
            );
            if repeated {
                invoke.id = None;
            }
        }
        drop_repeated_invoke_ids(&mut state.children, seen);
    }
}

/// Leave out each send id, written as a value, that an earlier send of the
/// chart wrote: `validate` refuses a send id declared twice.
fn drop_repeated_send_ids(states: &mut [State], seen: &mut HashSet<String>) {
    fn in_list(list: &mut [Action], seen: &mut HashSet<String>) {
        for action in list {
            match &mut action.kind {
                ActionKind::Send { id, .. } => {
                    if matches!(id, Some(ValueOrExpr::Value(v)) if !seen.insert(v.to_string())) {
                        *id = None;
                    }
                }
                ActionKind::If {
                    actions,
                    else_ifs,
                    else_actions,
                    ..
                } => {
                    in_list(actions, seen);
                    for branch in else_ifs.iter_mut() {
                        in_list(&mut branch.actions, seen);
                    }
                    if let Some(list) = else_actions {
                        in_list(list, seen);
                    }
                }
                ActionKind::Foreach { actions, .. } => in_list(actions, seen),
                _ => {}
            }
        }
    }
    for state in states {
        in_list(&mut state.on_entry, seen);
        in_list(&mut state.initial_actions, seen);
        in_list(&mut state.on_exit, seen);
        for t in &mut state.transitions {
            in_list(&mut t.actions, seen);
        }
        for invoke in &mut state.invokes {
            in_list(&mut invoke.finalize, seen);
        }
        drop_repeated_send_ids(&mut state.children, seen);
    }
}

/// Leave out each data item of a state whose id an earlier item of the chart
/// declared, the chart's own first: `validate` refuses a data id declared
/// twice.
fn drop_repeated_data_ids(states: &mut [State], seen: &mut HashSet<String>) {
    for state in states {
        state
            .datamodel
            .items
            .retain(|item| seen.insert(item.id.to_string()));
        drop_repeated_data_ids(&mut state.children, seen);
    }
}

/// `actions` wrapped in `levels` levels of an `<if>` with no other branch.
pub fn nest_in_ifs(actions: Vec<Action>, levels: usize) -> Vec<Action> {
    let mut actions = actions;
    for _ in 0..levels {
        actions = vec![Action {
            kind: ActionKind::If {
                cond: "c".into(),
                actions,
                else_ifs: Vec::new(),
                else_actions: None,
            },
        }];
    }
    actions
}

/// Build the chart a description stands for.
pub fn build(spec: &ChartSpec) -> Statechart {
    let mut counter = Ids {
        counter: 0,
        foreign: spec.foreign_ids,
    };
    let top: Vec<Node<'_>> = spec
        .top
        .iter()
        .map(|s| place(s, false, true, &mut counter))
        .collect();
    let last = counter.next((0, 0));

    let mut ids = Vec::new();
    for node in &top {
        collect_ids(node, true, &mut ids);
    }
    ids.push(last.clone());
    let tree = Tree::new(&top, &last);

    let mut states = Vec::with_capacity(top.len() + 1);
    for (i, node) in top.iter().enumerate() {
        let next = top
            .get(i + 1)
            .map(|n| n.id.as_str())
            .unwrap_or(last.as_str());
        let mut rows = vec![Transition::new("next", next)];
        if i + 1 == top.len() {
            rows.push(Transition::new("restart", top[0].id.as_str()));
        }
        states.push(build_state(node, &ids, &tree, rows));
    }
    states.push(State::final_state(last.as_str()));
    drop_repeated_invoke_ids(&mut states, &mut HashSet::new());
    drop_repeated_send_ids(&mut states, &mut HashSet::new());
    if spec.deep_actions {
        let first = &mut states[0];
        let entry = std::mem::take(&mut first.on_entry);
        let entry = if entry.is_empty() {
            vec![Action::raise("deep")]
        } else {
            entry
        };
        first.on_entry = nest_in_ifs(entry, DEEP_ACTION_LEVELS);
    }

    let initial: Vec<String> = if spec.empty_initial {
        Vec::new()
    } else {
        match spec.initial {
            Some(ix) => {
                let first = &ids[ix.index(ids.len())];
                let pool: Vec<String> = ids
                    .iter()
                    .filter(|id| !tree.is_history(id))
                    .cloned()
                    .collect();
                tree.specification(first, &spec.initial_more, &pool, false)
            }
            None => vec![top[0].id.clone()],
        }
    };
    let mut chart = Statechart::new(top[0].id.as_str(), states).with_initial(initial);
    // The readers read the chart's name without the XML white space around it.
    chart.name = spec
        .name
        .as_deref()
        .map(|name| name.trim_matches(XML_WHITE_SPACE).into());
    // validate refuses a data id declared twice in the chart: the first item
    // of an id is kept, the chart's own before the states'.
    let mut seen = HashSet::new();
    chart.datamodel = DataModel {
        items: spec
            .data
            .iter()
            .map(|d| data_item(d, spec.foreign_ids))
            .filter(|item| seen.insert(item.id.to_string()))
            .collect(),
    };
    drop_repeated_data_ids(&mut chart.states, &mut seen);
    chart.binding = spec.binding;
    if let Some(version) = &spec.version {
        chart.version = version.as_str().into();
    }
    if let Some(xmlns) = &spec.xmlns {
        chart.xmlns = xmlns.as_str().into();
    }
    chart.script = spec.script.as_deref().map(Into::into);
    chart.datamodel_language = spec.datamodel_language.as_deref().map(Into::into);
    if !spec.hostile_text {
        plain_text(&mut chart);
    }
    chart
}

/// A character XML 1.0 cannot hold, as text or as a reference.
pub fn outside_xml(c: char) -> bool {
    matches!(c, '\u{0}'..='\u{8}' | '\u{b}' | '\u{c}' | '\u{e}'..='\u{1f}' | '\u{fffe}' | '\u{ffff}')
}

/// The free text of a chart without the characters XML cannot hold, and its
/// inline content as text that is well-formed element content: markup
/// escaped, and a name in front of text that is white space alone.
fn plain_text(chart: &mut Statechart) {
    fn clean(s: &mut CompactString) {
        if s.chars().any(outside_xml) {
            *s = s
                .chars()
                .filter(|c| !outside_xml(*c))
                .collect::<String>()
                .into();
        }
    }
    fn inline(s: &mut CompactString) {
        clean(s);
        let escaped: String = s
            .chars()
            .map(|c| match c {
                '&' => "&amp;".to_owned(),
                '<' => "&lt;".to_owned(),
                '>' => "&gt;".to_owned(),
                c => c.to_string(),
            })
            .collect();
        *s = if escaped
            .chars()
            .all(|c| matches!(c, ' ' | '\t' | '\n' | '\r'))
        {
            format!("x{escaped}").into()
        } else {
            escaped.into()
        };
    }
    fn pair(p: &mut ValueOrExpr) {
        match p {
            ValueOrExpr::Value(v) | ValueOrExpr::Expr(v) => clean(v),
        }
    }
    fn content(c: &mut Content) {
        match c {
            Content::Expr(v) => clean(v),
            Content::Inline(v) => inline(v),
        }
    }
    // A name the readers read trimmed: removing the characters XML cannot
    // hold may leave XML white space at its ends, which the drawn name had
    // inside.
    fn name(s: &mut CompactString) {
        clean(s);
        if s.starts_with(XML_WHITE_SPACE) || s.ends_with(XML_WHITE_SPACE) {
            *s = s.trim_matches(XML_WHITE_SPACE).into();
        }
    }
    fn params(list: &mut [Param]) {
        for p in list {
            name(&mut p.name);
            match &mut p.value {
                ParamValue::Expr(v) | ParamValue::Location(v) => clean(v),
            }
        }
    }
    fn data(model: &mut DataModel) {
        for item in &mut model.items {
            match &mut item.value {
                Some(DataValue::Expr(v) | DataValue::Src(v)) => clean(v),
                Some(DataValue::Content(v)) => inline(v),
                None => {}
            }
        }
    }
    fn actions(list: &mut [Action]) {
        for action in list {
            match &mut action.kind {
                ActionKind::Raise { event } => clean(event),
                ActionKind::Send {
                    message,
                    target,
                    send_type,
                    id,
                    delay,
                } => {
                    match message {
                        SendMessage::Event {
                            event, params: p, ..
                        } => {
                            pair(event);
                            params(p);
                        }
                        SendMessage::Content(c) => content(c),
                    }
                    for p in [target, send_type, id, delay].into_iter().flatten() {
                        pair(p);
                    }
                }
                ActionKind::Assign { location, value } => {
                    clean(location);
                    content(value);
                }
                ActionKind::Log { label, expr } => {
                    label.iter_mut().for_each(clean);
                    expr.iter_mut().for_each(clean);
                }
                ActionKind::Cancel { sendid } => pair(sendid),
                ActionKind::If {
                    cond,
                    actions: list,
                    else_ifs,
                    else_actions,
                } => {
                    clean(cond);
                    *cond = non_blank(cond.to_string()).into();
                    actions(list);
                    for branch in else_ifs.iter_mut() {
                        clean(&mut branch.cond);
                        branch.cond = non_blank(branch.cond.to_string()).into();
                        actions(&mut branch.actions);
                    }
                    if let Some(list) = else_actions {
                        actions(list);
                    }
                }
                ActionKind::Foreach {
                    array,
                    item,
                    index,
                    actions: list,
                } => {
                    clean(array);
                    clean(item);
                    index.iter_mut().for_each(clean);
                    actions(list);
                }
                ActionKind::Script { content } => clean(content),
                ActionKind::Custom {
                    name: custom,
                    params,
                } => {
                    name(custom);
                    for (k, v) in params.iter_mut() {
                        name(k);
                        clean(v);
                    }
                }
            }
        }
    }
    fn state(s: &mut State) {
        data(&mut s.datamodel);
        actions(&mut s.on_entry);
        actions(&mut s.initial_actions);
        actions(&mut s.on_exit);
        for t in &mut s.transitions {
            t.guard.iter_mut().for_each(clean);
            actions(&mut t.actions);
        }
        for invoke in &mut s.invokes {
            for p in [&mut invoke.id, &mut invoke.invoke_type]
                .into_iter()
                .flatten()
            {
                pair(p);
            }
            match &mut invoke.source {
                Some(InvokeSource::Src(p)) => pair(p),
                Some(InvokeSource::Content(c)) => content(c),
                None => {}
            }
            if let InvokeData::Params(p) = &mut invoke.data {
                params(p);
            }
            actions(&mut invoke.finalize);
        }
        match &mut s.donedata {
            DoneData::Params(p) => params(p),
            DoneData::Content(c) => content(c),
        }
        s.children.iter_mut().for_each(state);
    }
    chart.name.iter_mut().for_each(name);
    clean(&mut chart.version);
    chart.script.iter_mut().for_each(clean);
    chart.datamodel_language.iter_mut().for_each(clean);
    data(&mut chart.datamodel);
    chart.states.iter_mut().for_each(state);
}
