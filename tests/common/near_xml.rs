//! SCXML documents that are valid or nearly so, as an author has them while
//! writing: a tree of the vocabulary's elements, then a few edits (a piece
//! lost, put in, doubled or cut in two, the end cut off anywhere), line ends
//! of every kind, a byte order mark and a line of several thousand
//! characters. The texts mix scripts, combining characters and characters
//! outside the basic plane.

use proptest::prelude::*;
use proptest::sample::{Index, select};

const NS: &str = "http://www.w3.org/2005/07/scxml";

/// Ids of states.
const IDS: &[&str] = &[
    "a",
    "b",
    "c",
    "d",
    "a.b",
    "é",
    "漢字",
    "𐐀x",
    "e\u{301}",
    "_state1",
    "outside",
    "&#97;",
    "&#x10400;x",
];
/// What no id can be, and lists that hold no word.
const ODD: &[&str] = &["2", "", " ", "a:b", "&n;", "a\u{a0}", "-", "&#32;"];
const EVENTS: &[&str] = &[
    "e",
    "e.f",
    "*",
    "e.*",
    "done.state.a",
    "done.state.a.*",
    "done.state.a.b",
    "done.state.漢字",
    "done&#46;state.b",
    "error",
    "é😀",
    "😀.x",
    "",
    " ",
    ".",
    "a..b",
];
const TEXTS: &[&str] = &[
    "x",
    "In('a')",
    "In(&quot;b&quot;) &amp;&amp; In('漢字')",
    "1 &lt; 2",
    "e\u{301}e\u{301}",
    "😀",
    "&#x1F600;",
    "",
    " ",
    "é\n漢",
    "\t",
    "a > b",
];
const DELAYS: &[&str] = &["PT1S", "PT0.5S", "P1D", "1s", "", "é"];

/// What an edit puts in.
const PIECES: &[&str] = &[
    "<",
    ">",
    "/>",
    "\"",
    "'",
    "/",
    "&",
    "=",
    " ",
    "\n",
    "x",
    "é",
    "😀",
    "\u{301}",
    "\u{feff}",
    "]]>",
    "</",
    "</state>",
    "</scxml>",
    "</a:b>",
    "<state",
    "<state>",
    "<state id=\"a\">",
    "<transition>",
    "<transition event=\"e\" target=\"a\"/>",
    "<onentry>",
    "<initial>",
    "<history id=\"h\">",
    "<if cond=\"c\">",
    "<else/>",
    "<elseif cond=\"d\"/>",
    "<!--",
    "-->",
    "<!-- é😀 -->",
    "<![CDATA[",
    "<![CDATA[ < ]]>",
    "<?xml version=\"1.0\"?>",
    "<?p é?>",
    "<!DOCTYPE a>",
    "<!DOCTYPE a [<!ENTITY b \"c\">]>",
    "&#0;",
    "&nope;",
    "&#x1F600;",
    "&amp;",
    "\u{1}",
    "\u{fffe}",
    "\u{85}",
    "\u{2028}",
    " id=\"a\"",
    " id=\"é\"",
    " é=\"1\"",
    " id",
    " id=",
    " xmlns=\"\"",
    " xmlns:p=\"\"",
    " xmlns:p=\"u\"",
    " p:q=\"1\"",
    "<p:q>",
    "<é/>",
    "<content>",
    "<data id=\"d\">",
    "<datamodel>",
    "<invoke>",
    "<script>",
    "<raise event=\"e\"/>",
    " initial=\"a\"",
    " target=\"nowhere\"",
    " gnomes:quorum=\"2\"",
    "<gnomes:action name=\"n\">",
];

/// A part of a tree: markup or text to write between elements, or an element.
#[derive(Debug, Clone)]
pub enum Node {
    Text(&'static str),
    Element {
        name: &'static str,
        attributes: Vec<(&'static str, String)>,
        children: Vec<Node>,
    },
}

type Attributes = BoxedStrategy<Vec<(&'static str, String)>>;

fn one(of: &'static [&'static str]) -> BoxedStrategy<String> {
    select(of).prop_map(str::to_string).boxed()
}

fn id() -> BoxedStrategy<String> {
    prop_oneof![80 => one(IDS), 1 => one(ODD)].boxed()
}

/// A list of one to three words, which white space of several kinds parts.
fn list(of: &'static [&'static str]) -> BoxedStrategy<String> {
    let gap = select(&["  ", "\n", "\t", "&#32;"][..]);
    prop::collection::vec((select(of), prop_oneof![8 => Just(" "), 1 => gap]), 1..4)
        .prop_map(|words| {
            let mut text = String::new();
            for (i, (word, gap)) in words.into_iter().enumerate() {
                if i > 0 {
                    text.push_str(gap);
                }
                text.push_str(word);
            }
            text
        })
        .boxed()
}

/// An attribute, written `often` times out of ten.
fn attribute(name: &'static str, value: BoxedStrategy<String>, often: u32) -> Attributes {
    prop_oneof![
        often => value.prop_map(move |value| vec![(name, value)]),
        10 - often => Just(Vec::new()),
    ]
    .boxed()
}

fn attributes(each: Vec<Attributes>) -> Attributes {
    each.prop_map(|lists| lists.concat()).boxed()
}

fn element(
    names: &'static [&'static str],
    written: Attributes,
    children: impl Strategy<Value = Vec<Node>> + 'static,
) -> BoxedStrategy<Node> {
    (select(names), written, children)
        .prop_map(|(name, attributes, children)| Node::Element {
            name,
            attributes,
            children,
        })
        .boxed()
}

fn filler() -> BoxedStrategy<Node> {
    select(
        &[
            "\n",
            "\n  ",
            " ",
            "\t",
            "<!-- é😀 -->",
            "<?p x?>",
            "\n\n",
            "x",
            "&#32;",
            "<!---->",
            "<p:q xmlns:p=\"u\"><r/></p:q>",
            "漢",
        ][..],
    )
    .prop_map(Node::Text)
    .boxed()
}

fn none() -> Just<Vec<Node>> {
    Just(Vec::new())
}

fn always(name: &'static str, value: BoxedStrategy<String>) -> Attributes {
    value.prop_map(move |value| vec![(name, value)]).boxed()
}

fn bare() -> Attributes {
    Just(Vec::new()).boxed()
}

fn actions(depth: u32) -> BoxedStrategy<Vec<Node>> {
    let text = || select(TEXTS).prop_map(|text| vec![Node::Text(text)]);
    let send = attributes(vec![
        always("event", one(EVENTS)),
        attribute("delay", one(DELAYS), 4),
        attribute("target", one(&["#_internal", "t"]), 3),
        attribute("namelist", list(&["x", "y", "é"]), 1),
    ]);
    let assign = attributes(vec![
        always("location", one(TEXTS)),
        attribute("expr", one(TEXTS), 8),
    ]);
    let leaf = prop_oneof![
        6 => element(&["raise"], always("event", one(EVENTS)), none()),
        4 => element(&["send"], send, none()),
        2 => element(&["log"], attribute("expr", one(TEXTS), 5), none()),
        2 => element(&["assign"], assign, none()),
        1 => element(&["cancel"], always("sendid", id()), none()),
        1 => element(&["script"], bare(), text()),
        1 => element(&["own"], attribute("a", one(TEXTS), 5), none()),
        2 => filler(),
    ];
    if depth == 0 {
        return prop::collection::vec(leaf, 0..3).boxed();
    }
    let foreach = attributes(vec![
        always("array", one(TEXTS)),
        always("item", one(&["x", "é"])),
    ]);
    // The branches of an `<if>`, each of which starts at an empty element.
    let branches = (
        actions(depth - 1),
        prop::option::of((
            element(&["elseif"], always("cond", one(TEXTS)), none()),
            actions(0),
        )),
        prop::option::of((element(&["else"], bare(), none()), actions(0))),
    )
        .prop_map(|(mut all, elseif, other)| {
            for (start, inside) in elseif.into_iter().chain(other) {
                all.push(start);
                all.extend(inside);
            }
            all
        });
    let nested = prop_oneof![
        2 => element(&["if"], always("cond", one(TEXTS)), branches),
        1 => element(&["foreach"], foreach, actions(depth - 1)),
    ];
    prop::collection::vec(prop_oneof![5 => leaf, 1 => nested], 0..4).boxed()
}

fn transition() -> BoxedStrategy<Node> {
    let written = attributes(vec![
        attribute("event", list(EVENTS), 8),
        attribute("cond", one(TEXTS), 3),
        attribute("target", list(IDS), 9),
        attribute("type", one(&["internal", "external"]), 2),
        attribute("delay", one(DELAYS), 1),
    ]);
    element(&["transition"], written, actions(1))
}

/// The transition of an `<initial>` or of a history state.
fn default_entry() -> BoxedStrategy<Node> {
    element(&["transition"], always("target", list(IDS)), none())
}

/// What a state holds beside states.
fn part() -> BoxedStrategy<Node> {
    let data = attributes(vec![
        always("id", (0..500).prop_map(|n| format!("d{n}")).boxed()),
        attribute("expr", one(TEXTS), 5),
    ]);
    let data = element(&["data"], data, none());
    let invoke = attributes(vec![
        attribute("id", one(&["i", "é"]), 5),
        attribute("src", one(TEXTS), 5),
    ]);
    let finalize = element(&["finalize"], bare(), actions(0));
    prop_oneof![
        24 => transition(),
        6 => element(&["onentry", "onexit"], bare(), actions(2)),
        3 => element(&["datamodel"], bare(), prop::collection::vec(data, 0..3)),
        3 => element(&["invoke"], invoke, prop::collection::vec(finalize, 0..2)),
        12 => filler(),
        1 => default_entry(),
    ]
    .boxed()
}

fn parts(most: usize) -> BoxedStrategy<Vec<Node>> {
    prop::collection::vec(part(), 0..=most).boxed()
}

fn history() -> BoxedStrategy<Node> {
    let written = attributes(vec![
        attribute("id", id(), 9),
        attribute("type", one(&["deep", "shallow"]), 5),
    ]);
    element(
        &["history"],
        written,
        prop::collection::vec(default_entry(), 0..2),
    )
}

fn state(depth: u32) -> BoxedStrategy<Node> {
    let named = || attribute("id", id(), 9);
    let content = element(
        &["content"],
        bare(),
        select(TEXTS).prop_map(|text| vec![Node::Text(text)]),
    );
    let done = element(
        &["donedata"],
        bare(),
        content.prop_map(|content| vec![content]),
    );
    let leaf = prop_oneof![
        6 => element(&["state"], named(), parts(3)),
        2 => element(&["final"], named(), prop::collection::vec(done, 0..2)),
    ];
    if depth == 0 {
        return leaf.boxed();
    }
    // One state at least, and the parts around it.
    let below = prop_oneof![6 => state(depth - 1), 1 => history()];
    let holds = || {
        let later = prop::collection::vec(prop_oneof![1 => below.clone(), 1 => part()], 0..3);
        (parts(2), state(depth - 1), later).prop_map(|(mut all, first, later)| {
            all.push(first);
            all.extend(later);
            all
        })
    };
    let by_attribute = attributes(vec![named(), attribute("initial", list(IDS), 5)]);
    let by_element = (
        element(
            &["initial"],
            bare(),
            default_entry().prop_map(|entry| vec![entry]),
        ),
        holds(),
    )
        .prop_map(|(initial, mut all)| {
            all.insert(0, initial);
            all
        });
    prop_oneof![
        4 => leaf,
        4 => element(&["state"], by_attribute, holds()),
        1 => element(&["state"], named(), by_element),
        3 => element(&["parallel"], named(), holds()),
    ]
    .boxed()
}

fn chart() -> BoxedStrategy<Node> {
    let written = attributes(vec![
        always("xmlns", one(&[NS])),
        attribute("xmlns:gnomes", one(&["http://gnomes.dev/scxml"]), 3),
        attribute("initial", list(IDS), 3),
        attribute("name", one(TEXTS), 2),
        attribute("datamodel", one(&["ecmascript", "null"]), 1),
    ]);
    let holds = prop_oneof![5 => state(2), 1 => filler()];
    element(&["scxml"], written, prop::collection::vec(holds, 1..5))
}

/// How the markup of a document is written.
#[derive(Debug, Clone, Copy)]
struct Style {
    gap: &'static str,
    quote: char,
    spaced: bool,
}

fn write(node: &Node, style: Style, out: &mut Vec<String>) {
    match node {
        Node::Text(text) => out.push((*text).to_string()),
        Node::Element {
            name,
            attributes,
            children,
        } => {
            out.push(format!("<{name}"));
            for (name, value) in attributes {
                let (equals, quote) = (if style.spaced { " = " } else { "=" }, style.quote);
                let value = value.replace(quote, "");
                out.push(format!("{}{name}{equals}{quote}{value}{quote}", style.gap));
            }
            if children.is_empty() {
                out.push("/>".to_string());
                return;
            }
            out.push(">".to_string());
            for child in children {
                write(child, style, out);
            }
            out.push(format!("</{name}>"));
        }
    }
}

/// One change to the pieces of a document.
#[derive(Debug, Clone)]
enum Edit {
    Lose(Index),
    PutIn(Index, &'static str),
    Double(Index),
    /// Puts something inside a piece, at a character.
    Split(Index, Index, &'static str),
    /// Drops a character.
    Drop(Index, Index),
    Swap(Index, Index),
    /// Ends the document at a character of a piece.
    CutOff(Index, Index),
}

fn edit() -> impl Strategy<Value = Edit> {
    let at = any::<Index>;
    prop_oneof![
        3 => at().prop_map(Edit::Lose),
        4 => (at(), select(PIECES)).prop_map(|(at, piece)| Edit::PutIn(at, piece)),
        1 => at().prop_map(Edit::Double),
        3 => (at(), at(), select(PIECES)).prop_map(|(at, c, piece)| Edit::Split(at, c, piece)),
        2 => (at(), at()).prop_map(|(at, c)| Edit::Drop(at, c)),
        1 => (at(), at()).prop_map(|(at, to)| Edit::Swap(at, to)),
        2 => (at(), at()).prop_map(|(at, c)| Edit::CutOff(at, c)),
    ]
}

/// The byte offset of a character of `text`, or its end.
fn character(text: &str, at: &Index) -> usize {
    let count = text.chars().count();
    let places = text.char_indices().map(|(at, _)| at);
    places
        .chain([text.len()])
        .nth(at.index(count + 1))
        .unwrap_or_default()
}

fn apply(pieces: &mut Vec<String>, edit: &Edit) {
    if pieces.is_empty() {
        return;
    }
    let count = pieces.len();
    match edit {
        Edit::Lose(at) => {
            pieces.remove(at.index(count));
        }
        Edit::PutIn(at, piece) => pieces.insert(at.index(count + 1), (*piece).to_string()),
        Edit::Double(at) => {
            let at = at.index(count);
            pieces.insert(at, pieces[at].clone());
        }
        Edit::Split(at, c, piece) => {
            let whole = &mut pieces[at.index(count)];
            whole.insert_str(character(whole, c), piece);
        }
        Edit::Drop(at, c) => {
            let whole = &mut pieces[at.index(count)];
            let c = character(whole, c);
            if c < whole.len() {
                whole.remove(c);
            }
        }
        Edit::Swap(at, to) => pieces.swap(at.index(count), to.index(count)),
        Edit::CutOff(at, c) => {
            let at = at.index(count);
            pieces.truncate(at + 1);
            let c = character(&pieces[at], c);
            pieces[at].truncate(c);
        }
    }
}

/// What makes a line very long, and where it goes.
type Long = Option<(Index, &'static str, usize)>;

fn long() -> impl Strategy<Value = Long> {
    let what = select(
        &[
            " ", "x", "é", "😀", "\t", "<!---->", "&amp;", "<a/>", "a ", "\u{301}",
        ][..],
    );
    prop_oneof![
        19 => Just(None),
        1 => (any::<Index>(), what, 1_000..5_000usize).prop_map(Some),
    ]
}

/// A document with at most `edits` edits.
pub fn arb_near_xml(edits: usize) -> impl Strategy<Value = String> {
    let style = (
        prop_oneof![6 => Just(" "), 1 => Just("\n  "), 1 => Just("\t")],
        prop_oneof![5 => Just('"'), 1 => Just('\'')],
        prop::bool::weighted(0.1),
    )
        .prop_map(|(gap, quote, spaced)| Style { gap, quote, spaced });
    let ends = prop_oneof![5 => Just("\n"), 2 => Just("\r\n"), 1 => Just("\r")];
    let start = prop_oneof![
        12 => Just(""),
        2 => Just("\u{feff}"),
        2 => Just("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"),
        1 => Just("\u{feff}<?xml version=\"1.0\"?>\n"),
        1 => Just("<!-- é -->\n"),
    ];
    let changes = prop::collection::vec(edit(), 0..=edits);
    (chart(), style, changes, long(), ends, start).prop_map(
        |(chart, style, changes, long, ends, start)| {
            let mut pieces = Vec::new();
            write(&chart, style, &mut pieces);
            for change in &changes {
                apply(&mut pieces, change);
            }
            if let Some((at, what, times)) = long
                && !pieces.is_empty()
            {
                let at = at.index(pieces.len());
                let place = pieces[at].char_indices().nth(1).map_or(0, |(at, _)| at);
                pieces[at].insert_str(place, &what.repeat(times));
            }
            format!("{start}{}", pieces.concat()).replace('\n', ends)
        },
    )
}
