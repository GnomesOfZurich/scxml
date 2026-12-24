//! What an author can write at a place of a document: the ids of states in
//! an `initial` or a `target`, the events the chart uses, and the elements
//! and attributes that can stand there.
//!
//! A document is seldom well-formed while its author types, so this reads
//! the text on its own, in one pass that never fails, and not the chart the
//! library read. A tag that is not closed ends at the next `<`.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::Range;

/// The most entries of a list.
const MAX_ITEMS: usize = 1000;

/// The executable content.
const ACTIONS: [&str; 8] = [
    "raise", "send", "assign", "log", "cancel", "if", "foreach", "script",
];

/// The elements that can stand in each element, by its name. A test holds
/// this and the tables below against the library's reader.
fn children(element: &str) -> &'static [&'static str] {
    match element {
        "scxml" => &["state", "parallel", "final", "datamodel", "script"],
        "state" => &[
            "state",
            "parallel",
            "final",
            "history",
            "transition",
            "onentry",
            "onexit",
            "initial",
            "datamodel",
            "invoke",
        ],
        "parallel" => &[
            "state",
            "parallel",
            "history",
            "transition",
            "onentry",
            "onexit",
            "datamodel",
            "invoke",
        ],
        "final" => &["onentry", "onexit", "donedata"],
        "history" | "initial" => &["transition"],
        "transition" | "onentry" | "onexit" | "foreach" | "finalize" => &ACTIONS,
        "if" => &[
            "raise", "send", "assign", "log", "cancel", "if", "foreach", "script", "elseif", "else",
        ],
        "datamodel" => &["data"],
        "invoke" => &["param", "content", "finalize"],
        "send" | "donedata" => &["param", "content"],
        _ => &[],
    }
}

/// The attributes of each element, by its name and that of the one around.
fn attributes(element: &str, parent: &str) -> &'static [&'static str] {
    match element {
        "scxml" => &[
            "xmlns",
            "version",
            "initial",
            "name",
            "datamodel",
            "binding",
        ],
        "state" => &["id", "initial"],
        "parallel" | "final" => &["id"],
        "history" => &["id", "type"],
        "transition" if matches!(parent, "initial" | "history") => &["target"],
        "transition" => &["event", "cond", "target", "type", "delay"],
        "raise" => &["event"],
        "if" | "elseif" => &["cond"],
        "foreach" => &["array", "item", "index"],
        "log" => &["label", "expr"],
        "data" => &["id", "src", "expr"],
        "assign" => &["location", "expr"],
        "content" => &["expr"],
        "param" => &["name", "expr", "location"],
        "send" => &[
            "event",
            "eventexpr",
            "target",
            "targetexpr",
            "type",
            "typeexpr",
            "id",
            "idlocation",
            "delay",
            "delayexpr",
            "namelist",
        ],
        "cancel" => &["sendid", "sendidexpr"],
        "invoke" => &[
            "type",
            "typeexpr",
            "src",
            "srcexpr",
            "id",
            "idlocation",
            "autoforward",
            "namelist",
        ],
        _ => &[],
    }
}

/// Whether an element that holds a `first` takes no `second` after it.
fn ends(parent: &str, first: &str, second: &str) -> bool {
    match (parent, first) {
        ("state", "initial")
        | ("scxml", "script")
        | ("final", "donedata")
        | ("invoke", "finalize")
        | ("initial" | "history", "transition") => first == second,
        ("if", "else") => matches!(second, "else" | "elseif"),
        ("send" | "donedata" | "invoke", "content") => {
            second == "content" || (parent != "invoke" && second == "param")
        }
        ("send" | "donedata", "param") => second == "content",
        _ => false,
    }
}

/// Whether an element with `attribute` takes no `child`, which says the same.
fn replaces(element: &str, attribute: &str, child: &str) -> bool {
    matches!(
        (element, attribute, child),
        ("state", "initial", "initial")
            | ("send", "event" | "eventexpr" | "namelist", "content")
            | ("invoke", "src" | "srcexpr", "content")
            | ("invoke", "namelist", "param")
    )
}

/// Whether an element takes one of two attributes and not both.
fn excludes(element: &str, one: &str, other: &str) -> bool {
    let pairs: &[(&str, &str)] = match element {
        "send" => &[
            ("event", "eventexpr"),
            ("target", "targetexpr"),
            ("type", "typeexpr"),
            ("id", "idlocation"),
            ("delay", "delayexpr"),
        ],
        "cancel" => &[("sendid", "sendidexpr")],
        "invoke" => &[
            ("type", "typeexpr"),
            ("src", "srcexpr"),
            ("id", "idlocation"),
        ],
        "data" => &[("src", "expr")],
        "param" => &[("expr", "location")],
        _ => &[],
    };
    pairs.contains(&(one, other)) || pairs.contains(&(other, one))
}

/// What an entry of a list is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum What {
    State,
    Event,
    Element,
    Attribute,
}

/// The entries offered at a place.
#[derive(Debug, PartialEq, Eq)]
pub struct Offer {
    pub what: What,
    /// The word an entry takes the place of, the empty range where none is.
    pub word: Range<usize>,
    pub entries: Vec<String>,
    /// Whether entries were left out, for their number.
    pub cut: bool,
}

/// The states a list may name.
#[derive(Clone, Copy)]
enum Scope {
    All,
    /// Those below the state of this index.
    Below(usize),
    /// Those directly in the state of this index.
    In(usize),
}

/// What stands at the place, as the tags before it say.
enum Place<'t> {
    /// The entries themselves, which the text after the place does not change.
    Known(What, Vec<String>),
    /// The children or the attributes that `element` takes after what stands
    /// before the place. A child that stands after it bars some of them.
    Of {
        what: What,
        element: &'static str,
        names: Vec<&'static str>,
        /// How many elements are open where its children stand.
        depth: usize,
        /// The children after the place.
        later: Vec<&'static str>,
    },
    /// A list of ids, with its other words.
    States {
        scope: Scope,
        /// The history state whose default it is, which cannot name itself.
        default_of: Option<usize>,
        others: Vec<&'t str>,
    },
    /// The events a transition takes or an action raises, with the other
    /// words of the list.
    Events {
        descriptors: bool,
        others: Vec<&'t str>,
    },
}

/// An open element.
struct Frame<'t> {
    /// The name as written.
    name: &'t str,
    /// The local name when it is one of the vocabulary, else empty: a
    /// foreign element, and anything inside one or inside inline content.
    element: &'static str,
    /// The names of the elements in it so far.
    holds: Vec<&'static str>,
    /// The elements an attribute of it stands for.
    replaced: Vec<&'static str>,
    /// The innermost state around what stands in it, itself included.
    state: Option<usize>,
    /// Whether it is a history state of the type `deep`.
    deep: bool,
}

struct StateHere<'t> {
    id: &'t str,
    parent: Option<usize>,
    /// The index one past the last state below it, the greatest while it is
    /// open.
    end: usize,
}

struct Attribute<'t> {
    name: &'t str,
    at: Range<usize>,
    /// The value between its quotes, and its place.
    value: Option<(&'t str, Range<usize>)>,
    /// The end of the value, without its quote.
    end: usize,
}

struct Tag<'t> {
    name: &'t str,
    attributes: Vec<Attribute<'t>>,
    end: usize,
    /// Whether a `>` ends it.
    closed: bool,
    /// Whether a `/>` does.
    empty: bool,
}

struct Scan<'t> {
    text: &'t str,
    offset: usize,
    frames: Vec<Frame<'t>>,
    /// How many open elements have each name.
    open: HashMap<&'t str, usize>,
    states: Vec<StateHere<'t>>,
    /// The words of the `event` attributes, but the one at the place.
    events: BTreeSet<&'t str>,
    /// The prefix of the document element with its colon, once it is read.
    prefix: Option<&'t str>,
    place: Option<Place<'t>>,
    /// The word at the place.
    word: Range<usize>,
}

fn is_space(byte: u8) -> bool {
    matches!(byte, b' ' | b'\t' | b'\r' | b'\n')
}

/// Whether `byte` is one of a name or an event descriptor, as each byte of a
/// character beyond ASCII is.
fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-' | b'.' | b':' | b'*') || byte >= 0x80
}

/// The words of a list that are names or descriptors as written.
fn words(list: &str) -> impl Iterator<Item = &str> {
    list.split([' ', '\t', '\r', '\n'])
        .filter(|word| !word.is_empty() && word.bytes().all(is_word))
}

fn is_state(element: &str) -> bool {
    matches!(element, "state" | "parallel" | "final" | "history")
}

/// What can be written at byte `offset` of `text`, `None` where the server
/// knows of nothing.
pub fn offer(text: &str, offset: usize) -> Option<Offer> {
    let mut scan = Scan {
        text,
        offset,
        frames: Vec::new(),
        open: HashMap::new(),
        states: Vec::new(),
        events: BTreeSet::new(),
        prefix: None,
        place: None,
        word: offset..offset,
    };
    scan.read();
    scan.answer()
}

impl<'t> Scan<'t> {
    fn slice(&self, range: Range<usize>) -> &'t str {
        self.text.get(range).unwrap_or_default()
    }

    fn byte(&self, at: usize) -> Option<u8> {
        self.text.as_bytes().get(at).copied()
    }

    /// The end of the bytes `takes` takes from `at` on.
    fn after(&self, at: usize, takes: impl Fn(u8) -> bool) -> usize {
        let rest = self.text.as_bytes().get(at..).unwrap_or_default();
        at + rest.iter().take_while(|byte| takes(**byte)).count()
    }

    fn holds_place(&self, range: &Range<usize>) -> bool {
        range.start <= self.offset && self.offset <= range.end
    }

    /// Reads the tags up to the place, those after it in the same element
    /// when they bar what can stand there, and all when what can stand there
    /// is somewhere in the text.
    fn read(&mut self) {
        let mut at = 0;
        while let Some(found) = self.text.get(at..).and_then(|rest| rest.find('<')) {
            let start = at + found;
            let read = match self.place {
                Some(Place::Known(..)) => true,
                Some(Place::Of { depth, .. }) => self.frames.len() < depth,
                Some(Place::States { .. } | Place::Events { .. }) => false,
                None => self.offset <= start,
            };
            if read {
                return;
            }
            let rest = self.slice(start..self.text.len());
            let skipped = [
                ("<!--", "-->"),
                ("<![CDATA[", "]]>"),
                ("<?", "?>"),
                ("<!", ">"),
            ]
            .into_iter()
            .find(|(open, _)| rest.starts_with(open));
            at = if let Some((open, close)) = skipped {
                let inside = rest.get(open.len()..).and_then(|rest| rest.find(close));
                let Some(inside) = inside else { return };
                start + open.len() + inside + close.len()
            } else if rest.starts_with("</") {
                self.end_tag(start + 2)
            } else {
                let tag = self.tag(start + 1);
                let end = tag.end;
                self.start_tag(start + 1, tag);
                end
            };
        }
    }

    /// Reads the end tag whose name starts at `start`, up to its name's end.
    fn end_tag(&mut self, start: usize) -> usize {
        let at = start..self.after(start, is_word);
        if self.holds_place(&at) {
            self.word = at.clone();
            let open = self.frames.last().map(|frame| frame.name.to_string());
            self.place = Some(Place::Known(What::Element, open.into_iter().collect()));
        }
        let end = at.end;
        let name = self.slice(at);
        // An end tag of no open element ends none.
        if self.open.get(name).is_some_and(|count| *count > 0) {
            while let Some(frame) = self.frames.pop() {
                if let Some(count) = self.open.get_mut(frame.name) {
                    *count -= 1;
                }
                let past = self.states.len();
                let state = frame.state.filter(|_| is_state(frame.element));
                if let Some(state) = state.and_then(|state| self.states.get_mut(state)) {
                    state.end = past;
                }
                if frame.name == name {
                    break;
                }
            }
        }
        end
    }

    /// The start tag whose name starts at `start`.
    fn tag(&self, start: usize) -> Tag<'t> {
        let mut at = self.after(start, is_word);
        let mut tag = Tag {
            name: self.slice(start..at),
            attributes: Vec::new(),
            end: at,
            closed: false,
            empty: false,
        };
        loop {
            at = self.after(at, is_space);
            match self.byte(at) {
                None | Some(b'<') => break,
                Some(b'>') => {
                    tag.closed = true;
                    tag.empty = self.byte(at - 1) == Some(b'/');
                    at += 1;
                    break;
                }
                Some(byte) if is_word(byte) => {
                    let name = at..self.after(at, is_word);
                    let mut one = Attribute {
                        name: self.slice(name.clone()),
                        value: None,
                        end: name.end,
                        at: name,
                    };
                    at = self.after(one.end, is_space);
                    if self.byte(at) == Some(b'=') {
                        at = self.after(at + 1, is_space);
                        one.end = at;
                        if let Some(quote @ (b'"' | b'\'')) = self.byte(at) {
                            let value = at + 1..self.after(at + 1, |b| b != quote && b != b'<');
                            one.end = value.end;
                            at = value.end + usize::from(self.byte(value.end) == Some(quote));
                            one.value = Some((self.slice(value.clone()), value));
                        }
                    }
                    tag.attributes.push(one);
                }
                Some(_) => at += 1,
            }
        }
        tag.end = at;
        tag
    }

    /// Takes in `tag`, whose name starts at `start`.
    fn start_tag(&mut self, start: usize, tag: Tag<'t>) {
        let around = self.frames.last();
        let parent = around.map_or("", |frame| frame.element);
        let state = around.and_then(|frame| frame.state);
        let at_place = self.holds_place(&(start..start + tag.name.len()));
        if at_place {
            self.word = start..start + tag.name.len();
            self.place = Some(self.elements());
        }
        let element = match self.prefix {
            Some(prefix) => {
                let local = tag.name.strip_prefix(prefix);
                let known = children(parent).iter().copied();
                known.into_iter().find(|child| Some(*child) == local)
            }
            None => {
                self.prefix = tag.name.strip_suffix("scxml");
                self.prefix.map(|_| "scxml")
            }
        };
        let element = element.unwrap_or_default();
        if !at_place {
            self.find_place(start + tag.name.len(), &tag, element, parent, state);
        }

        // An element whose name alone is written is still being typed.
        if !tag.closed && tag.attributes.is_empty() {
            return;
        }
        let value = |name: &str| {
            let found = tag.attributes.iter().find(|one| one.name == name);
            let value = found.and_then(|one| one.value.as_ref());
            value.map_or("", |(text, _)| text.trim())
        };
        if !element.is_empty() && !at_place {
            let open = self.frames.len();
            let siblings = match &mut self.place {
                Some(Place::Of { depth, later, .. }) if *depth == open => Some(later),
                _ => self.frames.last_mut().map(|around| &mut around.holds),
            };
            if let Some(siblings) = siblings
                && !siblings.contains(&element)
            {
                siblings.push(element);
            }
        }
        let mut own = state;
        if is_state(element) {
            let index = self.states.len();
            own = Some(index);
            self.states.push(StateHere {
                id: value("id"),
                parent: state,
                end: if tag.empty { index + 1 } else { usize::MAX },
            });
        }
        if tag.empty {
            return;
        }
        let replaced = children(element).iter().copied();
        let replaced = replaced.filter(|child| {
            let mut own = tag.attributes.iter();
            own.any(|one| replaces(element, one.name, child))
        });
        *self.open.entry(tag.name).or_default() += 1;
        self.frames.push(Frame {
            name: tag.name,
            element,
            holds: Vec::new(),
            replaced: replaced.collect(),
            state: own,
            deep: value("type") == "deep",
        });
    }

    /// The elements that can stand where the scan is, for all that stands
    /// before it.
    fn elements(&self) -> Place<'t> {
        let Some(around) = self.frames.last() else {
            let root = self.prefix.is_none().then(|| "scxml".to_string());
            return Place::Known(What::Element, root.into_iter().collect());
        };
        let ended = |child: &str| {
            let mut held = around.holds.iter();
            around.replaced.contains(&child) || held.any(|held| ends(around.element, held, child))
        };
        let known = children(around.element).iter().copied();
        Place::Of {
            what: What::Element,
            element: around.element,
            names: known.filter(|child| !ended(child)).collect(),
            depth: self.frames.len(),
            later: Vec::new(),
        }
    }

    /// Notes what stands at the place when it is in `tag` after its name,
    /// and the events the tag names.
    fn find_place(
        &mut self,
        name_end: usize,
        tag: &Tag<'t>,
        element: &'static str,
        parent: &'static str,
        state: Option<usize>,
    ) {
        for one in &tag.attributes {
            let mut others = None;
            if let Some((_, at)) = one.value.as_ref().filter(|(_, at)| self.holds_place(at)) {
                others = self.others(at);
            }
            let here = others.is_some();
            match (element, one.name) {
                ("scxml" | "state", "initial") | ("transition", "target") => {
                    if let Some(others) = others {
                        self.place = Some(Place::States {
                            scope: self.scope(element, parent, state),
                            default_of: state.filter(|_| parent == "history"),
                            others,
                        });
                    }
                }
                ("transition" | "raise" | "send", "event") => {
                    let all = one.value.as_ref().filter(|_| !here);
                    self.events
                        .extend(all.into_iter().flat_map(|(all, _)| words(all)));
                    if let Some(others) = others {
                        self.events.extend(&others);
                        self.place = Some(Place::Events {
                            descriptors: element == "transition",
                            others,
                        });
                    }
                }
                _ => {}
            }
        }
        let in_tag = name_end < self.offset
            && (self.offset < tag.end || (self.offset == tag.end && !tag.closed));
        let in_value = |one: &Attribute<'_>| one.at.end < self.offset && self.offset <= one.end;
        if !in_tag || tag.attributes.iter().any(in_value) {
            return;
        }
        let typed = tag.attributes.iter().find(|one| self.holds_place(&one.at));
        let word = typed.map_or(self.offset..self.offset, |one| one.at.clone());
        if !self.byte(word.start - 1).is_some_and(is_space) {
            return;
        }
        let written = |name: &str| {
            let mut others = tag.attributes.iter().filter(|one| one.at != word);
            others.any(|one| one.name == name || excludes(element, one.name, name))
        };
        let default = |name: &str| name == "xmlns" && self.prefix != Some("");
        let names = attributes(element, parent).iter().copied();
        let names = names.filter(|name| !written(name) && !default(name));
        let names = names.collect();
        self.word = word;
        self.place = Some(Place::Of {
            what: What::Attribute,
            element,
            names,
            // Its children stand in the element of the tag.
            depth: self.frames.len() + 1,
            later: Vec::new(),
        });
    }

    /// The states an `initial` or a `target` can name: those below the state
    /// whose default it is, or every one.
    fn scope(&self, element: &str, parent: &str, state: Option<usize>) -> Scope {
        let holder = |state: usize| self.states.get(state).and_then(|state| state.parent);
        let deep = self.frames.last().is_some_and(|frame| frame.deep);
        match (element, parent, state) {
            // The state of the tag itself, which comes next.
            ("state", ..) => Scope::Below(self.states.len()),
            ("transition", "initial", Some(state)) => Scope::Below(state),
            ("transition", "history", Some(history)) => match holder(history) {
                Some(holder) if deep => Scope::Below(holder),
                Some(holder) => Scope::In(holder),
                None => Scope::All,
            },
            _ => Scope::All,
        }
    }

    /// Sets the word at the place, in the list at `value`, and returns the
    /// others. `None` when what stands before the place is no word.
    fn others(&mut self, value: &Range<usize>) -> Option<Vec<&'t str>> {
        let before = self.slice(value.start..self.offset).bytes().rev();
        let start = self.offset - before.take_while(|byte| is_word(*byte)).count();
        if start > value.start && !self.byte(start - 1).is_some_and(is_space) {
            return None;
        }
        let end = self.after(self.offset, is_word).min(value.end);
        self.word = start..end;
        let mut others: Vec<_> = words(self.slice(value.start..start)).collect();
        others.extend(words(self.slice(end..value.end)));
        Some(others)
    }

    fn answer(mut self) -> Option<Offer> {
        let (what, mut entries) = match self.place.take()? {
            Place::Known(what, entries) => (what, entries),
            Place::Of {
                what,
                element,
                names,
                later,
                ..
            } => {
                let of_child = what == What::Element;
                let barred = |name: &&str| {
                    later.iter().any(|after| match of_child {
                        true => ends(element, name, after),
                        false => replaces(element, name, after),
                    })
                };
                let prefix = self.prefix.filter(|_| of_child).unwrap_or_default();
                let left = names.into_iter().filter(|name| !barred(name));
                (what, left.map(|name| format!("{prefix}{name}")).collect())
            }
            Place::States {
                scope,
                default_of,
                others,
            } => {
                let mut seen: HashSet<&str> = others.into_iter().collect();
                let within = |index: usize, state: &StateHere<'_>| match scope {
                    Scope::All => true,
                    Scope::Below(holder) => {
                        let end = self.states.get(holder).map_or(0, |state| state.end);
                        holder < index && index < end
                    }
                    Scope::In(holder) => state.parent == Some(holder),
                };
                let states = self.states.iter().enumerate();
                let ids = states
                    .filter(|(index, state)| within(*index, state) && Some(*index) != default_of)
                    .flat_map(|(_, state)| words(state.id))
                    .filter(|id| seen.insert(id));
                (What::State, ids.map(str::to_string).collect())
            }
            Place::Events {
                descriptors,
                others,
            } => {
                let others: HashSet<&str> = others.into_iter().collect();
                let events = self.events.iter().filter(|event| {
                    !others.contains(*event) && (descriptors || !event.contains('*'))
                });
                (What::Event, events.map(ToString::to_string).collect())
            }
        };
        let cut = entries.len() > MAX_ITEMS;
        if cut {
            let typed = self.slice(self.word.start..self.offset);
            entries.retain(|entry| entry.starts_with(typed));
            entries.truncate(MAX_ITEMS);
        }
        Some(Offer {
            what,
            word: self.word,
            entries,
            cut,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use scxml::{ScxmlError, XmlOptions, diagnose};

    const NAMES: [&str; 26] = [
        "scxml",
        "state",
        "parallel",
        "final",
        "history",
        "transition",
        "initial",
        "onentry",
        "onexit",
        "datamodel",
        "data",
        "invoke",
        "raise",
        "send",
        "assign",
        "log",
        "cancel",
        "if",
        "elseif",
        "else",
        "foreach",
        "script",
        "content",
        "param",
        "donedata",
        "finalize",
    ];

    /// The attributes an element cannot do without.
    fn needed(element: &str) -> &'static str {
        match element {
            "raise" | "send" => "event=\"e\"",
            "assign" => "location=\"l\" expr=\"1\"",
            "if" | "elseif" => "cond=\"c\"",
            "foreach" => "array=\"a\" item=\"i\"",
            "data" => "id=\"d1\"",
            "param" => "name=\"n\" expr=\"1\"",
            _ => "",
        }
    }

    /// A chart with `inside` in an element `parent` that stands where it can.
    fn within(parent: &str, own: &str, inside: &str) -> String {
        let element = format!("<{parent} {own}>{inside}</{parent}>");
        let state = |inside: &str| format!("<scxml><state id=\"s\">{inside}</state></scxml>");
        match parent {
            "scxml" => element,
            "state" | "parallel" | "final" | "datamodel" => format!("<scxml>{element}</scxml>"),
            "history" | "transition" | "initial" | "onentry" | "onexit" | "invoke" => {
                state(&element)
            }
            "data" => state(&format!("<datamodel>{element}</datamodel>")),
            "donedata" => format!("<scxml><final id=\"s\">{element}</final></scxml>"),
            "param" | "content" | "finalize" => state(&format!("<invoke>{element}</invoke>")),
            "elseif" | "else" => {
                state(&format!("<onentry><if cond=\"c\">{element}</if></onentry>"))
            }
            _ => state(&format!("<onentry>{element}</onentry>")),
        }
    }

    /// The errors about what stands where it cannot.
    fn misplaced(text: &str) -> Vec<ScxmlError> {
        use ScxmlError as E;
        let errors = diagnose(text, &XmlOptions::default()).errors;
        let mut errors: Vec<_> = errors.into_iter().map(|error| error.item).collect();
        errors.retain(|error| {
            matches!(
                error,
                E::UnexpectedElement { .. }
                    | E::UnexpectedAttribute { .. }
                    | E::ContentNotAllowed { .. }
                    | E::ChildrenNotAllowed(_)
                    | E::FinalInParallel { .. }
                    | E::FinalHasTransitions(_)
                    | E::OrphanHistory(_)
                    | E::HistoryHasActions(_)
                    | E::HistorySeveralTransitions(_)
                    | E::HistoryTransitionConditional(_)
                    | E::InitialNotAllowed(_)
            )
        });
        errors
    }

    /// What the reader takes and SCXML does not define there, which is not
    /// offered: a child of an element, and an attribute of the transition in
    /// one.
    const UNDEFINED: [(&str, &str); 4] = [
        ("final", "datamodel"),
        ("initial", "type"),
        ("history", "type"),
        ("history", "delay"),
    ];

    /// Inline content is read as text, so an element there is no error, and
    /// none is offered.
    const INLINE: [&str; 4] = ["data", "assign", "content", "script"];

    #[test]
    fn the_elements_offered_are_those_the_reader_takes() {
        for parent in NAMES.into_iter().filter(|name| !INLINE.contains(name)) {
            for child in NAMES {
                let element = match child {
                    "donedata" => "<donedata><content>x</content></donedata>".to_string(),
                    _ => format!("<{child} {}/>", needed(child)),
                };
                let own = if (parent, child) == ("send", "content") {
                    ""
                } else {
                    needed(parent)
                };
                let errors = misplaced(&within(parent, own, &element));
                // An `<initial>` needs its content and a state to lead to.
                let takes = errors.is_empty() || (parent, child) == ("state", "initial");
                let offers =
                    children(parent).contains(&child) || UNDEFINED.contains(&(parent, child));
                assert_eq!(offers, takes, "<{child}> in <{parent}>: {errors:?}");
            }
            for first in children(parent) {
                for second in children(parent) {
                    let one = |name: &str| match name {
                        "initial" => "<initial><transition target=\"t\"/></initial>".to_string(),
                        "data" => {
                            format!("<data id=\"{}\"/>", if first == second { "x" } else { "y" })
                        }
                        "content" => "<content>x</content>".to_string(),
                        "donedata" => "<donedata><content>x</content></donedata>".to_string(),
                        _ => format!("<{name} {}/>", needed(name)),
                    };
                    let below = if parent == "state" {
                        "<state id=\"t\"/>"
                    } else {
                        ""
                    };
                    // A `<send>` with an `event` takes no `<content>`.
                    let own = match parent {
                        "send" if *first == "content" => "",
                        _ => needed(parent),
                    };
                    let both = format!("{}{}{below}", one(first), one(second));
                    let errors = misplaced(&within(parent, own, &both));
                    assert_eq!(
                        ends(parent, first, second),
                        !errors.is_empty(),
                        "<{second}> after <{first}> in <{parent}>: {errors:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn an_attribute_that_stands_for_an_element_bars_it() {
        for parent in ["state", "send", "invoke"] {
            for attribute in attributes(parent, "") {
                for child in children(parent) {
                    let element = match *child {
                        "initial" => "<initial><transition target=\"t\"/></initial>".to_string(),
                        "content" => "<content>x</content>".to_string(),
                        _ => format!("<{child} {}/>", needed(child)),
                    };
                    let below = if parent == "state" {
                        "<state id=\"t\"/>"
                    } else {
                        ""
                    };
                    let value = match *attribute {
                        "initial" => "t",
                        "autoforward" => "true",
                        "delay" => "1s",
                        _ => "v",
                    };
                    let own = format!("{attribute}=\"{value}\"");
                    let errors = misplaced(&within(parent, &own, &format!("{element}{below}")));
                    assert_eq!(
                        replaces(parent, attribute, child),
                        !errors.is_empty(),
                        "<{child}> in <{parent}> with {attribute}: {errors:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn the_attributes_offered_are_those_the_reader_takes() {
        let known: BTreeSet<_> = NAMES
            .into_iter()
            .flat_map(|name| attributes(name, ""))
            .filter(|name| **name != "xmlns")
            .collect();
        let value = |element: &str, name: &str| match name {
            "type" if element == "transition" => "internal",
            "version" => "1.0",
            "binding" => "early",
            "autoforward" => "true",
            "type" => "deep",
            "delay" => "1s",
            "initial" | "target" => "t",
            _ => "v",
        };
        let write = |element: &str, name: &str| format!("{name}=\"{}\" ", value(element, name));
        let chart = |element: &str, parent: &str, own: &str| {
            let tag = match (element, parent) {
                ("state", _) => "<state id=\"t\"/>",
                _ => "",
            };
            match parent {
                "initial" => format!(
                    "<scxml><state id=\"s\"><initial><transition {own}/></initial><state id=\"t\"/></state></scxml>"
                ),
                "history" => format!(
                    "<scxml><state id=\"s\"><history id=\"h\"><transition {own}/></history><state id=\"t\"/></state></scxml>"
                ),
                _ => within(element, own, tag),
            }
        };
        let elements = NAMES.into_iter().map(|name| (name, ""));
        let all = elements.chain([("transition", "initial"), ("transition", "history")]);
        for (element, parent) in all {
            for name in &known {
                let own = match (parent, **name) {
                    ("initial" | "history", name) if name != "target" => {
                        format!("target=\"t\" {}", write(element, name))
                    }
                    _ => write(element, name),
                };
                let errors = misplaced(&chart(element, parent, &own));
                let offers = attributes(element, parent).contains(name)
                    || UNDEFINED.contains(&(parent, name));
                assert_eq!(
                    offers,
                    errors.is_empty(),
                    "{name} on <{element}> in <{parent}>: {errors:?}"
                );
            }
            let own = attributes(element, parent)
                .iter()
                .filter(|name| **name != "xmlns");
            for one in own.clone() {
                for other in own.clone().filter(|other| *other != one) {
                    let errors = misplaced(&chart(
                        element,
                        parent,
                        &(write(element, one) + &write(element, other)),
                    ));
                    let refused = !errors.is_empty();
                    assert_eq!(
                        excludes(element, one, other),
                        refused,
                        "{one} and {other} on <{element}>: {errors:?}"
                    );
                }
            }
        }
    }

    /// The entries offered at the `|` of `text`.
    fn offered(text: &str) -> Vec<String> {
        let at = text.find('|').expect("a place");
        let found = offer(&text.replacen('|', "", 1), at).expect("an offer");
        found.entries
    }

    #[test]
    fn what_follows_the_place_bars_what_it_would_repeat() {
        let initial = "<initial><transition target=\"b\"/></initial><state id=\"b\"/>";
        let whole = "<state id=\"b\"/>";
        for (text, name, offers) in [
            (
                format!("<scxml><state id=\"s\"><|{initial}</state></scxml>"),
                "initial",
                false,
            ),
            (
                format!("<scxml><state id=\"s\"><|{whole}</state></scxml>"),
                "initial",
                true,
            ),
            // One in a state below, or after the end of the element, is another's.
            (
                format!(
                    "<scxml><state id=\"s\"><|<state id=\"t\">{initial}</state></state><state>{initial}</state></scxml>"
                ),
                "initial",
                true,
            ),
            (
                format!("<scxml><state id=\"s\" |>{initial}</state></scxml>"),
                "initial",
                false,
            ),
            (
                format!("<scxml><state id=\"s\" |>{whole}</state></scxml>"),
                "initial",
                true,
            ),
            (
                format!("<scxml><state id=\"s\" |/><state id=\"t\">{initial}</state></scxml>"),
                "initial",
                true,
            ),
            (
                "<scxml><final id=\"f\"><|<donedata/></final></scxml>".into(),
                "donedata",
                false,
            ),
            (
                "<scxml><state><invoke><par|<finalize/></invoke></state></scxml>".into(),
                "finalize",
                false,
            ),
            (
                "<scxml><state><onentry><send |><content/></send></onentry></state></scxml>".into(),
                "event",
                false,
            ),
            (
                "<scxml><state><onentry><send |><param/></send></onentry></state></scxml>".into(),
                "event",
                true,
            ),
            // An `<elseif>` stands before an `<else>`, and no `<else>` before it.
            (
                "<scxml><state><onentry><if><|<else/></if></onentry></state></scxml>".into(),
                "elseif",
                true,
            ),
            (
                "<scxml><state><onentry><if><|<elseif/></if></onentry></state></scxml>".into(),
                "else",
                false,
            ),
            // The name of an element that is there is changed.
            (
                format!("<scxml><state id=\"s\"><on|entry><log/></onentry>{whole}</state></scxml>"),
                "initial",
                true,
            ),
            (
                format!(
                    "<scxml><state id=\"s\"><on|entry><log/></onentry>{initial}</state></scxml>"
                ),
                "initial",
                false,
            ),
            (
                "<s:scxml xmlns:s=\"u\"><s:state id=\"s\"><|<s:initial/></s:state></s:scxml>"
                    .into(),
                "s:initial",
                false,
            ),
        ] {
            let entries = offered(&text);
            assert_eq!(
                entries.iter().any(|entry| entry == name),
                offers,
                "{text}: {entries:?}"
            );
        }
    }
}
