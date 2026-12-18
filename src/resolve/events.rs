//! Event descriptors: the tokens of a transition's `event` attribute.

use std::collections::HashMap;
use std::fmt;

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use crate::model::{is_xml_space, xml_tokens};

#[cfg(test)]
thread_local! {
    /// Segment bytes hashed and parent steps taken by the canonical pass of
    /// [`EventDescriptor::parse_list`] on this thread.
    static CANONICAL_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// One event descriptor of a transition: `*`, or a name that matches itself and every event
/// below it (`error` matches `error` and `error.send`, not `errors`). `x`, `x.` and `x.*` are
/// the one descriptor `Prefix("x")`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum EventDescriptor {
    /// `*`: every event.
    Any,
    /// A name, which matches the event of that name and every event whose name continues it
    /// after a `.`.
    Prefix(CompactString),
}

impl EventDescriptor {
    /// The descriptor one token writes: `*` is `Any`; otherwise a trailing `.*`, or else a
    /// trailing `.`, is removed and the rest is the name. `None` when the name is empty or the
    /// token holds XML white space.
    pub fn parse(token: &str) -> Option<Self> {
        Some(match Token::read(token)? {
            Token::Any => Self::Any,
            Token::Name(name) => Self::Prefix(CompactString::from(name)),
        })
    }

    /// The canonical descriptors of an event attribute: the attribute is split on the four
    /// characters of XML white space and each token is read by [`parse`](Self::parse); repeats
    /// are dropped, and so is every descriptor another one of the list subsumes (`*` subsumes
    /// every descriptor, and a name subsumes each name that continues it after a `.`, so `a`
    /// subsumes `a.b` but not `ab`); the rest is ordered `Any` first, then by name, as the
    /// derived [`Ord`] orders it. So `"b a.c a"` and `"a b"` give `[Prefix("a"), Prefix("b")]`,
    /// and `"* a"` gives `[Any]`.
    ///
    /// `None` when the attribute holds no token or when `parse` refuses one.
    ///
    /// The work is linear in the attribute's length, then a sort of the names kept: a single
    /// name is kept as it is, and otherwise each name is split into its dot segments once, and
    /// repeats and subsumed names are dropped in one pass over a map keyed by segment.
    pub fn parse_list(attribute: &str) -> Option<Vec<Self>> {
        let mut tokens = 0usize;
        let mut any = false;
        // The first name, then, from the second name on, the map of every name: an attribute
        // of one name, the common case, builds no map.
        let mut first = None;
        let mut names: Option<Names<'_>> = None;
        for text in xml_tokens(attribute) {
            tokens += 1;
            match Token::read(text)? {
                Token::Any => any = true,
                // Every name is subsumed once a `*` is met; each later token is still read, so
                // that a refused one refuses the list.
                Token::Name(_) if any => {}
                Token::Name(name) => match (&mut names, first) {
                    (Some(names), _) => names.insert(name),
                    (None, None) => first = Some(name),
                    (None, Some(earlier)) => {
                        let mut map = Names::new();
                        map.insert(earlier);
                        map.insert(name);
                        names = Some(map);
                    }
                },
            }
        }
        if tokens == 0 {
            return None;
        }
        if any {
            return Some(vec![Self::Any]);
        }
        let mut kept = match names {
            Some(names) => names.kept(),
            None => first.into_iter().collect(),
        };
        kept.sort_unstable();
        Some(
            kept.into_iter()
                .map(|name| Self::Prefix(CompactString::from(name)))
                .collect(),
        )
    }

    /// Whether the event `name` matches: every name for `Any`; for `Prefix(p)`, `p` itself and
    /// every name that continues `p` after a `.`.
    pub fn matches(&self, name: &str) -> bool {
        match self {
            Self::Any => true,
            Self::Prefix(prefix) => name
                .strip_prefix(prefix.as_str())
                .is_some_and(|rest| rest.is_empty() || rest.starts_with('.')),
        }
    }

    /// The name of a `Prefix` descriptor, `None` for `Any`.
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Any => None,
            Self::Prefix(prefix) => Some(prefix.as_str()),
        }
    }
}

impl fmt::Display for EventDescriptor {
    /// `*` for `Any`, the name for `Prefix`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Any => f.write_str("*"),
            Self::Prefix(prefix) => f.write_str(prefix),
        }
    }
}

/// What one token of an event attribute writes, borrowed from the attribute.
enum Token<'a> {
    /// `*`.
    Any,
    /// A name, with a trailing `.*` or `.` removed.
    Name(&'a str),
}

impl<'a> Token<'a> {
    /// The rule of [`EventDescriptor::parse`]; `None` where it refuses.
    fn read(token: &'a str) -> Option<Self> {
        if token.chars().any(is_xml_space) {
            return None;
        }
        if token == "*" {
            return Some(Self::Any);
        }
        let name = token
            .strip_suffix(".*")
            .or_else(|| token.strip_suffix('.'))
            .unwrap_or(token);
        if name.is_empty() {
            None
        } else {
            Some(Self::Name(name))
        }
    }
}

/// The names of one attribute with repeats and subsumed names dropped: a trie whose edges are
/// dot segments. A name subsumes another exactly when its segments are a prefix of the
/// other's (`a` and `a.b`, but not `a` and `ab`).
struct Names<'a> {
    /// The child of a node along one segment. The root is node 0.
    edges: HashMap<(usize, &'a str), usize>,
    /// Each node: its parent (the root's is itself) and the name that ends there, if any.
    nodes: Vec<(usize, Option<&'a str>)>,
    /// The nodes at which a name was stored, in the order stored.
    ends: Vec<usize>,
}

impl<'a> Names<'a> {
    fn new() -> Self {
        Self {
            edges: HashMap::new(),
            nodes: vec![(0, None)],
            ends: Vec::new(),
        }
    }

    /// Store `name` unless it repeats a stored name or a stored name subsumes it. A stored
    /// name that `name` subsumes is dropped by [`kept`](Self::kept).
    ///
    /// Each segment is hashed once, and the walk stops at the first stored name above.
    fn insert(&mut self, name: &'a str) {
        let mut node = 0;
        for segment in name.split('.') {
            if self.nodes[node].1.is_some() {
                return;
            }
            #[cfg(test)]
            CANONICAL_STEPS.with(|n| n.set(n.get() + segment.len() + 1));
            let next = self.nodes.len();
            let child = *self.edges.entry((node, segment)).or_insert(next);
            if child == next {
                self.nodes.push((node, None));
            }
            node = child;
        }
        if self.nodes[node].1.is_none() {
            self.nodes[node].1 = Some(name);
            self.ends.push(node);
        }
    }

    /// The stored names that no shorter stored name subsumes, in the order stored.
    ///
    /// Each name walks up to the root once; the walk is no longer than the walk that stored
    /// the name, so the steps are bounded by the segments hashed.
    fn kept(&self) -> Vec<&'a str> {
        self.ends
            .iter()
            .filter_map(|&end| {
                let (mut at, name) = self.nodes[end];
                while at != 0 {
                    #[cfg(test)]
                    CANONICAL_STEPS.with(|n| n.set(n.get() + 1));
                    let (parent, above) = self.nodes[at];
                    if above.is_some() {
                        return None;
                    }
                    at = parent;
                }
                name
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::{CANONICAL_STEPS, EventDescriptor};

    fn prefix(name: &str) -> EventDescriptor {
        EventDescriptor::Prefix(name.into())
    }

    #[test]
    fn descriptors_match_as_the_standard_says() {
        for token in ["error", "error.", "error.*"] {
            assert_eq!(
                EventDescriptor::parse(token),
                Some(prefix("error")),
                "{token}"
            );
        }
        assert_eq!(EventDescriptor::parse("*"), Some(EventDescriptor::Any));
        for token in ["", ".", ".*", "a\u{20}b", "a\tb"] {
            assert_eq!(EventDescriptor::parse(token), None, "{token:?}");
        }

        let error = prefix("error");
        assert!(error.matches("error"));
        assert!(error.matches("error.send"));
        assert!(error.matches("error.send.failed"));
        assert!(!error.matches("errors"));
        assert!(!error.matches("err"));
        assert!(!error.matches(""));
        assert!(EventDescriptor::Any.matches("anything.at.all"));

        assert_eq!(error.name(), Some("error"));
        assert_eq!(EventDescriptor::Any.name(), None);
        assert_eq!(error.to_string(), "error");
        assert_eq!(EventDescriptor::Any.to_string(), "*");

        assert_eq!(
            EventDescriptor::parse_list(" b.*\ta.\nc a "),
            Some(vec![prefix("a"), prefix("b"), prefix("c")])
        );
        assert_eq!(
            EventDescriptor::parse_list(" a.*\tb.\n* a "),
            Some(vec![EventDescriptor::Any])
        );
        assert_eq!(EventDescriptor::parse_list(""), None);
        assert_eq!(EventDescriptor::parse_list(" \t"), None);
        assert_eq!(EventDescriptor::parse_list("a .*"), None);
        // Only the four XML white space characters split a list.
        assert_eq!(
            EventDescriptor::parse_list("a\u{a0}b"),
            Some(vec![prefix("a\u{a0}b")])
        );
    }

    #[test]
    fn separators_other_than_xml_white_space_do_not_split() {
        // The line separator and the next-line character are white space to
        // Unicode, not to XML: the token they stand in is one name.
        for name in ["a\u{2028}b", "a\u{85}b"] {
            let list = EventDescriptor::parse_list(name);
            assert_eq!(list, Some(vec![prefix(name)]), "{name:?}");
            let descriptor = &list.unwrap_or_default()[0];
            assert!(!descriptor.matches("a"), "{name:?}");
            assert!(descriptor.matches(name), "{name:?}");
        }
    }

    #[test]
    fn descriptor_lists_are_canonical() {
        let list = EventDescriptor::parse_list;
        assert_eq!(list("b a"), list("a b"));
        assert_eq!(list("b a"), Some(vec![prefix("a"), prefix("b")]));
        assert_eq!(list("a a.b"), Some(vec![prefix("a")]));
        assert_eq!(list("a.b a"), Some(vec![prefix("a")]));
        assert_eq!(list("* a"), Some(vec![EventDescriptor::Any]));
        assert_eq!(list("a *"), Some(vec![EventDescriptor::Any]));
        assert_eq!(list("a.b a-x a"), Some(vec![prefix("a"), prefix("a-x")]));
        assert_eq!(list("."), None);
        assert_eq!(list(""), None);
        // Repeats go, however each is written.
        assert_eq!(list("a a. a.* a"), Some(vec![prefix("a")]));
        // A name below another one goes only when it continues it after a
        // dot: `ab` and `a-x` stay beside `a`.
        assert_eq!(
            list("a.b.c ab a.b a"),
            Some(vec![prefix("a"), prefix("ab")])
        );
        assert_eq!(
            list("a.b.c a.b a.c"),
            Some(vec![prefix("a.b"), prefix("a.c")])
        );
        // Empty segments are segments: `a..b` continues `a.`, which the
        // token `a..` writes.
        assert_eq!(list("a..b a.."), Some(vec![prefix("a.")]));
        assert_eq!(list("a..b a"), Some(vec![prefix("a")]));
        // A refused token refuses the list, also after a `*`.
        assert_eq!(list("* .*"), None);
        assert_eq!(list("a ."), None);
    }

    /// The steps of the canonical pass over `attribute`, and its list.
    fn steps(attribute: &str) -> (usize, Option<Vec<EventDescriptor>>) {
        CANONICAL_STEPS.with(|n| n.set(0));
        let list = EventDescriptor::parse_list(attribute);
        (CANONICAL_STEPS.with(std::cell::Cell::get), list)
    }

    /// One token of `n` segments: `a.a.a...`.
    fn one_token(n: usize) -> String {
        vec!["a"; n].join(".")
    }

    /// `n` tokens, each a dot-prefix of the next, shortest first.
    fn shortest_first(n: usize) -> String {
        (1..=n).map(one_token).collect::<Vec<_>>().join(" ")
    }

    /// `n` tokens, each a dot-prefix of the next, longest first.
    fn longest_first(n: usize) -> String {
        (1..=n).rev().map(one_token).collect::<Vec<_>>().join(" ")
    }

    #[test]
    fn canonical_lists_are_built_in_linear_steps() {
        // Each shape at two sizes whose attributes are eight times apart: one name written
        // twice is 4n - 1 bytes long, a list of prefixes n * n + n - 1.
        for (what, sizes) in [
            ("one name twice", [500, 4_000]),
            ("shortest first", [200, 566]),
            ("longest first", [200, 566]),
        ] {
            for n in sizes {
                // The attribute, and the one name its list keeps.
                let (text, kept) = match what {
                    "one name twice" => {
                        (format!("{} {}", one_token(n), one_token(n)), one_token(n))
                    }
                    "shortest first" => (shortest_first(n), "a".to_string()),
                    _ => (longest_first(n), "a".to_string()),
                };
                let (steps, list) = steps(&text);
                assert_eq!(list, Some(vec![prefix(&kept)]), "{what}, n = {n}");
                println!("{what}, n = {n}: {steps} steps for {} bytes", text.len());
                assert!(
                    steps <= 3 * text.len(),
                    "{what}, n = {n}: {steps} steps for {} bytes",
                    text.len()
                );
            }
        }
    }

    #[test]
    fn an_attribute_of_one_name_builds_no_map() {
        // A name of 4,000 segments, alone and written with `.*` between white space: its list
        // is the name itself, and no segment is hashed.
        let name = one_token(4_000);
        for text in [name.clone(), format!(" {name}.*\t")] {
            let (steps, list) = steps(&text);
            assert_eq!(list, Some(vec![prefix(&name)]));
            assert_eq!(steps, 0, "{} bytes", text.len());
        }
    }
}
