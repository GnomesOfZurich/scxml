//! What the exporters write for ids, names and values that are not plain
//! tokens, and what the XML export reads back as.

use scxml::builder::{CompoundBuilder, StatechartBuilder};
use scxml::export::dot::{DotOptions, to_dot, to_dot_with, write_dot_with};
use scxml::export::mermaid::to_mermaid;
use scxml::export::xml::to_xml;
use scxml::model::{Action, ActionKind, State, Statechart, Transition};
#[cfg(feature = "json")]
use scxml::parse_json;
use scxml::parse_xml;

#[path = "common/mermaid.rs"]
mod mermaid_blocks;
use mermaid_blocks::assert_no_empty_mermaid_block;

const SCXML_NS: &str = "http://www.w3.org/2005/07/scxml";

/// The five example charts whose exports are pinned by fixture files.
const EXAMPLES: [&str; 5] = [
    "document_lifecycle",
    "new_product_approval",
    "onboarding_approval",
    "parallel_checks",
    "settlement",
];

fn example(name: &str) -> Statechart {
    let path = format!("{}/examples/{name}.scxml", env!("CARGO_MANIFEST_DIR"));
    parse_xml(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn fixture(dir: &str, file: &str) -> String {
    let path = format!("{}/tests/fixtures/{dir}/{file}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// A chart of atomic states in the given order, the first one initial, with
/// one transition per (source, event, target).
fn chart_of(ids: &[&str], edges: &[(&str, &str, &str)]) -> Statechart {
    ids.iter()
        .fold(StatechartBuilder::new(ids[0]), |chart, id| {
            chart.state(*id, |s| {
                for (src, event, target) in edges {
                    if src == id {
                        s.on_event(*event, *target);
                    }
                }
            })
        })
        .build()
}

fn chart_in(body: &str, initial: &str) -> Statechart {
    parse_xml(&format!(
        r#"<scxml xmlns="{SCXML_NS}" version="1.0" initial="{initial}">{body}</scxml>"#
    ))
    .unwrap()
}

// ── Mermaid identifiers and labels ─────────────────────────────────────

fn is_identifier(token: &str) -> bool {
    let mut chars = token.chars();
    matches!(chars.next(), Some(c) if c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// The ends of every transition line of a diagram.
fn edges(diagram: &str) -> Vec<(&str, &str)> {
    diagram
        .lines()
        .filter_map(|line| line.trim().split_once(" --> "))
        .map(|(src, rest)| (src, rest.split(" : ").next().unwrap_or(rest)))
        .collect()
}

/// A code `#<decimal>;` at the start of `text`: the character and the rest.
fn mermaid_code(text: &str) -> Option<(char, &str)> {
    let (digits, after) = text.strip_prefix('#')?.split_once(';')?;
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    Some((char::from_u32(digits.parse().ok()?)?, after))
}

/// Undo the written form of a Mermaid label or edge text: the codes, and
/// the Markdown escapes `\p` of a node's label. The result is the shown form.
fn mermaid_shown(label: &str) -> String {
    let mut shown = String::new();
    let mut rest = label;
    while let Some(c) = rest.chars().next() {
        if let Some(escaped) = rest.strip_prefix('\\') {
            if let Some((ch, after)) = mermaid_code(escaped) {
                shown.push(ch);
                rest = after;
                continue;
            }
            if let Some(p) = escaped.chars().next() {
                shown.push(p);
                rest = &escaped[p.len_utf8()..];
                continue;
            }
        }
        if let Some((ch, after)) = mermaid_code(rest) {
            shown.push(ch);
            rest = after;
            continue;
        }
        shown.push(c);
        rest = &rest[c.len_utf8()..];
    }
    shown
}

/// Undo a shown form: `\\`, `\x` and two hex digits, `\u{...}`, and
/// `\(empty)`. Exact for every text.
fn mermaid_unshow(shown: &str) -> String {
    if shown == "\\(empty)" {
        return String::new();
    }
    let mut out = String::new();
    let mut rest = shown;
    while let Some(c) = rest.chars().next() {
        if let Some(after) = rest.strip_prefix("\\\\") {
            out.push('\\');
            rest = after;
        } else if let Some(hex) = rest.strip_prefix("\\x") {
            out.push(char::from_u32(u32::from_str_radix(&hex[..2], 16).unwrap()).unwrap());
            rest = &hex[2..];
        } else if let Some(code) = rest.strip_prefix("\\u{") {
            let (hex, after) = code.split_once('}').unwrap();
            out.push(char::from_u32(u32::from_str_radix(hex, 16).unwrap()).unwrap());
            rest = after;
        } else {
            out.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// Undo what the Mermaid export writes into a label or an edge text that is
/// one text. Exact for every text.
fn decode_label(label: &str) -> String {
    mermaid_unshow(&mermaid_shown(label))
}

/// The event, guard and delay of a written Mermaid edge text. In the shown
/// form a raw `[` opens the guard, the next raw `]` closes it, and a raw `⏱`
/// starts the delay; each part shows those characters as `\u{...}`.
fn decode_edge_text(written: &str) -> (Option<String>, Option<String>, Option<String>) {
    let shown = mermaid_shown(written);
    let (rest, delay) = match shown.split_once('\u{23F1}') {
        Some((rest, delay)) => (rest.to_string(), Some(mermaid_unshow(delay))),
        None => (shown.clone(), None),
    };
    let rest = rest.strip_suffix(' ').unwrap_or(&rest).to_string();
    let (event, guard) = match rest.split_once('[') {
        Some((event, guard)) => {
            let guard = guard.strip_suffix(']').unwrap();
            let event = event.strip_suffix(' ').unwrap_or(event);
            (
                (!event.is_empty()).then(|| mermaid_unshow(event)),
                Some(mermaid_unshow(guard)),
            )
        }
        None => ((!rest.is_empty()).then(|| mermaid_unshow(&rest)), None),
    };
    (event, guard, delay)
}

/// What Mermaid 11.9.0 hands to Markdown for a written label, as read from
/// its source (not run). Its entity pass has turned every code
/// `#<decimal>;` into a placeholder (utils.ts encodeEntities). On a node's
/// label (`node`), shapes/util.ts labelHelper turns each placeholder into
/// the entity text `&#<decimal>;` (utils.ts decodeEntities) and sanitises
/// the text, and DOMPurify gives a text without `<` back as it is
/// (dompurify 3.2.5, purify.ts:1510-1521): Markdown reads `&#<decimal>;`,
/// after a backslash where the export wrote one. On an edge text,
/// createText reads the text with its codes still in Mermaid's placeholder
/// form.
fn mermaid_markdown_input(written: &str, node: bool) -> String {
    // The sanitiser changes nothing only while the text holds no `<`.
    assert!(!written.contains('<'), "{written:?}");
    let mut out = String::new();
    let mut rest = written;
    while let Some(c) = rest.chars().next() {
        if let Some((ch, after)) = mermaid_code(rest) {
            if node {
                out.push_str(&format!("&#{};", u32::from(ch)));
            } else {
                out.push_str(&format!(
                    "\u{FB02}\u{B0}\u{B0}{}\u{B6}\u{DF}",
                    u32::from(ch)
                ));
            }
            rest = after;
        } else {
            out.push(c);
            rest = &rest[c.len_utf8()..];
        }
    }
    out
}

/// The length of `#<digits>;` at the start of `text`, the rest of a numeric
/// entity after its `&`.
fn entity_rest(text: &str) -> Option<usize> {
    let digits = text.strip_prefix('#')?;
    let count = digits.bytes().take_while(u8::is_ascii_digit).count();
    (count > 0 && digits[count..].starts_with(';')).then_some(count + 2)
}

/// Whether Markdown (marked 16.0.0) reads `input` as plain text, and whether
/// what it then prints holds neither `$$` (KaTeX) nor `:fa-` (an icon).
/// Plain text is:
/// - a backslash and an ASCII punctuation character, an escape, printed as
///   that character (rules.ts:252); an escaped `&` must start a numeric
///   entity, whose rest `#<digits>;` is text;
/// - a numeric entity `&#<digits>;`, for which Markdown has no rule and
///   which the HTML insertion decodes;
/// - one of Mermaid's placeholders for a code;
/// - a letter, a digit, a single space between two other characters, and a
///   character outside ASCII that is no white space;
/// - a `_` that is not the first character and that an ASCII letter or digit
///   follows: Markdown closes emphasis only at a `_` that white space,
///   punctuation or the end follows (rules.ts:305-316), so no such `_`
///   closes any, and without a closing `_` there is no emphasis.
fn mermaid_markdown_is_inert(input: &str) -> bool {
    let chars: Vec<char> = input.chars().collect();
    let mut printed = String::new();
    let mut i = 0;
    while i < chars.len() {
        let c = chars[i];
        let rest: String = chars[i..].iter().collect();
        if c == '\\' && chars.get(i + 1).is_some_and(char::is_ascii_punctuation) {
            let p = chars[i + 1];
            printed.push(p);
            i += 2;
            if p == '&' {
                let Some(length) = entity_rest(&rest[2..]) else {
                    return false;
                };
                printed.push_str(&rest[2..2 + length]);
                i += length;
            }
            continue;
        }
        if c == '&' {
            let Some(length) = entity_rest(&rest[1..]) else {
                return false;
            };
            printed.push_str(&rest[..1 + length]);
            i += 1 + length;
            continue;
        }
        if rest.starts_with("\u{FB02}\u{B0}\u{B0}") {
            let Some(end) = rest.find("\u{B6}\u{DF}") else {
                return false;
            };
            let digits = &rest["\u{FB02}\u{B0}\u{B0}".len()..end];
            if !digits.bytes().all(|b| b.is_ascii_digit()) {
                return false;
            }
            printed.push_str("&#");
            printed.push_str(digits);
            printed.push(';');
            i += rest[..end + "\u{B6}\u{DF}".len()].chars().count();
            continue;
        }
        let alnum = |j: Option<usize>| {
            j.and_then(|j| chars.get(j))
                .is_some_and(char::is_ascii_alphanumeric)
        };
        let ok = c.is_ascii_alphanumeric()
            || (c == ' '
                && i > 0
                && i + 1 < chars.len()
                && chars[i - 1] != ' '
                && chars[i + 1] != ' ')
            || (c == '_' && i > 0 && alnum(Some(i + 1)))
            || (!c.is_ascii() && !c.is_whitespace());
        if !ok {
            return false;
        }
        printed.push(c);
        i += 1;
    }
    !printed.contains("$$") && !printed.contains(":fa-")
}

#[test]
fn the_model_of_what_markdown_reads_follows_mermaids_node_label_path() {
    // The label of a node reaches Markdown with its codes as entity text.
    let written = "q\\#34;\\#38;\\#35;x #182; directio#110;_y";
    let input = mermaid_markdown_input(written, true);
    assert_eq!(input, "q\\&#34;\\&#38;\\&#35;x &#182; directio&#110;_y");
    assert!(mermaid_markdown_is_inert(&input));
    // An edge text reaches it with its codes as placeholders.
    assert_eq!(
        mermaid_markdown_input("a#42;b", false),
        "a\u{FB02}\u{B0}\u{B0}42\u{B6}\u{DF}b"
    );
    // What Markdown would read as syntax is refused: emphasis that a `_`
    // could close, a `&` that starts no numeric entity, raw punctuation.
    for syntax in [
        "a_ b",
        "_a_",
        "a_",
        "a\\&b",
        "a&amp;b",
        "a&#x26;b",
        "a*b",
        "# a",
        "a  b",
        "a$$b",
        "fa\\:fa-car",
    ] {
        assert!(!mermaid_markdown_is_inert(syntax), "{syntax:?}");
    }
}

/// The `state "label" as identifier` declarations of a diagram, as
/// (decoded label, identifier).
fn declarations(diagram: &str) -> Vec<(String, String)> {
    diagram
        .lines()
        .filter_map(|line| {
            let rest = line.trim().strip_prefix("state \"")?;
            let (label, ident) = rest.split_once("\" as ")?;
            Some((decode_label(label), ident.to_string()))
        })
        .collect()
}

/// The identifier a diagram uses for a state id: its alias when one is
/// declared, the id itself otherwise.
fn identifier_of(diagram: &str, id: &str) -> String {
    let declared: Vec<String> = declarations(diagram)
        .into_iter()
        .filter(|(label, _)| label == id)
        .map(|(_, ident)| ident)
        .collect();
    match declared.as_slice() {
        [] => id.to_string(),
        [one] => one.clone(),
        more => panic!("{id} is declared {} times:\n{diagram}", more.len()),
    }
}

/// Asserts that the first line of a diagram that names an identifier is its
/// declaration: the identifier on a line of its own, `state "<label>" as
/// <identifier>`, or the line that opens its block. Mermaid gives a state
/// its shape at the first statement that names it, and a note gives none.
fn assert_mermaid_declares_before_it_mentions(diagram: &str) {
    let mut declared: std::collections::HashSet<&str> = std::collections::HashSet::new();
    for line in diagram.lines().skip(1) {
        let t = line.trim();
        if let Some(rest) = t.strip_prefix("state \"") {
            let (_, ident) = rest
                .rsplit_once("\" as ")
                .unwrap_or_else(|| panic!("{line:?}\n{diagram}"));
            declared.insert(ident);
        } else if let Some(ident) = t
            .strip_prefix("state ")
            .and_then(|r| r.strip_suffix(" {").or_else(|| r.strip_suffix(" [[fork]]")))
        {
            declared.insert(ident);
        } else if let Some(rest) = t.strip_prefix("note right of ") {
            let ident = rest.split(" : ").next().unwrap_or(rest);
            assert!(
                declared.contains(ident),
                "{line:?} names {ident} before its declaration\n{diagram}"
            );
        } else if let Some((src, rest)) = t.split_once(" --> ") {
            let target = rest.split(" : ").next().unwrap_or(rest);
            for end in [src, target] {
                assert!(
                    end == "[*]" || declared.contains(end),
                    "{line:?} names {end} before its declaration\n{diagram}"
                );
            }
        } else if !matches!(t, "}" | "--") {
            declared.insert(t);
        }
    }
}

#[test]
fn mermaid_transitions_use_only_declared_identifiers() {
    let ids = ["a:b", "a b", "x-->y", "[*]", "<<choice>>", "plain"];
    let chart = chart_of(
        &ids,
        &[
            ("a:b", "go", "a b"),
            ("a b", "go", "x-->y"),
            ("x-->y", "go", "[*]"),
            ("[*]", "go", "<<choice>>"),
            ("<<choice>>", "go", "plain"),
            ("plain", "go", "a:b"),
        ],
    );
    let diagram = to_mermaid(&chart);

    let declared: Vec<(String, String)> = declarations(&diagram);
    for id in ids {
        let ident = identifier_of(&diagram, id);
        assert!(is_identifier(&ident), "{id} -> {ident}\n{diagram}");
    }
    // Every id that is not a plain token is declared under an alias, once.
    for id in &ids[..5] {
        assert_eq!(
            declared.iter().filter(|(label, _)| label == id).count(),
            1,
            "{id}\n{diagram}"
        );
    }
    let allowed: Vec<String> = ids.iter().map(|id| identifier_of(&diagram, id)).collect();
    let lines = edges(&diagram);
    assert_eq!(lines.len(), 7, "{diagram}"); // six transitions and the entry
    for (src, target) in lines {
        for end in [src, target] {
            assert!(
                end == "[*]" && src == "[*]" || allowed.iter().any(|a| a == end),
                "edge end {end:?} is not a declared identifier\n{diagram}"
            );
        }
    }
    // A transition connects the identifiers of its own ends.
    for (src, _, target) in [("a:b", "go", "a b"), ("[*]", "go", "<<choice>>")] {
        let line = format!(
            "{} --> {} : go",
            identifier_of(&diagram, src),
            identifier_of(&diagram, target)
        );
        assert!(diagram.contains(&line), "{line}\n{diagram}");
    }
}

#[test]
fn distinct_ids_get_distinct_mermaid_identifiers() {
    let chart = chart_of(&["a{b", "a}b"], &[("a{b", "go", "a}b")]);
    let diagram = to_mermaid(&chart);
    let edge = edges(&diagram)
        .into_iter()
        .find(|(src, _)| *src != "[*]")
        .unwrap_or_else(|| panic!("no transition line\n{diagram}"));
    assert_ne!(edge.0, edge.1, "{diagram}");
    assert_eq!(edge.0, identifier_of(&diagram, "a{b"), "{diagram}");
    assert_eq!(edge.1, identifier_of(&diagram, "a}b"), "{diagram}");
}

#[test]
fn mermaid_labels_carry_no_raw_markup() {
    let chart = chart_of(&["<img src=x>", "b"], &[("<img src=x>", "<go>", "b")]);
    let diagram = to_mermaid(&chart);
    assert!(!diagram.contains('<'), "{diagram}");
    assert!(
        is_identifier(&identifier_of(&diagram, "<img src=x>")),
        "{diagram}"
    );
}

#[test]
fn mermaid_output_for_plain_ids_matches_the_fixtures() {
    for name in EXAMPLES {
        let expected = fixture("mermaid", &format!("{name}.mmd"));
        assert_eq!(to_mermaid(&example(name)), expected, "{name}");
    }
}

/// The block of a composite state in a diagram: its direct lines, and the
/// lines of the blocks nested in it.
fn block<'a>(diagram: &'a str, ident: &str) -> (Vec<&'a str>, Vec<&'a str>) {
    let opening = format!("state {ident} {{");
    let mut lines = diagram.lines().skip_while(|l| l.trim() != opening);
    assert!(lines.next().is_some(), "no block for {ident}\n{diagram}");
    let (mut direct, mut nested) = (Vec::new(), Vec::new());
    let mut depth = 1usize;
    for line in lines {
        let trimmed = line.trim();
        if trimmed == "}" {
            depth -= 1;
            if depth == 0 {
                return (direct, nested);
            }
            nested.push(trimmed);
        } else if trimmed.ends_with(" {") {
            depth += 1;
            nested.push(trimmed);
        } else if depth == 1 {
            direct.push(trimmed);
        } else {
            nested.push(trimmed);
        }
    }
    panic!("unclosed block for {ident}\n{diagram}");
}

#[test]
fn mermaid_marks_the_child_that_holds_a_deep_initial() {
    // p enters a and deep by default. Mermaid draws a marker only to a state
    // of the same block: p's block holds a marker to a, the child that holds
    // deep, and a note naming deep, which stays declared in the block of a
    // only.
    let chart = chart_in(
        r#"<state id="p" initial="deep"><state id="a"><state id="first"/><state id="deep"/></state></state>"#,
        "p",
    );
    let diagram = to_mermaid(&chart);
    let (direct, _) = block(&diagram, "p");
    assert!(direct.contains(&"[*] --> a"), "{diagram}");
    assert!(
        direct.contains(&"note right of a : initial deep"),
        "{diagram}"
    );
    let (in_a, _) = block(&diagram, "a");
    assert!(in_a.contains(&"[*] --> first"), "{diagram}");
    assert!(in_a.contains(&"deep"), "{diagram}");
    let declares_deep = |l: &str| l.trim() == "deep";
    assert_eq!(
        diagram.lines().filter(|l| declares_deep(l)).count(),
        1,
        "{diagram}"
    );
    // DOT draws the default entry itself: a point in p with an edge to deep.
    assert!(to_dot(&chart).contains("\"p\\i\" -> \"deep\";"));
}

#[test]
fn mermaid_draws_a_default_marker_only_to_the_state_entered_by_default() {
    // Entering p enters a and d2 in the first chart, a and d1 in the second.
    let deep = chart_in(
        r#"<state id="p" initial="d2"><state id="a"><state id="d1"/><state id="d2"/></state></state>"#,
        "p",
    );
    let child = chart_in(
        r#"<state id="p" initial="a"><state id="a"><state id="d1"/><state id="d2"/></state></state>"#,
        "p",
    );
    let (deep, child) = (to_mermaid(&deep), to_mermaid(&child));
    assert_ne!(deep, child);
    assert_eq!(
        child,
        "stateDiagram-v2\n  state p {\n    state a {\n      d1\n      d2\n      [*] --> d1\n    }\n    [*] --> a\n  }\n  [*] --> p\n"
    );
    assert_eq!(
        deep,
        "stateDiagram-v2\n  state p {\n    state a {\n      d1\n      d2\n      [*] --> d1\n    }\n    [*] --> a\n    note right of a : initial d2\n  }\n  [*] --> p\n"
    );
}

#[test]
fn mermaid_default_marker_is_left_out_when_the_initial_names_no_state() {
    // A marker to a name that no state has would draw that name as a state
    // inside the block.
    for initial in ["x y", "ghost"] {
        let p = State::compound("p", initial, vec![State::atomic("a")]);
        let diagram = to_mermaid(&Statechart::new("p", vec![p]));
        assert_eq!(
            diagram,
            "stateDiagram-v2\n  state p {\n    a\n  }\n  [*] --> p\n"
        );
    }
    // When a transition names it too, it is a state of the top level, and
    // no line of the block names it.
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "x y"));
    let p = State::compound("p", "x y", vec![a]);
    let diagram = to_mermaid(&Statechart::new("p", vec![p]));
    assert_eq!(
        diagram,
        "stateDiagram-v2\n  state \"x y\" as s0\n  state p {\n    a\n  }\n  [*] --> p\n  a --> s0 : go\n"
    );
}

#[test]
fn dot_draws_no_default_entry_point_to_a_state_outside_or_missing() {
    let outside = StatechartBuilder::new("p")
        .compound("p", "q", |p| p.state("a", |_| {}))
        .state("q", |_| {})
        .build();
    let missing = StatechartBuilder::new("p")
        .compound("p", "ghost", |p| p.state("a", |_| {}))
        .build();
    for chart in [outside, missing] {
        let dot = to_dot(&chart);
        assert!(!dot.contains("\"p\\i\""), "{dot}");
    }
}

#[test]
fn mermaid_default_marker_skips_a_history_first_child() {
    let chart = chart_in(
        r#"<state id="c"><history id="h"/><state id="a"/><state id="b"/></state>"#,
        "c",
    );
    let diagram = to_mermaid(&chart);
    let (direct, _) = block(&diagram, "c");
    assert!(direct.contains(&"[*] --> a"), "{diagram}");
    assert!(!direct.contains(&"[*] --> h"), "{diagram}");
}

#[test]
fn mermaid_default_marker_is_left_out_when_the_initial_names_a_state_of_another_block() {
    // The initial of p names q, a state of the top level. Naming q in the
    // block of p would move q into p, so the marker is left out, and q is
    // declared at the top level.
    let chart = StatechartBuilder::new("p")
        .compound("p", "q", |p| p.state("a", |_| {}))
        .state("q", |_| {})
        .build();
    let diagram = to_mermaid(&chart);
    let (direct, nested) = block(&diagram, "p");
    assert!(
        !direct.iter().chain(&nested).any(|l| l.contains("q")),
        "{diagram}"
    );
    assert!(diagram.contains("\n  q\n"), "{diagram}");
}

/// The words of Mermaid's stateDiagram lexer (mermaid 11.9.0) that a plain
/// id must not be written as, in any letter case: one test entry each.
const MERMAID_KEYWORDS: [&str; 14] = [
    "accDescr",
    "accTitle",
    "as",
    "class",
    "classDef",
    "click",
    "default",
    "hide",
    "href",
    "note",
    "scale",
    "state",
    "stateDiagram",
    "style",
];

/// The names of the properties every JavaScript object inherits from
/// `Object.prototype` (ECMA-262, 16th edition, section 20.1.3): one test
/// entry each. A state id that is one of them is never written as it is.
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

/// Whether a token may stand as an identifier in a diagram: a plain token
/// that is no keyword, holds no `direction` and is no identifier Mermaid
/// makes itself, in any letter case, and no name of `OBJECT_PROTOTYPE_NAMES`.
fn mermaid_raw_identifier(token: &str) -> bool {
    let lower = token.to_ascii_lowercase();
    is_identifier(token)
        && !OBJECT_PROTOTYPE_NAMES.contains(&token)
        && !MERMAID_KEYWORDS
            .iter()
            .any(|k| k.eq_ignore_ascii_case(token))
        && !lower.contains("direction")
        && lower != "root"
        && !lower.ends_with("_start")
        && !lower.ends_with("_end")
}

/// The identifiers a diagram line names, outside its quoted label and its
/// edge text, without the words of the line's own form.
fn mermaid_identifiers_of_line(line: &str) -> Vec<&str> {
    let t = line.trim();
    if let Some(rest) = t.strip_prefix("state \"") {
        return rest
            .rsplit_once("\" as ")
            .map(|(_, i)| i)
            .into_iter()
            .collect();
    }
    if let Some(ident) = t
        .strip_prefix("state ")
        .and_then(|r| r.strip_suffix(" {").or_else(|| r.strip_suffix(" [[fork]]")))
    {
        return vec![ident];
    }
    if let Some(rest) = t.strip_prefix("note right of ") {
        return rest.split(" : ").next().into_iter().collect();
    }
    if let Some((src, rest)) = t.split_once(" --> ") {
        return vec![src, rest.split(" : ").next().unwrap_or(rest)];
    }
    match t {
        "}" | "--" | "" => Vec::new(),
        other => vec![other],
    }
}

#[test]
fn mermaid_keyword_ids_are_aliased() {
    for keyword in MERMAID_KEYWORDS {
        for id in [
            keyword.to_string(),
            keyword.to_ascii_lowercase(),
            keyword.to_ascii_uppercase(),
        ] {
            // As a top-level target, as a child in a compound, and as a
            // compound with a child.
            let top = chart_of(&["a", &id], &[("a", "go", &id)]);
            let mut child = State::atomic(id.as_str());
            child.transitions.push(Transition::new("go", "b"));
            let nested = Statechart::new(
                "p",
                vec![State::compound(
                    "p",
                    id.as_str(),
                    vec![child, State::atomic("b")],
                )],
            );
            let mut inner = State::compound(id.as_str(), "c", vec![State::atomic("c")]);
            inner.transitions.push(Transition::new("go", "a"));
            let compound = Statechart::new(id.as_str(), vec![inner, State::atomic("a")]);
            for chart in [top, nested, compound] {
                let diagram = to_mermaid(&chart);
                assert_ne!(identifier_of(&diagram, &id), id, "{diagram}");
                for line in diagram.lines().skip(1) {
                    for ident in mermaid_identifiers_of_line(line) {
                        assert!(
                            !ident.eq_ignore_ascii_case(keyword),
                            "{keyword} stands outside a label in {line:?}\n{diagram}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn mermaid_ids_that_name_a_property_of_every_javascript_object_are_aliased() {
    for name in OBJECT_PROTOTYPE_NAMES {
        // As a top-level state and target, as a child in a compound state
        // and its initial, and as a compound state with a child, a
        // transition to itself and a transition with several targets.
        let top = chart_of(&["a", name], &[("a", "go", name), (name, "back", "a")]);
        let mut child = State::atomic(name);
        child.transitions.push(Transition::new("go", "b"));
        let nested = Statechart::new(
            "p",
            vec![State::compound("p", name, vec![child, State::atomic("b")])],
        );
        let mut inner = State::compound(name, "c", vec![State::atomic("c")]);
        inner.transitions.push(Transition::new("again", name));
        inner.transitions.push(transition_to("go", &["a", name]));
        let compound = Statechart::new(name, vec![inner, State::atomic("a")]);
        // A name that only a transition mentions.
        let mentioned = chart_of(&["a"], &[("a", "go", name)]);
        for chart in [top, nested, compound, mentioned] {
            let diagram = to_mermaid(&chart);
            let alias = identifier_of(&diagram, name);
            assert_ne!(alias, name, "{diagram}");
            assert!(mermaid_raw_identifier(&alias), "{alias}\n{diagram}");
            for line in diagram.lines().skip(1) {
                assert!(
                    !mermaid_identifiers_of_line(line).contains(&name),
                    "{name} stands where Mermaid reads an identifier in {line:?}\n{diagram}"
                );
            }
        }
    }
    // The names are JavaScript's, spelled as there: another letter case is
    // another name, and a plain token.
    let chart = chart_of(&["tostring", "Constructor"], &[]);
    let diagram = to_mermaid(&chart);
    assert_eq!(
        diagram,
        "stateDiagram-v2\n  tostring\n  Constructor\n  [*] --> tostring\n"
    );
}

#[test]
fn mermaid_ids_that_mermaid_makes_itself_are_aliased() {
    let root = chart_in(
        r#"<state id="root" initial="a"><state id="a"><transition event="go" target="b"/></state><final id="b"/></state>"#,
        "root",
    );
    let review = chart_in(
        r#"<state id="review" initial="review_start"><state id="review_start"><transition event="go" target="review_end"/></state><final id="review_end"/></state>"#,
        "review",
    );
    for (chart, ids) in [
        (root, &["root"][..]),
        (review, &["review_start", "review_end"][..]),
    ] {
        let diagram = to_mermaid(&chart);
        for id in ids {
            assert_ne!(identifier_of(&diagram, id), *id, "{diagram}");
            for line in diagram.lines() {
                assert!(
                    !mermaid_identifiers_of_line(line).contains(id),
                    "{id} stands outside a label in {line:?}\n{diagram}"
                );
            }
        }
    }
}

#[test]
fn mermaid_output_never_holds_the_word_direction() {
    let bypass = chart_in(
        r#"<state id="pending"><transition event="approve" cond="manager_ok" target="approved"/><transition event="bypass direction LR" target="approved"/></state><final id="approved"/>"#,
        "pending",
    );
    let across_lines = chart_in(
        r#"<state id="pending"><transition event="set_direction" target="lr_review"/></state><state id="lr_review"><transition event="approve" target="approved"/></state><final id="approved"/>"#,
        "pending",
    );
    let plain_ids = chart_in(
        r#"<state id="a"><transition target="direction"/></state><state id="direction"/><state id="LR"><transition event="skip" target="b"/></state><final id="b"/>"#,
        "a",
    );
    let mut guarded = State::atomic("a direction tb");
    guarded.transitions.push(
        Transition::new("x", "b")
            .with_guard("y DIRECTION\nrl")
            .with_delay("Direction"),
    );
    let built = Statechart::new("a direction tb", vec![guarded, State::atomic("b")]);
    // A code that ends in D does not make the word with the text after it.
    let hex = chart_of(&["a", "b"], &[("a", "\rirection LR", "b")]);
    for chart in [bypass, across_lines, plain_ids, built, hex] {
        let diagram = to_mermaid(&chart);
        assert!(
            !diagram.to_ascii_lowercase().contains("direction"),
            "{diagram}"
        );
    }
}

#[test]
fn mermaid_pseudo_state_markers_in_ids_are_encoded() {
    let ids = ["x[[choice]]", "y[[fork]]", "z[[JOIN]]", "w<<fork>>"];
    let chart = chart_of(
        &ids,
        &[
            ("x[[choice]]", "go", "y[[fork]]"),
            ("y[[fork]]", "go", "z[[JOIN]]"),
            ("z[[JOIN]]", "go", "w<<fork>>"),
        ],
    );
    let mut compound = State::compound("p[[choice]]", "c", vec![State::atomic("c")]);
    compound.transitions.push(Transition::new("go", "q"));
    let nested = Statechart::new("p[[choice]]", vec![compound, State::atomic("q")]);
    for (chart, ids) in [(chart, &ids[..]), (nested, &["p[[choice]]"][..])] {
        let diagram = to_mermaid(&chart);
        assert!(
            !diagram.contains("[[") && !diagram.contains("<<"),
            "{diagram}"
        );
        for id in ids {
            assert!(is_identifier(&identifier_of(&diagram, id)), "{diagram}");
        }
    }
}

#[test]
fn mermaid_declarations_never_have_an_empty_label() {
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "\u{7}"));
    a.transitions.push(Transition::new("go", ""));
    let chart = Statechart::new("a", vec![a, State::final_state("\u{7}")]);
    let diagram = to_mermaid(&chart);
    assert!(!diagram.contains("state \"\" as"), "{diagram}");
    // The empty text shows as \(empty), the control character as \x07.
    assert!(
        diagram.contains("state \"\\\\\\(empty\\)\" as "),
        "{diagram}"
    );
    assert!(diagram.contains("state \"\\\\x07\" as "), "{diagram}");
}

#[test]
fn mermaid_control_characters_are_written_visibly() {
    let with = |event: &str| chart_of(&["a", "b"], &[("a", event, "b")]);
    let plain = to_mermaid(&with("go"));
    let control = to_mermaid(&with("go\u{1}"));
    assert_ne!(plain, control);
    assert!(control.contains("a --> b : go#92;x01\n"), "{control}");
    let lines = to_mermaid(&with("a\tb\r\nc\u{7f}\u{85}"));
    assert!(
        lines.contains(" : a#92;x09b#92;x0D#92;x0Ac#92;x7F#92;x85\n"),
        "{lines}"
    );

    let ids = chart_of(&["a", "a\u{1}"], &[("a", "go", "a\u{1}")]);
    let diagram = to_mermaid(&ids);
    assert_eq!(identifier_of(&diagram, "a\u{1}"), "s0", "{diagram}");
    assert!(diagram.contains("state \"a\\\\x01\" as s0"), "{diagram}");
}

#[test]
fn mermaid_draws_the_default_transition_of_a_history_state() {
    let chart = chart_in(
        r#"<state id="main" initial="a"><history id="hist" type="deep"><transition target="b"/></history><state id="a"><transition event="next" target="b"/></state><state id="b"/></state>"#,
        "main",
    );
    let diagram = to_mermaid(&chart);
    let (direct, _) = block(&diagram, "main");
    assert!(direct.contains(&"hist --> b"), "{diagram}");
}

#[test]
fn mermaid_declares_a_history_state_before_its_note() {
    // A note is the one statement of Mermaid's grammar that names a state
    // without giving it a type: a state first named by its note gets no
    // shape, and Mermaid draws its error picture instead of the diagram.
    for (body, initial, history) in [
        (
            r#"<state id="main" initial="a"><history id="hist" type="deep"><transition target="b"/></history><state id="a"><transition event="next" target="b"/></state><state id="b"/></state>"#,
            "main",
            "hist",
        ),
        (
            r#"<state id="c"><history id="h"/><state id="a"/><state id="b"/></state>"#,
            "c",
            "h",
        ),
        (
            r#"<state id="m" initial="a"><history id="h" type="deep"/><state id="a"><transition event="go" target="b"/></state><state id="b"/></state>"#,
            "m",
            "h",
        ),
    ] {
        let diagram = to_mermaid(&chart_in(body, initial));
        let lines: Vec<&str> = diagram.lines().map(str::trim).collect();
        let note = format!("note right of {history} : history");
        let at = lines
            .iter()
            .position(|l| *l == note)
            .unwrap_or_else(|| panic!("no note for {history}\n{diagram}"));
        assert!(
            lines[..at].contains(&history),
            "{history} is first named by its note\n{diagram}"
        );
    }
}

#[test]
fn mermaid_writes_a_compound_or_parallel_state_without_children_as_a_plain_state() {
    // Mermaid cannot draw a block that holds no state: `state c {` directly
    // followed by `}`, or a region divider with nothing after it.
    let compound = Statechart::new("c", vec![State::compound("c", "c", vec![])]);
    assert_eq!(to_mermaid(&compound), "stateDiagram-v2\n  c\n  [*] --> c\n");
    let parallel = Statechart::new("p", vec![State::parallel("p", vec![])]);
    assert_eq!(to_mermaid(&parallel), "stateDiagram-v2\n  p\n  [*] --> p\n");
    // Its transitions are drawn as those of any state.
    let mut c = State::compound("c", "c", vec![]);
    c.transitions.push(Transition::new("go", "c"));
    let looped = Statechart::new("c", vec![c]);
    assert_eq!(
        to_mermaid(&looped),
        "stateDiagram-v2\n  c\n  [*] --> c\n  c --> c : go\n"
    );
}

#[test]
fn mermaid_writes_the_note_of_a_history_state_in_its_block_after_the_state() {
    // The written form of a history state: its declaration and its note in
    // the block of its parent, the default transition with the other
    // transitions. Mermaid draws the note outside that block (the rustdoc
    // of the module says so): no form of a note stays in a block.
    let mut h = State::history("h", scxml::model::HistoryKind::Deep);
    h.transitions.push(Transition::eventless("b"));
    let c = State::compound("c", "a", vec![h, State::atomic("a"), State::atomic("b")]);
    let outside = State::history("top-h", scxml::model::HistoryKind::Shallow);
    let chart = Statechart::new("c", vec![c, outside]);
    assert_eq!(
        to_mermaid(&chart),
        "stateDiagram-v2\n  state c {\n    h\n    note right of h : history\n    a\n    b\n    [*] --> a\n    h --> b\n  }\n  state \"top\\-h\" as s0\n  note right of s0 : history\n  [*] --> c\n"
    );
}

#[test]
fn mermaid_declares_every_state_before_a_line_that_mentions_it() {
    // A transition to a later state, a default marker, the entry, a final
    // state, a history state, a transition from the top level into a later
    // compound state, a target that names no state, and names under an
    // alias.
    let nested = chart_in(
        r#"<state id="a"><transition event="in" target="deep"/><transition event="on" target="b"/></state><state id="b"><transition event="out" target="ghost"/><transition event="odd" target="no-state"/></state><state id="p" initial="q"><history id="h"><transition target="deep"/></history><state id="q"><transition event="go" target="deep"/><transition event="up" target="a"/></state><state id="deep"/><final id="end"/></state><parallel id="x-y"><state id="r1"><state id="r1a"><transition event="cross" target="r2"/></state></state><state id="r2"><final id="r2f"/></state></parallel><final id="done"/>"#,
        "a",
    );
    let entered_deep = chart_in(r#"<state id="p" initial="q"><state id="q"/></state>"#, "q");
    for chart in [nested, entered_deep] {
        assert_mermaid_declares_before_it_mentions(&to_mermaid(&chart));
    }
    for name in EXAMPLES {
        assert_mermaid_declares_before_it_mentions(&to_mermaid(&example(name)));
    }
}

#[test]
fn mermaid_declares_every_state_in_its_parents_block() {
    let chart = chart_in(
        r#"<state id="review" initial="pending"><transition event="escalate" target="escalated"/><state id="pending"><transition event="ok" target="done"/></state><state id="escalated"/></state><final id="done"/>"#,
        "review",
    );
    let diagram = to_mermaid(&chart);
    let (direct, nested) = block(&diagram, "review");
    let names = |l: &str, id: &str| mermaid_identifiers_of_line(l).contains(&id);
    // escalated is declared in the block of review, and done is named in
    // no line of it.
    assert!(direct.iter().any(|l| names(l, "escalated")), "{diagram}");
    assert!(
        !direct.iter().chain(&nested).any(|l| names(l, "done")),
        "{diagram}"
    );
    // The transition from pending to done is written at the top level.
    assert!(diagram.contains("\n  pending --> done : ok\n"), "{diagram}");

    // A state with no transitions at the top level is drawn as well.
    let alone = chart_of(&["a", "b"], &[]);
    let diagram = to_mermaid(&alone);
    assert!(diagram.lines().any(|l| l.trim() == "b"), "{diagram}");

    // Regions of a parallel state are blocks of their own: a transition from
    // one region to another is written at the top level.
    let regions = chart_in(
        r#"<parallel id="p"><state id="r1" initial="a1"><state id="a1"><transition event="cross" target="b1"/></state></state><state id="r2" initial="b1"><state id="b1"/></state></parallel>"#,
        "p",
    );
    let diagram = to_mermaid(&regions);
    assert!(diagram.contains("\n  a1 --> b1 : cross\n"), "{diagram}");
}

/// A chart of the states `a`, `b` and `c` with the given transitions of `a`.
fn chart_with_transitions_of_a(transitions: Vec<Transition>) -> Statechart {
    let mut a = State::atomic("a");
    a.transitions = transitions;
    Statechart::new("a", vec![a, State::atomic("b"), State::atomic("c")])
}

/// A transition with the given event to several targets.
fn transition_to(event: &str, targets: &[&str]) -> Transition {
    Transition {
        targets: targets.iter().map(|t| (*t).into()).collect(),
        ..Transition::new(event, "unused")
    }
}

#[test]
fn mermaid_draws_a_transition_with_several_targets_through_a_fork() {
    // One transition that enters b and c together, against two transitions
    // of which the first enabled one is taken.
    let one = chart_with_transitions_of_a(vec![transition_to("go", &["b", "c"])]);
    let two =
        chart_with_transitions_of_a(vec![Transition::new("go", "b"), Transition::new("go", "c")]);
    assert_eq!(
        to_mermaid(&one),
        "stateDiagram-v2\n  a\n  b\n  c\n  [*] --> a\n  state s0 [[fork]]\n  a --> s0 : go\n  s0 --> b\n  s0 --> c\n"
    );
    assert_eq!(
        to_mermaid(&two),
        "stateDiagram-v2\n  a\n  b\n  c\n  [*] --> a\n  a --> b : go\n  a --> c : go\n"
    );
    // Without an event, guard or delay the two still differ.
    let mut bare = transition_to("unused", &["b", "c"]);
    bare.event = None;
    let one = to_mermaid(&chart_with_transitions_of_a(vec![bare]));
    assert!(
        one.contains("  a --> s0\n  s0 --> b\n  s0 --> c\n"),
        "{one}"
    );

    // The fork takes an identifier that is no name of the diagram and no
    // other fork's: here s0 is a state, s1 the alias of `x y`.
    let chart = StatechartBuilder::new("x y")
        .state("x y", |s| {
            s.on_event_to("go", ["s0", "s2"]);
            s.on_event_to("on", ["s0", "x y"]);
        })
        .state("s0", |_| {})
        .build();
    let diagram = to_mermaid(&chart);
    assert_eq!(
        diagram,
        "stateDiagram-v2\n  s2\n  state \"x y\" as s1\n  s0\n  [*] --> s1\n  state s3 [[fork]]\n  s1 --> s3 : go\n  s3 --> s0\n  s3 --> s2\n  state s4 [[fork]]\n  s1 --> s4 : on\n  s4 --> s0\n  s4 --> s1\n"
    );
    assert_mermaid_declares_before_it_mentions(&diagram);
}

#[test]
fn mermaid_declares_a_fork_in_the_block_of_its_source() {
    // a, in the block of p, goes to b in the same block and to c and d1
    // outside it: the fork and the edges to it and to b are written in the
    // block, the edges to c and d1 at the top level, where naming the fork
    // does not move it.
    let chart = StatechartBuilder::new("p")
        .compound("p", "a", |p| {
            p.state("a", |a| {
                a.on_event_to("go", ["b", "c", "d1"]).set_guard("ok");
            });
            p.state("b", |_| {});
        })
        .state("c", |_| {})
        .parallel("d", |d| {
            d.state("d1", |_| {});
            d.state("d2", |_| {});
        })
        .build();
    let diagram = to_mermaid(&chart);
    assert_eq!(
        diagram,
        "stateDiagram-v2\n  state p {\n    a\n    b\n    [*] --> a\n    state s0 [[fork]]\n    a --> s0 : go #91;ok#93;\n    s0 --> b\n  }\n  c\n  state d {\n    d1\n    --\n    d2\n  }\n  [*] --> p\n  s0 --> c\n  s0 --> d1\n"
    );
    assert_mermaid_declares_before_it_mentions(&diagram);

    // The valid form of the pair: one transition into two regions of a
    // parallel state, against two transitions.
    let regions = |p: &mut CompoundBuilder| {
        p.compound("r1", "x0", |r| {
            r.final_state("x0");
            r.final_state("x1");
        });
        p.compound("r2", "y0", |r| {
            r.final_state("y0");
            r.final_state("y1");
        });
    };
    let fork = StatechartBuilder::new("s")
        .state("s", |s| {
            s.on_event_to("e", ["x1", "y1"]).set_guard("g");
        })
        .parallel("p", regions)
        .build();
    let choice = StatechartBuilder::new("s")
        .state("s", |s| {
            s.on_event("e", "x1").set_guard("g");
            s.on_event("e", "y1").set_guard("g");
        })
        .parallel("p", regions)
        .build();
    assert_ne!(to_mermaid(&fork), to_mermaid(&choice));
    assert_ne!(to_dot(&fork), to_dot(&choice));
}

#[test]
fn mermaid_draws_a_transition_between_a_block_and_a_state_inside_it_through_a_fork() {
    // Mermaid draws no line for an edge that joins a block with a state
    // inside it. Such a transition goes through a fork beside the block:
    // out of the block and into it again. A transition from a block to
    // itself is written as it is; Mermaid draws that one as a loop.
    let mut c = State::atomic("c");
    c.transitions.push(Transition::new("up", "p"));
    let mut p = State::compound("p", "c", vec![c]);
    p.transitions.push(Transition::new("down", "c"));
    p.transitions.push(Transition::new("again", "p"));
    let diagram = to_mermaid(&Statechart::new("p", vec![p]));
    assert_eq!(
        diagram,
        "stateDiagram-v2\n  state p {\n    c\n    [*] --> c\n  }\n  [*] --> p\n  state s0 [[fork]]\n  p --> s0 : down\n  s0 --> c\n  p --> p : again\n  state s1 [[fork]]\n  c --> s1 : up\n  s1 --> p\n"
    );
    assert_mermaid_declares_before_it_mentions(&diagram);
    assert_mermaid_joins_no_block_with_a_state_inside_it(&diagram);

    // Two levels down: the fork stands in the block that holds the state
    // the transition enters, and the edge to it from the deeper state is
    // written at the top level.
    let mut c = State::atomic("c");
    c.transitions.push(Transition::new("up", "p"));
    let p = State::compound("p", "c", vec![c]);
    let g = State::compound("g", "p", vec![p]);
    let diagram = to_mermaid(&Statechart::new("g", vec![g]));
    assert_eq!(
        diagram,
        "stateDiagram-v2\n  state g {\n    state p {\n      c\n      [*] --> c\n    }\n    [*] --> p\n    state s0 [[fork]]\n    s0 --> p\n  }\n  [*] --> g\n  c --> s0 : up\n"
    );
    assert_mermaid_joins_no_block_with_a_state_inside_it(&diagram);

    // Several targets, two of which hold the source, and one inside a
    // region: the fork stands outside the outermost of them.
    let mut c = State::atomic("c");
    c.transitions
        .push(transition_to("all", &["p", "g", "c", "r2"]));
    let p = State::compound("p", "c", vec![c]);
    let r = State::parallel("r", vec![p, State::atomic("r2")]);
    let g = State::compound("g", "r", vec![r]);
    let mut out = State::atomic("out");
    out.transitions.push(Transition::new("in", "c"));
    let mut top = State::compound("top", "g", vec![g]);
    top.transitions.push(transition_to("split", &["c", "r2"]));
    let diagram = to_mermaid(&Statechart::new("top", vec![top, out]));
    assert_mermaid_declares_before_it_mentions(&diagram);
    assert_mermaid_joins_no_block_with_a_state_inside_it(&diagram);
    let (in_top, _) = block(&diagram, "top");
    // The fork of `all` is declared beside g, in the block of top.
    assert!(in_top.contains(&"state s1 [[fork]]"), "{diagram}");
    assert!(in_top.contains(&"s1 --> g"), "{diagram}");
    for line in [
        "  c --> s1 : all",
        "  s1 --> p",
        "  s1 --> c",
        "  s1 --> r2",
    ] {
        assert!(diagram.lines().any(|l| l == line), "{line}\n{diagram}");
    }
    // The fork of `split`, whose source holds its targets, stands beside
    // the source, and a transition from outside into a block is one edge.
    for line in [
        "  state s0 [[fork]]",
        "  top --> s0 : split",
        "  s0 --> c",
        "  s0 --> r2",
        "  out --> c : in",
    ] {
        assert!(diagram.lines().any(|l| l == line), "{line}\n{diagram}");
    }
}

#[test]
fn mermaid_alias_skips_the_names_of_the_chart() {
    // A state named s0.
    let chart = chart_of(&["a:b", "s0"], &[("a:b", "go", "s0")]);
    let diagram = to_mermaid(&chart);
    assert_eq!(identifier_of(&diagram, "a:b"), "s1", "{diagram}");
    assert!(diagram.contains("  s1 --> s0 : go\n"), "{diagram}");
    // States named s0 and s1: the skip moves on more than one step.
    let chart = chart_of(&["a:b", "s0", "s1"], &[("a:b", "go", "s1")]);
    let diagram = to_mermaid(&chart);
    assert_eq!(identifier_of(&diagram, "a:b"), "s2", "{diagram}");
    assert!(diagram.contains("  s2 --> s1 : go\n"), "{diagram}");
    // A name that only a transition mentions counts as well.
    let chart = chart_of(&["a:b", "b"], &[("a:b", "go", "s0")]);
    let diagram = to_mermaid(&chart);
    assert_ne!(identifier_of(&diagram, "a:b"), "s0", "{diagram}");
    assert!(!diagram.contains("s0 --> s0"), "{diagram}");
}

#[test]
fn mermaid_label_encoding_is_exact() {
    // A node's label: a Markdown escape before every ASCII punctuation
    // character, with a code for the ones the lexer reads.
    let chart = chart_of(&["q\"&#;%|>x", "b"], &[("q\"&#;%|>x", "e\tf\r\ng", "b")]);
    let diagram = to_mermaid(&chart);
    assert!(
        diagram.contains("  state \"q\\#34;\\#38;\\#35;\\#59;\\#37;\\#124;\\#62;x\" as s0\n"),
        "{diagram}"
    );
    // An edge text: a code for every ASCII punctuation character, the shown
    // backslash of a control character included.
    assert!(
        diagram.contains("  s0 --> b : e#92;x09f#92;x0D#92;x0Ag\n"),
        "{diagram}"
    );

    let chart = chart_of(
        &["say \"hi\"", "b"],
        &[("say \"hi\"", "a;b:c<d{e}f[g]h", "b")],
    );
    let diagram = to_mermaid(&chart);
    assert!(
        diagram.contains("  state \"say \\#34;hi\\#34;\" as s0\n"),
        "{diagram}"
    );
    assert!(
        diagram.contains(
            "  s0 --> b : a#59;b#58;c#60;d#123;e#125;f#92;u#123;5B#125;g#92;u#123;5D#125;h\n"
        ),
        "{diagram}"
    );

    // White space at either end and outside ASCII is shown as \u{...}.
    let chart = chart_of(&[" a ", "b"], &[(" a ", "\u{FB02}\u{B6} x\u{3000}", "b")]);
    let diagram = to_mermaid(&chart);
    assert!(
        diagram.contains("  state \"\\\\u\\#123;20\\#125;a\\\\u\\#123;20\\#125;\" as s0\n"),
        "{diagram}"
    );
    assert!(
        diagram.contains("  s0 --> b : #64258;#182; x#92;u#123;3000#125;\n"),
        "{diagram}"
    );
}

#[test]
fn mermaid_pairs_its_last_decoding_would_change_are_shown_escaped() {
    // Mermaid decodes `¶ß` into `;` and `ﬂ°` into `&` in the drawn picture.
    let chart = chart_of(
        &["x\u{B6}\u{DF}y", "b"],
        &[("x\u{B6}\u{DF}y", "a\u{FB02}\u{B0}b", "b")],
    );
    let diagram = to_mermaid(&chart);
    assert!(
        diagram.contains("  state \"x\\\\u\\#123;B6\\#125;\u{DF}y\" as s0\n"),
        "{diagram}"
    );
    assert!(
        diagram.contains("  s0 --> b : a#92;u#123;FB02#125;\u{B0}b\n"),
        "{diagram}"
    );
    assert_eq!(identifier_of(&diagram, "x\u{B6}\u{DF}y"), "s0", "{diagram}");
}

#[test]
fn mermaid_shows_no_text_that_its_last_pass_would_take_for_an_arrow_attribute() {
    // Mermaid's last pass over the drawn picture replaces every
    // `marker-end="url(<address>#` by `marker-end="url(#`, in a drawn text
    // too: the first text below would be shown as the second.
    let with_address = "marker-end=\"url(x#";
    let without = "marker-end=\"url(#";
    let mut a = State::atomic(with_address);
    a.transitions.push(
        Transition::new(with_address, without)
            .with_guard(with_address)
            .with_delay("see marker-end=\"url(http://x/y?z=1#end"),
    );
    // Parts that only together would make the pattern.
    a.transitions
        .push(Transition::new("marker-end=", without).with_guard("\"url(x#"));
    let p = State::compound(without, with_address, vec![a]);
    let diagram = to_mermaid(&Statechart::new(without, vec![p]));
    let mut texts = 0;
    for line in diagram.lines() {
        let label = line
            .trim()
            .strip_prefix("state \"")
            .and_then(|r| r.rsplit_once("\" as "))
            .map(|(label, _)| label);
        let edge_text = line.split_once(" : ").map(|(_, text)| text);
        for written in label.into_iter().chain(edge_text) {
            let shown = mermaid_shown(written);
            assert!(!shown.contains("marker-end=\""), "{shown:?} in {line:?}");
            texts += 1;
        }
    }
    assert_eq!(texts, 4, "{diagram}");
    assert_eq!(
        declarations(&diagram),
        vec![
            (without.to_string(), "s0".to_string()),
            (with_address.to_string(), "s1".to_string())
        ]
    );
    assert!(
        diagram.contains("    state \"marker\\-end\\=\\\\u\\#123;22\\#125;url\\(x\\#35;\" as s1\n"),
        "{diagram}"
    );
}

#[test]
fn mermaid_empty_text_and_two_quotation_marks_differ() {
    let read = |cond: &str| {
        parse_xml(&format!(
            r#"<scxml xmlns="{SCXML_NS}" version="1.0" initial="a"><state id="a"><transition event="go" cond="{cond}" target="b"/></state><state id="b"/></scxml>"#
        ))
        .unwrap()
    };
    let empty = read("");
    let quotes = read("&quot;&quot;");
    assert_ne!(to_mermaid(&empty), to_mermaid(&quotes));
    let a = chart_of(&["a", "b"], &[("a", "", "b")]);
    let b = chart_of(&["a", "b"], &[("a", "\"\"", "b")]);
    assert_ne!(to_mermaid(&a), to_mermaid(&b));
}

#[test]
fn mermaid_backslash_text_and_control_character_differ() {
    let a = chart_of(&["a", "\\x07"], &[("a", "go\\x01", "\\x07")]);
    let b = chart_of(&["a", "\u{7}"], &[("a", "go\u{1}", "\u{7}")]);
    assert_ne!(to_mermaid(&a), to_mermaid(&b));
    let both = chart_of(&["\u{7}", "\\x07"], &[]);
    let diagram = to_mermaid(&both);
    assert_ne!(
        identifier_of(&diagram, "\u{7}"),
        identifier_of(&diagram, "\\x07")
    );
}

#[test]
fn mermaid_markdown_in_ids_and_texts_is_written_inert() {
    // Ids Markdown would read as emphasis, a rule or a heading are aliased.
    for id in ["_draft_", "___", "#", "*x*", "_x_", "a__b", "a_", "_a"] {
        let chart = chart_of(&[id, "b"], &[(id, "go", "b")]);
        let diagram = to_mermaid(&chart);
        assert_ne!(identifier_of(&diagram, id), id, "{diagram}");
    }
    // Ids with an `_` between letters or digits are written as they are.
    let chart = chart_of(&["kyc_pending", "b"], &[("kyc_pending", "go", "b")]);
    assert_eq!(
        identifier_of(&to_mermaid(&chart), "kyc_pending"),
        "kyc_pending"
    );
    // A guard with emphasis marks, and labels holding Markdown syntax.
    let chart = StatechartBuilder::new("a")
        .state("a", |a| {
            a.on_event("go", "b").set_guard("a*b*c");
        })
        .state("b", |_| {})
        .build();
    let diagram = to_mermaid(&chart);
    assert!(
        diagram.contains("  a --> b : go #91;a#42;b#42;c#93;\n"),
        "{diagram}"
    );
    for text in [
        "#",
        "# x",
        "1. x",
        "- x",
        "> x",
        "[a]: b",
        "`c`",
        "~~s~~",
        "**b**",
        "_draft_",
        "___",
        "www.x.y",
        "a@b.c",
        "<br>",
        "$$x$$",
        "fa:fa-car",
        "a\\*b",
        "    code",
        "marker-end=\"url(x#",
    ] {
        let chart = chart_of(&[text, "b"], &[(text, text, "b")]);
        let diagram = to_mermaid(&chart);
        for line in diagram.lines() {
            if let Some((label, _)) = line
                .trim()
                .strip_prefix("state \"")
                .and_then(|r| r.rsplit_once("\" as "))
            {
                assert!(
                    mermaid_markdown_is_inert(&mermaid_markdown_input(label, true)),
                    "{line:?}"
                );
                assert_eq!(decode_label(label), text);
            }
            if let Some((_, edge_text)) = line.split_once(" : ") {
                assert!(
                    mermaid_markdown_is_inert(&mermaid_markdown_input(edge_text, false)),
                    "{line:?}"
                );
                assert_eq!(
                    decode_edge_text(edge_text),
                    (Some(text.to_string()), None, None)
                );
            }
        }
    }
}

/// Asserts that no transition line of a diagram joins a block with a state
/// declared inside it: Mermaid draws no line for such an edge. A line from a
/// block to itself is drawn, as a loop.
fn assert_mermaid_joins_no_block_with_a_state_inside_it(diagram: &str) {
    let mut open: Vec<&str> = Vec::new();
    let mut around: std::collections::HashMap<&str, Vec<&str>> = std::collections::HashMap::new();
    let mut joined: Vec<(&str, &str, &str)> = Vec::new();
    for line in diagram.lines().skip(1) {
        let t = line.trim();
        if t == "}" {
            open.pop();
        } else if t.starts_with("state \"") || t.ends_with(" [[fork]]") {
            for ident in mermaid_identifiers_of_line(line) {
                around.entry(ident).or_insert_with(|| open.clone());
            }
        } else if let Some(ident) = t.strip_prefix("state ").and_then(|r| r.strip_suffix(" {")) {
            around.entry(ident).or_insert_with(|| open.clone());
            open.push(ident);
        } else if let Some((source, rest)) = t.split_once(" --> ") {
            joined.push((source, rest.split(" : ").next().unwrap_or(rest), line));
        } else if t != "--" && !t.starts_with("note ") {
            around.entry(t).or_insert_with(|| open.clone());
        }
    }
    assert!(open.is_empty(), "{diagram}");
    let holds = |block: &str, inner: &str| around.get(inner).is_some_and(|b| b.contains(&block));
    for (source, target, line) in joined {
        assert!(
            !holds(source, target) && !holds(target, source),
            "{line:?} joins a block with a state inside it\n{diagram}"
        );
    }
}

/// The event, guard and delay of a transition, as an edge text shows them.
type EdgeText = (Option<String>, Option<String>, Option<String>);

/// Every line of a diagram has one of the forms the exporter writes, every
/// identifier is one Mermaid reads as an identifier, every label and edge
/// text decodes to its text and is plain text to Markdown, no two names show
/// alike, and the word `direction` appears nowhere. The edge texts of the
/// diagram are exactly `edges`, each as often as it is listed there: one
/// per transition with an event, a guard or a delay. The diagram declares
/// `forks` forks.
fn assert_mermaid_well_formed(diagram: &str, names: &[String], edges: &[EdgeText], forks: usize) {
    assert!(
        !diagram.to_ascii_lowercase().contains("direction"),
        "{diagram}"
    );
    assert_mermaid_declares_before_it_mentions(diagram);
    assert_mermaid_joins_no_block_with_a_state_inside_it(diagram);
    assert_no_empty_mermaid_block(diagram);
    assert_eq!(
        diagram.lines().filter(|l| l.ends_with(" {")).count(),
        diagram.lines().filter(|l| l.trim() == "}").count(),
        "{diagram}"
    );
    assert_eq!(
        diagram.lines().filter(|l| l.ends_with(" [[fork]]")).count(),
        forks,
        "{diagram}"
    );
    assert!(
        !diagram.contains(|c: char| is_ignorable(c) || is_noncharacter(c)),
        "{diagram:?}"
    );
    // Lexer: no character that ends the token or starts another rule.
    let lexer_ok = |written: &str| {
        // The codes `#<decimal>;` are the entity pass's; the rest must not
        // hold what ends the token or starts another rule.
        let mut text = String::new();
        let mut rest = written;
        while let Some(c) = rest.chars().next() {
            if let Some((_, after)) = mermaid_code(rest) {
                rest = after;
            } else {
                text.push(c);
                rest = &rest[c.len_utf8()..];
            }
        }
        !text.contains([
            '"', '<', '>', '%', ':', ';', '{', '}', '|', '&', '[', ']', '\u{FB02}', '\u{B6}',
        ]) && !text.contains(char::is_control)
            && !written.starts_with(char::is_whitespace)
            && !written.ends_with(char::is_whitespace)
    };
    let mut declared = std::collections::HashMap::new();
    let mut shown_edges: Vec<EdgeText> = Vec::new();
    let lines: Vec<&str> = diagram.lines().skip(1).collect();
    for (at, line) in lines.iter().enumerate() {
        let t = line.trim();
        let ok = if let Some(rest) = t.strip_prefix("state \"") {
            match rest.rsplit_once("\" as ") {
                Some((label, ident)) => {
                    let decoded = decode_label(label);
                    assert!(
                        names.contains(&decoded),
                        "{decoded:?} in {line:?}\n{diagram}"
                    );
                    assert!(
                        declared.insert(decoded, ident.to_string()).is_none(),
                        "{line:?} declared twice\n{diagram}"
                    );
                    assert!(
                        !mermaid_shown(label).contains("marker-end=\""),
                        "{line:?}\n{diagram}"
                    );
                    // The title of a block, which the next line opens, is
                    // written with codes only, as an edge text is: Mermaid
                    // draws it without Markdown, so a Markdown escape would
                    // show its backslash. Any other label is a node's.
                    let title = lines
                        .get(at + 1)
                        .is_some_and(|next| next.trim() == format!("state {ident} {{"));
                    let inert = if title {
                        !label.contains('\\')
                            && mermaid_markdown_is_inert(&mermaid_markdown_input(label, false))
                    } else {
                        mermaid_markdown_is_inert(&mermaid_markdown_input(label, true))
                    };
                    !label.is_empty() && lexer_ok(label) && inert && mermaid_raw_identifier(ident)
                }
                None => false,
            }
        } else if let Some(ident) = t
            .strip_prefix("state ")
            .and_then(|r| r.strip_suffix(" {").or_else(|| r.strip_suffix(" [[fork]]")))
        {
            mermaid_raw_identifier(ident)
        } else if let Some(ident) = t
            .strip_prefix("note right of ")
            .and_then(|r| r.strip_suffix(" : history"))
        {
            mermaid_raw_identifier(ident)
        } else if let Some((src, rest)) = t.split_once(" --> ") {
            let (target, label) = match rest.split_once(" : ") {
                Some((target, label)) => (target, Some(label)),
                None => (rest, None),
            };
            if let Some(label) = label {
                let decoded = decode_edge_text(label);
                assert!(
                    edges.contains(&decoded),
                    "{decoded:?} in {line:?}\n{diagram}"
                );
                assert!(
                    !mermaid_shown(label).contains("marker-end=\""),
                    "{line:?}\n{diagram}"
                );
                shown_edges.push(decoded);
            }
            (src == "[*]" || mermaid_raw_identifier(src))
                && (target == "[*]" || mermaid_raw_identifier(target))
                && label.is_none_or(|l| {
                    lexer_ok(l) && mermaid_markdown_is_inert(&mermaid_markdown_input(l, false))
                })
        } else {
            matches!(t, "}" | "--") || mermaid_raw_identifier(t)
        };
        assert!(ok, "malformed line {line:?}\n{diagram}");
    }
    // Every transition with an event, a guard or a delay shows its own
    // text once: were two of them written alike, or one of them twice or
    // not at all, the two lists would differ.
    let mut expected = edges.to_vec();
    expected.sort();
    shown_edges.sort();
    assert_eq!(shown_edges, expected, "{diagram}");
    // Two names never share an identifier.
    let mut idents = std::collections::HashSet::new();
    for name in names {
        let ident = declared.get(name).cloned().unwrap_or_else(|| name.clone());
        if !declared.contains_key(name) {
            assert!(
                mermaid_raw_identifier(name),
                "{name:?} is neither raw nor declared\n{diagram}"
            );
        }
        assert!(
            idents.insert(ident),
            "{name:?} shares an identifier\n{diagram}"
        );
    }
}

/// Ids and texts drawn from what Mermaid, Markdown or the export's own
/// shown forms read as syntax: every ASCII character, backslashes, digits,
/// white space of several kinds, control characters, the pairs Mermaid
/// decodes, keywords, and the export's own escape texts.
fn mermaid_hostile_name() -> impl proptest::strategy::Strategy<Value = String> {
    use proptest::prelude::*;
    prop_oneof![
        "[ -~\\\\\t\n\u{1}\u{7f}\u{85}\u{a0}\u{3000}\u{feff}\u{FB02}\u{B0}\u{B6}\u{DF}_$\u{23F1}\u{26A1}\u{AD}\u{34F}\u{61C}\u{115F}-\u{1160}\u{17B4}-\u{17B5}\u{180B}-\u{180F}\u{200B}-\u{200F}\u{202A}-\u{202E}\u{2060}-\u{206F}\u{3164}\u{FE00}-\u{FE0F}\u{FFA0}\u{FFF0}-\u{FFF8}\u{1BCA0}-\u{1BCA3}\u{1D173}-\u{1D17A}\u{E0000}-\u{E0FFF}\u{FDD0}-\u{FDEF}\u{FFFE}\u{FFFF}\u{1FFFE}\u{10FFFF}]{0,10}",
        prop::sample::select(vec![
            "note",
            "State",
            "as",
            "root",
            "x_start",
            "s0",
            "s1",
            "direction",
            "LR",
            "a direction tb",
            "[[choice]]",
            "<<fork>>",
            "%%{init: {}}%%",
            "",
            "\"\"",
            "accTitle",
            "\\(empty)",
            "\\x07",
            "\u{7}",
            "\\u{20}",
            " ",
            " a",
            "a  b",
            "fa:fa-car",
            "$$x$$",
            "_x_",
            "*x*",
            "___",
            "#",
            "www.x.y",
            "a@b.c",
            "1. x",
            "- x",
            "> x",
            "[a]: b",
            "`c`",
            "~~s~~",
            "<br>",
            "&amp;",
            "#35;",
            "x\u{B6}\u{DF}y",
            "a\u{FB02}\u{B0}b",
            "kyc_pending",
            "constructor",
            "toString",
            "__proto__",
            "\\\\",
            "\\",
            "marker-end=\"url(x#",
            "marker-end=",
            "\"url(#",
        ])
        .prop_map(String::from),
    ]
}

proptest::proptest! {
    // A failing case is reported in the test output; nothing is written
    // beside the test file.
    #![proptest_config(proptest::test_runner::Config {
        failure_persistence: None,
        ..proptest::test_runner::Config::default()
    })]

    #[test]
    fn mermaid_output_is_well_formed_for_any_ids_and_events(
        ids in proptest::collection::vec(mermaid_hostile_name(), 1..7),
        shapes in proptest::collection::vec(0u8..9, 7),
        transitions in proptest::collection::vec(
            (
                0usize..64,
                proptest::collection::vec(0usize..64, 1..4),
                proptest::option::weighted(0.8, mermaid_hostile_name()),
                proptest::option::of(mermaid_hostile_name()),
                proptest::option::of(mermaid_hostile_name()),
            ),
            0..6,
        ),
    ) {
        let mut seen = std::collections::HashSet::new();
        let ids: Vec<String> = ids.into_iter().filter(|id| seen.insert(id.clone())).collect();
        // The states, in the order of the ids: a compound or a parallel
        // state takes the next two ids as its children, and the others are
        // final, history or atomic states.
        let mut states: Vec<State> = Vec::new();
        let mut next = 0;
        while next < ids.len() {
            let id = ids[next].as_str();
            let children: Vec<State> = match shapes[next] {
                0 | 1 => ids[next + 1..]
                    .iter()
                    .take(2)
                    .map(|child| State::atomic(child.as_str()))
                    .collect(),
                _ => Vec::new(),
            };
            let taken = children.len();
            let first = children.first().map(|child| child.id.clone());
            states.push(match (shapes[next], first) {
                (0, Some(first)) => State::compound(id, first, children),
                (1, Some(_)) => State::parallel(id, children),
                (2, _) => State::final_state(id),
                (3, _) => State::history(id, scxml::model::HistoryKind::Shallow),
                _ => State::atomic(id),
            });
            next += 1 + taken;
        }
        let mut edges = Vec::new();
        let mut forks = 0;
        for (source, targets, event, guard, delay) in &transitions {
            let targets: Vec<&str> = targets.iter().map(|t| ids[t % ids.len()].as_str()).collect();
            let mut t = transition_to("unused", &targets);
            t.event = event.as_deref().map(Into::into);
            t.guard = guard.as_deref().map(Into::into);
            t.delay = delay.as_deref().map(Into::into);
            let source = ids[source % ids.len()].as_str();
            let state = states
                .iter_mut()
                .flat_map(|s| {
                    if s.id == source {
                        vec![s]
                    } else {
                        s.children.iter_mut().collect()
                    }
                })
                .find(|s| s.id == source);
            let Some(state) = state else {
                panic!("no state {source:?}");
            };
            state.transitions.push(t);
            if event.is_some() || guard.is_some() || delay.is_some() {
                edges.push((event.clone(), guard.clone(), delay.clone()));
            }
            // A fork for several targets, and for a transition between a
            // state with children and one of them.
            let child_of = |parent: &str, child: &str| {
                states
                    .iter()
                    .any(|s| s.id == parent && s.children.iter().any(|c| c.id == child))
            };
            let across = targets
                .iter()
                .any(|target| child_of(source, target) || child_of(target, source));
            forks += usize::from(targets.len() > 1 || across);
        }
        let chart = Statechart::new(ids[0].as_str(), states);
        assert_mermaid_well_formed(&to_mermaid(&chart), &ids, &edges, forks);
    }
}

#[test]
fn mermaid_writes_the_title_of_a_block_with_codes_and_the_label_of_a_node_with_escapes() {
    // Mermaid draws the title of a block without Markdown and the label of
    // a node through it: a `*` is a code in the one and an escape in the
    // other.
    let block = StatechartBuilder::new("a*b")
        .compound("a*b", "x", |c| c.state("x", |_| {}))
        .build();
    let diagram = to_mermaid(&block);
    assert!(
        diagram.contains("  state \"a#42;b\" as s0\n  state s0 {\n"),
        "{diagram}"
    );
    let regions = StatechartBuilder::new("a*b")
        .parallel("a*b", |p| {
            p.state("x", |_| {});
            p.state("y", |_| {});
        })
        .build();
    let diagram = to_mermaid(&regions);
    assert!(
        diagram.contains("  state \"a#42;b\" as s0\n  state s0 {\n"),
        "{diagram}"
    );
    // A leaf state, and a compound state without children, which is drawn
    // as a node (built from the model, as the builder builds no compound
    // state without children).
    for node in [State::atomic("a*b"), State::compound("a*b", "x", vec![])] {
        let diagram = to_mermaid(&Statechart::new("a*b", vec![node]));
        assert!(
            diagram.contains("  state \"a\\*b\" as s0\n  [*] --> s0\n"),
            "{diagram}"
        );
    }
}

// ── The DOT start node ──────────────────────────────────────────────────

fn start_node(dot: &str) -> &str {
    dot.lines()
        .find(|l| l.contains("[shape=point"))
        .and_then(|l| l.split_whitespace().next())
        .unwrap_or_else(|| panic!("no start node\n{dot}"))
}

#[test]
fn dot_start_node_never_collides_with_a_state() {
    let named = chart_of(&["__start", "__start_"], &[("__start", "go", "__start_")]);
    let dot = to_dot(&named);
    let start = start_node(&dot);
    assert!(
        start != "__start" && start != "__start_" && start != "\"__start\"",
        "{dot}"
    );
    assert!(dot.contains(&format!("  {start} -> \"__start\";")), "{dot}");
    assert!(dot.contains("\"__start\" [shape=box"), "{dot}");

    let plain = chart_of(&["a", "b"], &[("a", "go", "b")]);
    assert_eq!(start_node(&to_dot(&plain)), "__start");
}

#[test]
fn dot_start_node_avoids_targets_and_the_initial() {
    // A target that names no state.
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "__start"));
    let target = Statechart::new("a", vec![a]);
    assert_eq!(start_node(&to_dot(&target)), "__start_");
    // An initial that names no state.
    let initial = Statechart::new("__start", vec![State::atomic("a")]);
    assert_eq!(start_node(&to_dot(&initial)), "__start_");
}

/// The names of the nodes a DOT graph declares, as written between quotes.
fn dot_node_names(dot: &str) -> Vec<&str> {
    dot.lines()
        .filter_map(|l| l.trim().strip_prefix('"'))
        .filter_map(|l| l.split_once("\" [shape="))
        .map(|(name, _)| name)
        .collect()
}

#[test]
fn dot_ids_that_differ_by_a_control_character_stay_distinct() {
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("x", "b"));
    let mut a7 = State::atomic("a\u{7}");
    a7.transitions.push(Transition::new("y", "c"));
    let chart = Statechart::new(
        "a",
        vec![a, a7, State::final_state("b"), State::final_state("c")],
    );
    let dot = to_dot(&chart);
    let names = dot_node_names(&dot);
    assert!(names.contains(&"a") && names.contains(&"a\\x07"), "{dot}");
    // The label shows the control character as \x07.
    assert!(dot.contains("label=\"a\\\\x07\""), "{dot}");
    assert!(dot.contains("\"a\\x07\" -> \"c\""), "{dot}");

    let chart = Statechart::new(
        "p",
        vec![
            State::compound("p", "c1", vec![State::atomic("c1")]),
            State::compound("p\u{1}", "c2", vec![State::atomic("c2")]),
        ],
    );
    let dot = to_dot(&chart);
    assert_eq!(dot.matches("subgraph \"cluster_p\" {").count(), 1, "{dot}");
    assert_eq!(
        dot.matches("subgraph \"cluster_p\\x01\" {").count(),
        1,
        "{dot}"
    );
}

#[test]
fn dot_start_node_avoids_an_id_that_differs_by_a_control_character() {
    for chart in [
        StatechartBuilder::new("a")
            .state("a", |_| {})
            .state("__start\u{1}", |_| {})
            .build(),
        StatechartBuilder::new("__start\u{7}")
            .final_state("__start\u{7}")
            .build(),
    ] {
        let dot = to_dot(&chart);
        let start = start_node(&dot);
        let names = dot_node_names(&dot);
        assert!(!names.contains(&start), "{dot}");
        assert!(!dot.contains("\"__start\" [shape="), "{dot}");
    }
}

#[test]
fn dot_names_of_distinct_ids_are_distinct() {
    let ids = [
        "a", "a\u{7}", "a\\x07", "a\\", "a\\\\", "a\"", "a\\\"", "\u{1}", "", "\\", "a\n", "a\\n",
        "a\u{85}", "a\u{7f}",
    ];
    let chart = chart_of(&ids, &[]);
    let dot = to_dot(&chart);
    let names = dot_node_names(&dot);
    assert_eq!(names.len(), ids.len(), "{dot}");
    let mut seen = std::collections::HashSet::new();
    for name in &names {
        // Graphviz reads \" in a quoted name as a quotation mark.
        assert!(
            seen.insert(name.replace("\\\"", "\"")),
            "{name} twice\n{dot}"
        );
        assert!(!name.contains(|c: char| c.is_control()), "{dot:?}");
    }
}

#[test]
fn dot_names_do_not_start_with_a_percent_sign() {
    // Graphviz takes a name that starts with `%` for one of the names it
    // makes itself, and calls the node something else in what it writes: a
    // `%` at the start of a name is written `\%`. Labels are not names.
    let ids = ["%", "%a", "a%b", "\\%a", "%3", "%%"];
    let dot = to_dot(&chart_of(&ids, &[("%", "go", "%missing")]));
    let names: Vec<&str> = dot_node_names(&dot);
    assert_eq!(
        names,
        ["\\%", "\\%a", "a%b", "\\\\%a", "\\%3", "\\%%"],
        "{dot}"
    );
    for (id, name) in ids.iter().zip(&names) {
        let label = if *id == "\\%a" { "\\\\\\\\%a" } else { *id };
        assert!(
            dot.contains(&format!("\"{name}\" [shape=box, style=filled, fillcolor=\"#4A90D9\", fontcolor=white, label=\"{label}\"];")),
            "{id}\n{dot}"
        );
    }
    for line in [
        "  __start -> \"\\%\";",
        "  \"\\%\" -> \"\\%missing\" [label=\"go\"];",
        "  \"\\%missing\" [label=\"%missing\"];",
    ] {
        assert!(dot.lines().any(|l| l == line), "{line}\n{dot}");
    }
    assert!(
        !dot.lines().any(|l| l.trim_start().starts_with("\"%")),
        "{dot}"
    );

    // A compound state: its cluster, its anchor and its default-entry point.
    let mut p = State::compound("%p", "%c", vec![State::atomic("%c")]);
    p.transitions.push(transition_to("go", &["%c", "%p"]));
    let dot = to_dot(&Statechart::new("%p", vec![p]));
    for line in [
        "  __start -> \"\\%p\\@\" [lhead=\"cluster_\\%p\"];",
        "  subgraph \"cluster_\\%p\" {",
        "    label=\"%p\";",
        "    \"\\%p\\i\" -> \"\\%c\";",
        "  \"\\%p\\f0\" [shape=point, width=0.1, height=0.1];",
        "  \"\\%p\\@\" -> \"\\%p\\f0\" [label=\"go\", ltail=\"cluster_\\%p\"];",
        "  \"\\%p\\f0\" -> \"\\%p\\@\" [lhead=\"cluster_\\%p\"];",
    ] {
        assert!(dot.lines().any(|l| l == line), "{line}\n{dot}");
    }
    assert!(
        !dot.lines().any(|l| l.trim_start().starts_with("\"%")),
        "{dot}"
    );
}

/// A chart whose transitions run in a circle through two clusters and a
/// state outside them: the parallel state b goes to a1 inside a, a goes to
/// x, and x goes to b1 inside b and to a1; b1 goes to its parent. Ranking
/// cluster by cluster, Graphviz 15.1 fails on the DOT text of this chart
/// ("trouble in init_rank") and loses edges.
fn chart_with_a_circle_through_two_clusters() -> Statechart {
    let mut b1 = State::atomic("b1");
    b1.transitions.push(Transition::eventless("b"));
    let mut b = State::parallel("b", vec![b1]);
    b.transitions.push(Transition::eventless("a1"));
    let mut a = State::compound("a", "a1", vec![State::atomic("a1")]);
    a.transitions.push(Transition::new("go", "x"));
    let mut x = State::atomic("x");
    x.transitions.push(Transition::eventless("b1"));
    x.transitions.push(Transition::eventless("a1"));
    Statechart::new("b", vec![b, a, x])
}

#[test]
fn dot_asks_graphviz_for_one_ranking_of_the_whole_graph() {
    let dot = to_dot(&chart_with_a_circle_through_two_clusters());
    assert!(
        dot.starts_with(
            "digraph statechart {\n  rankdir=TB;\n  node [fontname=\"Helvetica\", fontsize=11];\n  edge [fontname=\"Helvetica\", fontsize=9];\n  compound=true;\n  newrank=true;\n\n"
        ),
        "{dot}"
    );
}

/// The lines of the cluster of a composite state, nested clusters included.
fn dot_cluster<'a>(dot: &'a str, id: &str) -> Vec<&'a str> {
    let opening = format!("subgraph \"cluster_{id}\" {{");
    let mut lines = dot.lines().skip_while(|l| l.trim() != opening);
    assert!(lines.next().is_some(), "no cluster for {id}\n{dot}");
    let mut depth = 1usize;
    let mut out = Vec::new();
    for line in lines {
        let t = line.trim();
        if t == "}" {
            depth -= 1;
            if depth == 0 {
                return out;
            }
        } else if t.ends_with(" {") {
            depth += 1;
        }
        out.push(t);
    }
    panic!("unclosed cluster {id}\n{dot}");
}

#[test]
fn dot_composite_states_are_drawn_once() {
    let mut p = State::compound("p", "c", vec![State::atomic("c")]);
    p.transitions.push(Transition::new("done", "z"));
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "p"));
    let chart = Statechart::new("p", vec![p, State::final_state("z"), a]);
    let dot = to_dot(&chart);
    // No edge names the compound state as a node: its edges end at the
    // boundary of its cluster.
    assert!(
        !dot.contains("\"p\" ->") && !dot.contains("-> \"p\""),
        "{dot}"
    );
    assert!(!dot.contains("\"p\" ["), "{dot}");
    assert!(dot.contains("ltail=\"cluster_p\""), "{dot}");
    assert_eq!(dot.matches("lhead=\"cluster_p\"").count(), 2, "{dot}");
}

#[test]
fn dot_edges_do_not_pull_their_ends_into_a_cluster() {
    let chart = chart_in(
        r#"<state id="review" initial="pending"><transition event="escalate" target="escalated"/><state id="pending"><transition event="ok" target="done"/></state><state id="escalated"/></state><final id="done"/>"#,
        "review",
    );
    let dot = to_dot(&chart);
    let cluster = dot_cluster(&dot, "review");
    assert!(!cluster.iter().any(|l| l.contains("\"done\"")), "{dot}");
    assert!(
        cluster
            .iter()
            .any(|l| l.starts_with("\"escalated\" [shape=")),
        "{dot}"
    );
    assert!(
        dot.contains("\n  \"pending\" -> \"done\" [label=\"ok\"];\n"),
        "{dot}"
    );
}

#[test]
fn dot_a_node_only_a_transition_names_is_labelled_by_its_name() {
    // A target and an initial that name no state. Graphviz draws a node
    // without a label from its name, and in a label it drops the backslash
    // of an escape it does not know, so the name `x\x07` would be drawn
    // `xx07`. Each such node gets a label of its own, where `\\x07` is drawn
    // `\x07` and `\\\\` is drawn `\\`.
    let mut chart = chart_of(&["a"], &[("a", "go", "x\u{7}"), ("a", "back", "y\\z")]);
    chart.initial = vec!["i\u{1b}".into()];
    let dot = to_dot(&chart);
    for line in [
        "  \"x\\x07\" [label=\"x\\\\x07\"];",
        "  \"y\\\\z\" [label=\"y\\\\\\\\z\"];",
        "  \"i\\x1B\" [label=\"i\\\\x1B\"];",
    ] {
        assert!(dot.lines().any(|l| l == line), "{line}\n{dot}");
    }
    assert!(dot.contains("\"a\" -> \"x\\x07\" [label=\"go\"];"), "{dot}");
}

#[test]
fn dot_labels_of_a_backslash_text_and_a_control_character_differ() {
    let chart = Statechart::new(
        "a\u{7}",
        vec![State::atomic("a\u{7}"), State::atomic("a\\x07")],
    );
    let dot = to_dot(&chart);
    // The control character is drawn \x07, the backslash \\ (written \\\\).
    assert!(dot.contains("label=\"a\\\\x07\""), "{dot}");
    assert!(dot.contains("label=\"a\\\\\\\\x07\""), "{dot}");
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("\u{7}", "b"));
    a.transitions.push(Transition::new("\\x07", "b"));
    let dot = to_dot(&Statechart::new("a", vec![a, State::atomic("b")]));
    assert!(dot.contains("[label=\"\\\\x07\"]"), "{dot}");
    assert!(dot.contains("[label=\"\\\\\\\\x07\"]"), "{dot}");
}

#[test]
fn dot_labels_write_an_ampersand_as_an_entity() {
    // Graphviz decodes HTML entities in a label, so `&amp;` and `&` would
    // draw alike.
    let chart = chart_of(&["&", "&amp;"], &[]);
    let dot = to_dot(&chart);
    assert!(dot.contains("label=\"&amp;\""), "{dot}");
    assert!(dot.contains("label=\"&amp;amp;\""), "{dot}");
}

/// The text of the first `label="..."` of a DOT line, as written: up to
/// the first quotation mark that no backslash pairs with.
fn dot_label(line: &str) -> &str {
    let start = line
        .find("label=\"")
        .unwrap_or_else(|| panic!("no label in {line:?}"))
        + "label=\"".len();
    let mut paired = false;
    for (i, c) in line[start..].char_indices() {
        match c {
            _ if paired => paired = false,
            '\\' => paired = true,
            '"' => return &line[start..start + i],
            _ => {}
        }
    }
    panic!("unclosed label in {line:?}")
}

/// The lines Graphviz draws for a label as written in DOT, by the three
/// steps of its label handling: its lexer turns `\"` into `"` and keeps
/// every other backslash; it decodes entities, of which the export writes
/// `&amp;` only; and it draws a backslash pair as its second character, or
/// starts a new line for `\n`. A model for the tests of this file; the
/// script scripts/dot_oracle.py checks the same forms against Graphviz
/// itself.
fn dot_drawn(written: &str) -> Vec<String> {
    let mut read = String::new();
    let mut chars = written.chars();
    while let Some(c) = chars.next() {
        if c != '\\' {
            read.push(c);
            continue;
        }
        match chars.next() {
            Some('"') => read.push('"'),
            Some(other) => {
                read.push('\\');
                read.push(other);
            }
            None => panic!("{written:?} ends in a backslash without its pair"),
        }
    }
    assert_eq!(
        read.matches('&').count(),
        read.matches("&amp;").count(),
        "an ampersand that is no &amp; in {written:?}"
    );
    let decoded = read.replace("&amp;", "&");
    let mut lines = vec![String::new()];
    let mut chars = decoded.chars();
    while let Some(c) = chars.next() {
        let line = lines.last_mut().expect("there is always a line");
        if c != '\\' {
            line.push(c);
            continue;
        }
        match chars.next() {
            Some('n') => lines.push(String::new()),
            Some(other) => line.push(other),
            None => panic!("{written:?} ends in a backslash without its pair"),
        }
    }
    lines
}

/// The event, guard, delay and quorum of a drawn DOT edge label. A raw `[`
/// opens the guard, the next raw `]` closes it, a raw `⏱` starts the delay
/// and a raw `⚡` the quorum; each part shows those characters as `\u{...}`.
fn decode_dot_edge_label(
    drawn: &str,
) -> (Option<String>, Option<String>, Option<String>, Option<u32>) {
    let cut = |text: &str| text.strip_suffix(' ').unwrap_or(text).to_string();
    let (rest, quorum) = match drawn.split_once('\u{26A1}') {
        Some((rest, quorum)) => (cut(rest), Some(quorum.parse().expect("a number"))),
        None => (drawn.to_string(), None),
    };
    let (rest, delay) = match rest.split_once('\u{23F1}') {
        Some((rest, delay)) => (cut(rest), Some(mermaid_unshow(delay))),
        None => (rest, None),
    };
    let (event, guard) = match rest.split_once('[') {
        Some((event, guard)) => {
            let guard = guard.strip_suffix(']').expect("a closed guard");
            (cut(event), Some(mermaid_unshow(guard)))
        }
        None => (rest, None),
    };
    let event = (!event.is_empty()).then(|| mermaid_unshow(&event));
    (event, guard, delay, quorum)
}

#[test]
fn dot_labels_show_the_empty_text_and_white_space_in_a_visible_form() {
    // Graphviz draws nothing for an empty label, trims nothing but draws
    // the second of two spaces as U+00A0 in its SVG: the empty text and
    // white space other than one space between two other characters are
    // written in a visible form.
    for (id, written) in [
        ("", "\\\\(empty)"),
        (" ", "\\\\u{20}"),
        (" a", "\\\\u{20}a"),
        ("a ", "a\\\\u{20}"),
        ("a  b", "a\\\\u{20}\\\\u{20}b"),
        ("a b c", "a b c"),
        ("a\u{A0}b", "a\\\\u{A0}b"),
        ("a \u{A0}b", "a\\\\u{20}\\\\u{A0}b"),
        ("\u{3000}", "\\\\u{3000}"),
        ("a\u{2003}b", "a\\\\u{2003}b"),
        ("a\u{2028}b", "a\\\\u{2028}b"),
    ] {
        let dot = to_dot(&chart_of(&[id], &[]));
        let line = dot
            .lines()
            .find(|l| l.contains("[shape=box"))
            .unwrap_or_else(|| panic!("{dot}"));
        assert_eq!(dot_label(line), written, "{id:?}\n{dot}");
    }

    // In an edge label and in an action's argument and name as well.
    let mut a = State::atomic("a");
    a.on_entry.push(Action::log(Some("".into()), None));
    a.on_exit.push(Action::custom(""));
    a.on_exit.push(Action::raise(" x "));
    a.transitions
        .push(Transition::new("", "b").with_guard("").with_delay(""));
    a.transitions.push(
        Transition::new("a ", "b")
            .with_guard(" a")
            .with_delay("a  b"),
    );
    let dot = to_dot(&Statechart::new("a", vec![a, State::atomic("b")]));
    for written in [
        "a\\nentry/ log(\\\\(empty))\\nexit/ \\\\(empty), raise(\\\\u{20}x\\\\u{20})",
        "\\\\(empty) [\\\\(empty)] \u{23F1}\\\\(empty)",
        "a\\\\u{20} [\\\\u{20}a] \u{23F1}a\\\\u{20}\\\\u{20}b",
    ] {
        assert!(
            dot.lines()
                .any(|l| l.contains("label=\"") && dot_label(l) == written),
            "{written}\n{dot}"
        );
    }
    // The empty label of a log action differs from a log action without one.
    let with = |label: Option<&str>| {
        let mut a = State::atomic("a");
        a.on_entry.push(Action::log(label.map(Into::into), None));
        to_dot(&Statechart::new("a", vec![a]))
    };
    assert_ne!(with(Some("")), with(None));
}

#[test]
fn dot_labels_draw_every_hostile_text_one_to_one() {
    // What Graphviz draws for each written label, by the model of its
    // label handling, decodes to the text itself: as an id, and as the
    // event, the guard and the delay of a transition.
    let texts = dot_hostile_texts();
    for text in &texts {
        let mut a = State::atomic(text.as_str());
        a.transitions.push(
            Transition::new(text.as_str(), "z")
                .with_guard(text.as_str())
                .with_delay(text.as_str())
                .with_quorum(2),
        );
        let dot = to_dot(&Statechart::new("z", vec![a, State::atomic("z")]));
        let node = dot
            .lines()
            .find(|l| l.contains("[shape=box"))
            .unwrap_or_else(|| panic!("{dot}"));
        let drawn = dot_drawn(dot_label(node));
        assert_eq!(drawn.len(), 1, "{text:?}\n{dot}");
        assert_eq!(mermaid_unshow(&drawn[0]), *text, "{dot}");
        let edge = dot
            .lines()
            .find(|l| l.contains(" -> \"z\" [label="))
            .unwrap_or_else(|| panic!("{dot}"));
        let drawn = dot_drawn(dot_label(edge));
        assert_eq!(drawn.len(), 1, "{text:?}\n{dot}");
        assert_eq!(
            decode_dot_edge_label(&drawn[0]),
            (
                Some(text.clone()),
                Some(text.clone()),
                Some(text.clone()),
                Some(2)
            ),
            "{dot}"
        );
    }
    // All of them in one chart: no two draw alike.
    let ids: Vec<&str> = texts.iter().map(String::as_str).collect();
    let dot = to_dot(&chart_of(&ids, &[]));
    let drawn: Vec<String> = dot
        .lines()
        .filter(|l| l.contains("[shape=box"))
        .map(|l| dot_drawn(dot_label(l)).remove(0))
        .collect();
    assert_eq!(drawn.len(), texts.len(), "{dot}");
    let distinct: std::collections::HashSet<&String> = drawn.iter().collect();
    assert_eq!(distinct.len(), texts.len(), "{dot}");
    for (drawn, text) in drawn.iter().zip(&texts) {
        assert_eq!(mermaid_unshow(drawn), *text);
    }
}

#[test]
fn dot_edges_inside_their_own_compound_state_end_at_a_drawn_ring() {
    let mut c = State::atomic("c");
    c.transitions.push(Transition::new("restart", "p"));
    let mut p = State::compound("p", "c", vec![c, State::atomic("d")]);
    p.transitions.push(Transition::new("reset", "d"));
    p.transitions.push(Transition::new("again", "p"));
    let dot = to_dot(&Statechart::new("p", vec![p]));
    assert!(
        dot.contains("\"p\\@\" [shape=circle, label=\"\", width=0.15, height=0.15, fixedsize=true, color=\"#7B68EE\"];"),
        "{dot}"
    );
    assert!(!dot.contains("\"p\\@\" [shape=point, style=invis"), "{dot}");
    // A compound state with only edges that cross its boundary keeps an
    // invisible anchor.
    let mut x = State::compound("x", "x1", vec![State::atomic("x1")]);
    x.transitions.push(Transition::new("go", "y"));
    let dot = to_dot(&Statechart::new("x", vec![x, State::atomic("y")]));
    assert!(dot.contains("\"x\\@\" [shape=point, style=invis"), "{dot}");
}

#[test]
fn dot_draws_a_transition_with_several_targets_through_a_fork() {
    // One transition that enters b and c together, against two transitions
    // of which the first enabled one is taken.
    let one = to_dot(&chart_with_transitions_of_a(vec![
        Transition::new("stay", "a"),
        transition_to("go", &["b", "c"])
            .with_guard("ok")
            .with_delay("PT1S")
            .internal(),
    ]));
    let two = to_dot(&chart_with_transitions_of_a(vec![
        Transition::new("stay", "a"),
        Transition::new("go", "b")
            .with_guard("ok")
            .with_delay("PT1S")
            .internal(),
        Transition::new("go", "c")
            .with_guard("ok")
            .with_delay("PT1S")
            .internal(),
    ]));
    assert_ne!(one, two);
    // The fork is a point named after its source and the place of the
    // transition; the label is on the edge to it, and every edge of the
    // transition is drawn in the transition's style.
    let style = "style=dashed, color=\"#E74C3C\", arrowhead=onormal";
    for line in [
        "  \"a\\f1\" [shape=point, width=0.1, height=0.1];".to_string(),
        format!("  \"a\" -> \"a\\f1\" [label=\"go [ok] \u{23F1}PT1S\", {style}];"),
        format!("  \"a\\f1\" -> \"b\" [{style}];"),
        format!("  \"a\\f1\" -> \"c\" [{style}];"),
    ] {
        assert!(one.lines().any(|l| l == line), "{line}\n{one}");
    }
    assert!(!one.contains("\"a\" -> \"b\""), "{one}");
    assert!(!two.contains("\\f"), "{two}");

    // Without a label the two still differ.
    let mut bare = transition_to("unused", &["b", "c"]);
    bare.event = None;
    let one = to_dot(&chart_with_transitions_of_a(vec![bare]));
    for line in [
        "  \"a\" -> \"a\\f0\";",
        "  \"a\\f0\" -> \"b\";",
        "  \"a\\f0\" -> \"c\";",
    ] {
        assert!(one.lines().any(|l| l == line), "{line}\n{one}");
    }
}

#[test]
fn dot_places_a_fork_beside_its_source() {
    // A compound state p whose transition enters its own child, a state
    // outside and p's parent: the fork stands outside the cluster of p, in
    // the cluster of top, so the edge from p is clipped to the boundary of
    // p, the edge to top ends at the ring of top, and the edge to the state
    // outside every cluster is written at the top level.
    let chart = StatechartBuilder::new("top")
        .compound("top", "p", |top| {
            top.compound("p", "c", |p| {
                p.state("c", |_| {});
                p.on_event_to("go", ["c", "out", "top", "p"]);
            });
        })
        .state("out", |_| {})
        .build();
    let dot = to_dot(&chart);
    let cluster = dot_cluster(&dot, "top");
    for line in [
        "\"p\\f0\" [shape=point, width=0.1, height=0.1];",
        "\"p\\@\" -> \"p\\f0\" [label=\"go\", ltail=\"cluster_p\"];",
        "\"p\\f0\" -> \"c\";",
        "\"p\\f0\" -> \"top\\@\";",
        "\"p\\f0\" -> \"p\\@\" [lhead=\"cluster_p\"];",
    ] {
        assert!(cluster.contains(&line), "{line}\n{dot}");
    }
    // The fork is declared outside the cluster of p.
    assert!(
        !dot_cluster(&dot, "p")
            .iter()
            .any(|l| l.starts_with("\"p\\f0\" [")),
        "{dot}"
    );
    assert!(!cluster.iter().any(|l| l.contains("\"out\"")), "{dot}");
    assert!(dot.contains("\n  \"p\\f0\" -> \"out\";\n"), "{dot}");
    // top is entered from inside itself, so its ring is drawn; no edge ends
    // at the anchor of p without crossing its boundary, so p's stays
    // invisible.
    assert!(dot.contains("\"top\\@\" [shape=circle"), "{dot}");
    assert!(dot.contains("\"p\\@\" [shape=point, style=invis"), "{dot}");

    // Forks of different transitions and of different sources differ, also
    // when an id ends like a fork's name.
    let chart = StatechartBuilder::new("a")
        .state("a", |a| {
            a.on_event_to("x", ["a", "b"]);
            a.on_event_to("y", ["a", "b"]);
        })
        .state("a\\f0", |b| {
            b.on_event_to("z", ["a", "b"]);
        })
        .state("b", |_| {})
        .build();
    let dot = to_dot(&chart);
    let forks: std::collections::HashSet<&str> = dot_node_names(&dot)
        .into_iter()
        .filter(|n| n.contains("\\f"))
        .collect();
    let expected: std::collections::HashSet<&str> = ["a\\f0", "a\\f1", "a\\\\f0", "a\\\\f0\\f0"]
        .into_iter()
        .collect();
    assert_eq!(forks, expected, "{dot}");
}

#[test]
fn dot_draws_the_default_entry_and_the_type_of_a_transition() {
    use scxml::model::Action;
    let mut p = State::compound("p", "b", vec![State::atomic("a"), State::atomic("b")]);
    p.on_entry.push(Action::raise("started"));
    let mut poke = Transition::new("poke", "a").internal();
    poke.actions.push(Action::raise("x"));
    p.transitions.push(poke);
    let internal = to_dot(&Statechart::new("p", vec![p.clone()]));
    // The default entry: a point with an edge to b.
    assert!(
        internal.contains("\"p\\i\" [shape=point, width=0.12, height=0.12];"),
        "{internal}"
    );
    assert!(internal.contains("\"p\\i\" -> \"b\";"), "{internal}");
    // The internal type, as a hollow arrowhead.
    assert!(
        internal.contains("[label=\"poke\", arrowhead=onormal]"),
        "{internal}"
    );
    let mut q = p;
    q.transitions[0].transition_type = scxml::model::TransitionType::External;
    let external = to_dot(&Statechart::new("p", vec![q.clone()]));
    assert_ne!(internal, external);
    // Not drawn: the entry actions of a compound state and the actions of a
    // transition.
    assert!(
        !internal.contains("started") && !internal.contains("raise(x)"),
        "{internal}"
    );
    let mut bare = q;
    bare.on_entry.clear();
    bare.transitions[0].actions.clear();
    assert_eq!(external, to_dot(&Statechart::new("p", vec![bare])));
    // A history state shows its kind.
    let chart = chart_in(
        r#"<state id="m" initial="a"><history id="h" type="deep"/><history id="s"/><state id="a"/></state>"#,
        "m",
    );
    let dot = to_dot(&chart);
    assert!(dot.contains("label=\"h\\nH*\""), "{dot}");
    assert!(dot.contains("label=\"s\\nH\""), "{dot}");
}

#[test]
fn exporters_do_not_draw_the_charts_own_attributes() {
    let chart = chart_of(&["a", "b"], &[("a", "go", "b")]);
    let mut named = chart.clone();
    named.name = Some("n".into());
    named.version = "2.0".into();
    named.xmlns = "urn:x".into();
    named.datamodel =
        scxml::model::DataModel::new().with_item(scxml::model::DataItem::with_expr("x", "1"));
    named.binding = scxml::model::Binding::Late;
    assert_ne!(chart, named);
    assert_eq!(to_dot(&chart), to_dot(&named));
    assert_eq!(to_mermaid(&chart), to_mermaid(&named));
}

#[test]
fn dot_draws_an_action_as_its_summary() {
    use scxml::model::Action;
    let with = |expr: &str| {
        StatechartBuilder::new("a")
            .state("a", |a| {
                a.on_entry(Action::log(Some("l".into()), Some(expr.into())));
            })
            .build()
    };
    let dot = to_dot(&with("1"));
    assert!(dot.contains("entry/ log(l)"), "{dot}");
    assert_eq!(dot, to_dot(&with("2")));
}

#[test]
fn edge_labels_are_one_to_one() {
    let with =
        |event: Option<&str>, guard: Option<&str>, delay: Option<&str>, quorum: Option<u32>| {
            let mut t = Transition::new("e", "b");
            t.event = event.map(Into::into);
            t.guard = guard.map(Into::into);
            t.delay = delay.map(Into::into);
            t.quorum = quorum;
            let mut a = State::atomic("a");
            a.transitions.push(t);
            Statechart::new("a", vec![a, State::atomic("b")])
        };
    let charts = [
        with(Some("go [x]"), None, None, None),
        with(Some("go"), Some("x"), None, None),
        with(None, Some("x"), None, None),
        with(Some("[x]"), None, None, None),
        with(Some("go \u{23F1}d"), None, None, None),
        with(Some("go"), None, Some("d"), None),
        with(Some("x] [y"), Some("z"), None, None),
        with(Some("x"), Some("y] [z"), None, None),
        with(Some("go \u{26A1}2"), None, None, None),
        with(Some("go"), None, None, Some(2)),
    ];
    let dot_labels: std::collections::HashSet<String> = charts
        .iter()
        .map(|c| {
            to_dot(c)
                .lines()
                .find(|l| l.contains("\"a\" -> \"b\""))
                .unwrap()
                .to_string()
        })
        .collect();
    assert_eq!(dot_labels.len(), charts.len(), "{dot_labels:#?}");
    // Mermaid draws no quorum: the last chart shows like `go`.
    let mermaid: std::collections::HashSet<String> = charts[..charts.len() - 1]
        .iter()
        .map(|c| {
            to_mermaid(c)
                .lines()
                .find(|l| l.contains("a --> b"))
                .unwrap()
                .to_string()
        })
        .collect();
    assert_eq!(mermaid.len(), charts.len() - 1, "{mermaid:#?}");
    let chart = with(Some("x] [y \u{23F1}"), Some("[z]"), Some("\u{23F1}d"), None);
    let line = to_mermaid(&chart)
        .lines()
        .find(|l| l.contains("a --> b"))
        .unwrap()
        .to_string();
    assert_eq!(
        decode_edge_text(line.split_once(" : ").unwrap().1),
        (
            Some("x] [y \u{23F1}".into()),
            Some("[z]".into()),
            Some("\u{23F1}d".into())
        )
    );
}

#[test]
fn dot_custom_actions_never_draw_like_built_in_ones() {
    use scxml::model::Action;
    let json = |v: serde_json::Value| serde_json::from_value::<Action>(v).unwrap();
    let built_in = [
        (Action::raise("e"), "raise(e)"),
        (Action::send("e"), "send(e)"),
        (Action::assign("x", "1"), "assign(x)"),
        (Action::log(Some("l".into()), None), "log(l)"),
        (Action::log(None, None), "log()"),
        (Action::cancel("i"), "cancel(i)"),
        (Action::script("s"), "script()"),
        (
            json(serde_json::json!({"kind": {"type": "if", "cond": "c", "actions": []}})),
            "if(...)",
        ),
        (
            json(
                serde_json::json!({"kind": {"type": "foreach", "array": "a", "item": "i", "index": null, "actions": []}}),
            ),
            "foreach(a)",
        ),
    ];
    let leaf = |actions: Vec<Action>| {
        let chart = StatechartBuilder::new("a")
            .state("a", |a| {
                for action in actions {
                    a.on_entry(action);
                }
            })
            .build();
        to_dot(&chart)
    };
    for (action, summary) in built_in {
        let drawn = leaf(vec![action]);
        assert!(drawn.contains(&format!("\\nentry/ {summary}\"")), "{drawn}");
        // A custom action named exactly like the summary draws otherwise.
        let custom = leaf(vec![Action::custom(summary)]);
        assert_ne!(drawn, custom);
        // Also the names that differ from a summary only by an end.
        for name in [
            summary.trim_end_matches(')'),
            summary.trim_end_matches("()"),
        ] {
            assert_ne!(drawn, leaf(vec![Action::custom(name)]));
        }
    }
    // A list of actions against one custom name or one argument holding it.
    let two = leaf(vec![Action::raise("a"), Action::raise("b")]);
    assert_ne!(two, leaf(vec![Action::custom("raise(a), raise(b)")]));
    assert_ne!(two, leaf(vec![Action::raise("a), raise(b")]));
}

#[test]
fn labels_show_characters_that_draw_nothing_or_reorder() {
    let id = "a\u{202E}b\u{200B}c\u{FEFF}d\u{3164}e";
    let chart = chart_of(&[id, "z"], &[(id, id, "z")]);
    let dot = to_dot(&chart);
    let shown = "a\\\\u{202E}b\\\\u{200B}c\\\\u{FEFF}d\\\\u{3164}e";
    assert!(dot.contains(&format!("label=\"{shown}\"")), "{dot}");
    // Node names are not drawn; every label shows the characters.
    for label in dot.split("label=\"").skip(1) {
        let label = label.split('"').next().unwrap();
        assert!(
            !label.contains(['\u{202E}', '\u{200B}', '\u{FEFF}', '\u{3164}']),
            "{dot}"
        );
    }
    let diagram = to_mermaid(&chart);
    assert!(
        !diagram.contains(['\u{202E}', '\u{200B}', '\u{FEFF}', '\u{3164}']),
        "{diagram}"
    );
    assert_eq!(identifier_of(&diagram, id), "s0", "{diagram}");
    let declared = declarations(&diagram);
    assert_eq!(declared, vec![(id.to_string(), "s0".to_string())]);
    let edge = diagram.lines().find(|l| l.contains("s0 --> z")).unwrap();
    assert_eq!(
        mermaid_shown(edge.split_once(" : ").unwrap().1),
        "a\\u{202E}b\\u{200B}c\\u{FEFF}d\\u{3164}e"
    );
}

/// Whether a character is one of the 66 noncharacters of Unicode.
fn is_noncharacter(c: char) -> bool {
    let code = u32::from(c);
    (0xFDD0..=0xFDEF).contains(&code) || code % 0x1_0000 >= 0xFFFE
}

/// The code points of Default_Ignorable_Code_Point and Bidi_Control at
/// Unicode 18.0.0, as ranges: the test's own copy of the table the
/// exporters keep, one row each.
const IGNORABLE_ROWS: [(u32, u32); 17] = [
    (0xAD, 0xAD),
    (0x34F, 0x34F),
    (0x61C, 0x61C),
    (0x115F, 0x1160),
    (0x17B4, 0x17B5),
    (0x180B, 0x180F),
    (0x200B, 0x200F),
    (0x202A, 0x202E),
    (0x2060, 0x206F),
    (0x3164, 0x3164),
    (0xFE00, 0xFE0F),
    (0xFEFF, 0xFEFF),
    (0xFFA0, 0xFFA0),
    (0xFFF0, 0xFFF8),
    (0x1BCA0, 0x1BCA3),
    (0x1D173, 0x1D17A),
    (0xE0000, 0xE0FFF),
];

/// Whether a character is in one of the rows of `IGNORABLE_ROWS`.
fn is_ignorable(c: char) -> bool {
    IGNORABLE_ROWS
        .iter()
        .any(|&(first, last)| (first..=last).contains(&u32::from(c)))
}

#[test]
fn every_row_of_the_characters_shown_as_a_code_is_pinned_at_both_ends() {
    // The rows of the ignorable set, and the rows of the noncharacters: the
    // block U+FDD0 to U+FDEF and the last two code points of every plane.
    let mut rows: Vec<(u32, u32)> = IGNORABLE_ROWS.to_vec();
    rows.push((0xFDD0, 0xFDEF));
    rows.extend((0..=0x10).map(|plane| (plane * 0x1_0000 + 0xFFFE, plane * 0x1_0000 + 0xFFFF)));
    assert_eq!(rows.len(), 17 + 1 + 17);

    let mut neighbours_written_as_they_are = 0;
    for (first, last) in rows {
        // The first and the last code point of the row are shown as a code,
        // and the code points just outside it are written as they are,
        // unless another rule shows them (white space, a noncharacter).
        for (code, in_row) in [
            (first, true),
            (last, true),
            (first - 1, false),
            (last + 1, false),
        ] {
            let Some(c) = char::from_u32(code) else {
                assert_eq!(code, 0x11_0000, "only the end of Unicode is no character");
                continue;
            };
            let coded = in_row || c.is_whitespace() || is_noncharacter(c) || is_ignorable(c);
            assert!(!c.is_control(), "{code:X}");
            neighbours_written_as_they_are += usize::from(!coded);
            let text = format!("a{c}b");
            let shown = if coded {
                format!("a\\u{{{code:X}}}b")
            } else {
                text.clone()
            };

            let mut source = State::atomic(text.as_str());
            source.transitions.push(
                Transition::new(text.as_str(), "z")
                    .with_guard(text.as_str())
                    .with_delay(text.as_str()),
            );
            let chart = Statechart::new("z", vec![source, State::atomic("z")]);

            // DOT: a shown backslash is written as two.
            let dot = to_dot(&chart);
            let written = shown.replace('\\', "\\\\");
            assert!(
                dot.contains(&format!("fontcolor=white, label=\"{written}\"];")),
                "{code:X}: {written}\n{dot}"
            );
            assert!(
                dot.contains(&format!(
                    "[label=\"{written} [{written}] \u{23F1}{written}\", style=dashed"
                )),
                "{code:X}: {written}\n{dot}"
            );

            // Mermaid: the shown form of the declaration and of the edge text.
            let diagram = to_mermaid(&chart);
            let label = diagram
                .lines()
                .find_map(|l| l.trim().strip_prefix("state \"")?.rsplit_once("\" as "))
                .unwrap_or_else(|| panic!("{code:X}: no declaration\n{diagram}"))
                .0;
            assert_eq!(mermaid_shown(label), shown, "{code:X}\n{diagram}");
            let edge = diagram
                .lines()
                .find_map(|l| l.split_once(" : "))
                .unwrap_or_else(|| panic!("{code:X}: no edge text\n{diagram}"))
                .1;
            assert_eq!(
                mermaid_shown(edge),
                format!("{shown} [{shown}] \u{23F1}{shown}"),
                "{code:X}\n{diagram}"
            );
        }
    }
    // Most neighbours are plain characters: the check that a row does not
    // reach further than it should is not empty.
    assert!(neighbours_written_as_they_are >= 40);
}

#[test]
fn exporters_write_no_noncharacter() {
    // U+FFFE and U+FFFF are no characters of XML: Graphviz copies a name
    // and a label into its SVG, which is then not well-formed. Every
    // noncharacter is shown as \u{...} in a label and written so in a name.
    for c in [
        '\u{FFFE}',
        '\u{FFFF}',
        '\u{FDD0}',
        '\u{FDEF}',
        '\u{1FFFE}',
        '\u{1FFFF}',
        '\u{10FFFE}',
        '\u{10FFFF}',
    ] {
        let text = format!("a{c}");
        let code = format!("{:X}", u32::from(c));
        let mut a = State::atomic(text.as_str());
        a.on_entry
            .push(Action::log(Some(text.as_str().into()), None));
        a.on_exit.push(Action::custom(text.as_str()));
        a.transitions.push(
            Transition::new(text.as_str(), format!("{text}?").as_str())
                .with_guard(text.as_str())
                .with_delay(text.as_str()),
        );
        let p = State::compound(format!("p{c}").as_str(), text.as_str(), vec![a]);
        let chart = Statechart::new(format!("i{c}").as_str(), vec![p]);

        let dot = to_dot(&chart);
        assert!(!dot.contains(is_noncharacter), "{dot:?}");
        let shown = format!("a\\\\u{{{code}}}");
        for line in [
            // The node: its name, and its label with the action lines.
            format!(
                "    \"a\\u{{{code}}}\" [shape=box, style=filled, fillcolor=\"#4A90D9\", fontcolor=white, label=\"{shown}\\nentry/ log({shown})\\nexit/ {shown}\"];"
            ),
            format!("  subgraph \"cluster_p\\u{{{code}}}\" {{"),
            format!("    label=\"p\\\\u{{{code}}}\";"),
            // The edge to a name that no state has, and that name's node.
            format!(
                "  \"a\\u{{{code}}}\" -> \"a\\u{{{code}}}?\" [label=\"{shown} [{shown}] \u{23F1}{shown}\", style=dashed, color=\"#E74C3C\"];"
            ),
            format!("  \"a\\u{{{code}}}?\" [label=\"{shown}?\"];"),
            format!("  \"i\\u{{{code}}}\" [label=\"i\\\\u{{{code}}}\"];"),
        ] {
            assert!(dot.lines().any(|l| l == line), "{line}\n{dot}");
        }

        let diagram = to_mermaid(&chart);
        assert!(!diagram.contains(is_noncharacter), "{diagram:?}");
        let names: Vec<String> = declarations(&diagram).into_iter().map(|d| d.0).collect();
        for name in [
            format!("i{c}"),
            format!("a{c}?"),
            format!("p{c}"),
            text.clone(),
        ] {
            assert!(names.contains(&name), "{name:?}\n{diagram}");
        }
        let edge = diagram.lines().find(|l| l.contains(" : ")).unwrap();
        assert_eq!(
            mermaid_shown(edge.split_once(" : ").unwrap().1),
            format!("a\\u{{{code}}} [a\\u{{{code}}}] \u{23F1}a\\u{{{code}}}")
        );
    }

    // Names stay one to one: the character, and the text of its shown form.
    let ids = ["a\u{FFFF}", "a\\u{FFFF}", "a\u{FFFE}", "a\\u{FFFE}"];
    let dot = to_dot(&chart_of(&ids, &[]));
    let names: std::collections::HashSet<&str> = dot_node_names(&dot).into_iter().collect();
    let expected: std::collections::HashSet<&str> =
        ["a\\u{FFFF}", "a\\\\u{FFFF}", "a\\u{FFFE}", "a\\\\u{FFFE}"]
            .into_iter()
            .collect();
    assert_eq!(names, expected, "{dot}");
    // A character beside the noncharacters is written as it is.
    let dot = to_dot(&chart_of(&["a\u{FFFD}", "a\u{FDCF}", "a\u{FDF0}"], &[]));
    for id in ["a\u{FFFD}", "a\u{FDCF}", "a\u{FDF0}"] {
        assert!(dot.contains(&format!("\"{id}\" [shape=box")), "{dot}");
        assert!(dot.contains(&format!("label=\"{id}\"")), "{dot}");
    }
}

#[test]
fn exporters_leave_what_a_font_draws_alike_as_it_is() {
    // The claim of both exporters is about code points: what is drawn
    // decodes to exactly one text. A glyph without ink that is in neither
    // Unicode property (U+2800), two sequences that Unicode holds
    // equivalent, and a letter of another script that looks the same are
    // written as they are, and may draw alike.
    let ids = [
        "a b",
        "a\u{2800}b",
        "ab",
        "ab\u{2800}",
        "\u{E9}",
        "e\u{301}",
        "a",
        "\u{430}",
    ];
    let dot = to_dot(&chart_of(&ids, &[]));
    let drawn: Vec<String> = dot
        .lines()
        .filter(|l| l.contains("[shape=box"))
        .map(|l| dot_label(l).to_string())
        .collect();
    assert_eq!(drawn, ids, "{dot}");

    let diagram = to_mermaid(&chart_of(&ids, &[]));
    let labels: Vec<String> = declarations(&diagram).into_iter().map(|d| d.0).collect();
    // `ab` and `a` are plain tokens and stand as they are.
    assert_eq!(
        labels,
        [
            "a b",
            "a\u{2800}b",
            "ab\u{2800}",
            "\u{E9}",
            "e\u{301}",
            "\u{430}"
        ],
        "{diagram}"
    );
    for id in &ids[..6] {
        if *id != "ab" {
            assert!(
                diagram.contains(&format!("  state \"{id}\" as s")),
                "{id:?}\n{diagram}"
            );
        }
    }
}

#[test]
fn the_children_of_a_final_state_are_not_drawn() {
    // A final state holds no child states in SCXML; a chart that has some
    // all the same is drawn without them, as the rustdoc of both writers
    // says. A transition to such a child ends at a state of the top level,
    // and the child's own transitions are not drawn.
    let chart = chart_in(
        r#"<state id="a"><transition event="go" target="x"/></state><final id="f"><state id="x"><transition event="back" target="a"/></state></final>"#,
        "a",
    );
    assert_eq!(chart.states[1].children.len(), 1);

    let dot = to_dot(&chart);
    assert!(!dot.contains("back"), "{dot}");
    assert!(!dot.contains("cluster_f"), "{dot}");
    for line in [
        "  \"a\" -> \"x\" [label=\"go\"];",
        "  \"f\" [shape=doublecircle, style=filled, fillcolor=\"#2ECC71\", fontcolor=white, label=\"f\"];",
        "  \"x\" [label=\"x\"];",
    ] {
        assert!(dot.lines().any(|l| l == line), "{line}\n{dot}");
    }

    assert_eq!(
        to_mermaid(&chart),
        "stateDiagram-v2\n  x\n  a\n  f\n  [*] --> a\n  a --> x : go\n  f --> [*]\n"
    );

    // The same for the children of an atomic and of a history state, which
    // validation refuses.
    let mut leaf = State::atomic("l");
    leaf.children.push(State::atomic("lost"));
    leaf.initial = vec!["lost".into()];
    let mut history = State::history("h", scxml::model::HistoryKind::Deep);
    history.children.push(State::atomic("gone"));
    let top = State::compound("top", "l", vec![history, leaf]);
    let chart = Statechart::new("top", vec![top]);
    for drawing in [to_dot(&chart), to_mermaid(&chart)] {
        assert!(
            !drawing.contains("lost") && !drawing.contains("gone"),
            "{drawing}"
        );
    }
}

/// Two top-level atomic states `a` (the first with a transition to `a`)
/// and two compound states `c`, at pre-order positions 0, 1, 2 and 4.
fn chart_with_repeated_ids() -> Statechart {
    StatechartBuilder::new("a")
        .state("a", |s| {
            s.on_event("go", "a");
        })
        .state("a", |_| {})
        .compound("c", "x", |c| c.state("x", |_| {}))
        .compound("c", "y", |c| c.state("y", |_| {}))
        .build()
}

#[test]
fn two_states_with_one_id_are_two_nodes() {
    let chart = chart_with_repeated_ids();
    let dot = to_dot(&chart);
    let leaf = |name: &str| {
        format!(
            "  \"{name}\" [shape=box, style=filled, fillcolor=\"#4A90D9\", fontcolor=white, label=\"a\"];\n"
        )
    };
    // The first `a` keeps its id as its name, the second is named by its
    // position; both are labelled `a`.
    assert!(dot.contains(&leaf("a")), "{dot}");
    assert!(dot.contains(&leaf("a\\@1")), "{dot}");
    // A transition that names `a` ends at the first.
    assert!(dot.contains("  \"a\" -> \"a\" [label=\"go\"];\n"), "{dot}");
    assert!(!dot.contains("-> \"a\\@1\""), "{dot}");
    // A repeated composite state has its own cluster and anchor.
    assert!(dot.contains("  subgraph \"cluster_c\" {\n"), "{dot}");
    assert!(dot.contains("  subgraph \"cluster_c\\@4\" {\n"), "{dot}");
    assert!(dot.contains("    \"c\\@4\\@\" [shape=point"), "{dot}");
    assert!(dot.contains("    \"c\\@4\\i\" -> \"y\";\n"), "{dot}");

    let diagram = to_mermaid(&chart);
    let lines: Vec<&str> = diagram.lines().collect();
    assert!(lines.contains(&"  a"), "{diagram}");
    assert!(lines.contains(&"  state \"a\" as s0"), "{diagram}");
    assert!(lines.contains(&"  a --> a : go"), "{diagram}");
    assert!(!diagram.contains("--> s0"), "{diagram}");
    assert!(lines.contains(&"  state c {"), "{diagram}");
    assert!(lines.contains(&"  state \"c\" as s1"), "{diagram}");
    assert!(lines.contains(&"  state s1 {"), "{diagram}");
    assert!(lines.contains(&"    [*] --> y"), "{diagram}");
    assert_no_empty_mermaid_block(&diagram);
}

#[test]
fn mermaid_does_not_draw_actions_internal_type_quorum_or_history_kind() {
    use scxml::model::Action;
    let plain = chart_in(
        r#"<state id="m" initial="a"><history id="h"/><state id="a"><transition event="go" target="b"/></state><state id="b"/></state>"#,
        "m",
    );
    let mut full = chart_in(
        r#"<state id="m" initial="a"><history id="h" type="deep"/><state id="a"><transition event="go" target="b"/></state><state id="b"/></state>"#,
        "m",
    );
    let a = &mut full.states[0].children[1];
    a.on_entry.push(Action::raise("in"));
    a.on_exit.push(Action::raise("out"));
    let t = &mut a.transitions[0];
    t.actions.push(Action::raise("x"));
    t.transition_type = scxml::model::TransitionType::Internal;
    t.quorum = Some(2);
    assert_eq!(to_mermaid(&plain), to_mermaid(&full));
}

// ── Charts for the Graphviz oracle ──────────────────────────────────────

/// Texts that are, or look like, syntax in DOT, in Graphviz's label
/// processing or in the export's own escape forms: every ASCII punctuation
/// character alone, at the start, at the end and inside a text, and more.
fn dot_hostile_texts() -> Vec<String> {
    let mut texts: Vec<String> = (0x21u8..0x7f)
        .filter(u8::is_ascii_punctuation)
        .map(char::from)
        .flat_map(|p| {
            [
                format!("a{p}b"),
                format!("{p}"),
                format!("{p}a"),
                format!("a{p}"),
            ]
        })
        .collect();
    for t in [
        "",
        "\\",
        "\\\\",
        "a\\x07",
        "a\u{7}",
        "\\x07",
        "\u{7}",
        "\"\"",
        "\"",
        "&",
        "&amp;",
        "&#92;",
        "&#38;",
        "&lt;b&gt;",
        "a\\nb",
        "a\nb",
        "a\\lb",
        "a\\rb",
        "\\N",
        "\\G",
        "\\L",
        "\\E",
        "\\H",
        "\\T",
        "q\\",
        "<b>",
        "{a|b}",
        "cluster_p",
        "__start",
        "p\\@",
        "p@",
        " a",
        "a ",
        "a  b",
        "\t",
        "x\u{85}y",
        "\u{7f}",
        "\u{B6}\u{DF}",
        "\u{FB02}\u{B0}",
        "\u{DF}",
        "\u{1F600}",
        "\u{202E}x",
        "\u{200B}",
        "\u{A0}",
        "0",
        "9x",
        "-",
        "--",
        "->",
        "a->b",
        "subgraph",
        "node",
        "edge",
        "graph",
        "digraph",
        "strict",
        "x\\i",
        "x\\!",
        "\\x",
        "\\u{41}",
        "go [x]",
        "a\u{23F1}b",
        "a\u{26A1}b",
        "x] [y",
        "\u{FE0F}",
        "\u{3164}",
        "\u{AD}",
        "\u{E0041}",
        "\u{2066}",
        "\u{FFFF}",
        "a\u{FFFE}b",
        "\u{FDD0}",
        "\u{10FFFF}",
        "\\u{FFFF}",
    ] {
        texts.push(t.to_string());
    }
    // Each text once: the charts use them as ids.
    let mut seen = std::collections::HashSet::new();
    texts.retain(|t| seen.insert(t.clone()));
    texts
}

/// A small pseudo-random sequence, so that the generated charts are the same
/// in every run.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self, n: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        ((self.0 >> 33) as usize) % n.max(1)
    }
}

/// A random chart of up to four levels, ids drawn from `texts` (made
/// unique): compound, parallel, final, history and atomic states, some with
/// entry and exit actions, and random transitions between them, some
/// without an event, with a guard, a delay or a quorum, internal, or to
/// several targets.
fn dot_random_chart(rng: &mut Lcg, texts: &[String]) -> Statechart {
    fn build(rng: &mut Lcg, texts: &[String], depth: usize, ids: &mut Vec<String>) -> Vec<State> {
        let count = 1 + rng.next(3);
        (0..count)
            .map(|_| {
                let mut id = if rng.next(2) == 0 {
                    texts[rng.next(texts.len())].clone()
                } else {
                    format!("s{}", ids.len())
                };
                while ids.contains(&id) {
                    id.push('_');
                }
                ids.push(id.clone());
                let shape = rng.next(9);
                if depth < 3 && shape < 2 {
                    let children = build(rng, texts, depth + 1, ids);
                    if shape == 0 {
                        let first = children[0].id.to_string();
                        State::compound(id.as_str(), first.as_str(), children)
                    } else {
                        State::parallel(id.as_str(), children)
                    }
                } else if shape == 2 {
                    State::final_state(id.as_str())
                } else if shape == 3 {
                    let kind = if rng.next(2) == 0 {
                        scxml::model::HistoryKind::Shallow
                    } else {
                        scxml::model::HistoryKind::Deep
                    };
                    State::history(id.as_str(), kind)
                } else {
                    let mut leaf = State::atomic(id.as_str());
                    for _ in 0..rng.next(3) {
                        let text = texts[rng.next(texts.len())].as_str();
                        let action = match rng.next(4) {
                            0 => Action::raise(text),
                            1 => Action::log(Some(text.into()), None),
                            2 => Action::log(None, None),
                            _ => Action::custom(text),
                        };
                        if rng.next(2) == 0 {
                            leaf.on_entry.push(action);
                        } else {
                            leaf.on_exit.push(action);
                        }
                    }
                    leaf
                }
            })
            .collect()
    }
    let mut ids = Vec::new();
    let states = build(rng, texts, 0, &mut ids);
    let initial = states[0].id.to_string();
    let mut chart = Statechart::new(initial.as_str(), states);
    let all: Vec<String> = ids.clone();
    let mut stack: Vec<&mut State> = chart.states.iter_mut().collect();
    while let Some(state) = stack.pop() {
        for _ in 0..rng.next(3) {
            let target = all[rng.next(all.len())].as_str();
            let event = texts[rng.next(texts.len())].as_str();
            let mut t = Transition::new(event, target);
            if rng.next(5) == 0 {
                t.event = None;
            }
            if rng.next(3) == 0 {
                t = t.with_guard(texts[rng.next(texts.len())].as_str());
            }
            if rng.next(5) == 0 {
                t = t.with_delay(texts[rng.next(texts.len())].as_str());
            }
            if rng.next(6) == 0 {
                t = t.with_quorum(u32::try_from(1 + rng.next(4)).unwrap_or(1));
            }
            if rng.next(4) == 0 {
                t = t.internal();
            }
            if rng.next(4) == 0 {
                for _ in 0..1 + rng.next(2) {
                    t.targets.push(all[rng.next(all.len())].as_str().into());
                }
            }
            state.transitions.push(t);
        }
        stack.extend(state.children.iter_mut());
    }
    chart
}

/// Writes the DOT text and the JSON form of hand-made and generated charts
/// into the folder named by `SCXML_DOT_ORACLE_DIR`, for the script
/// scripts/dot_oracle.py, which runs Graphviz over them and compares what
/// it reads and draws with each chart. Does nothing when the variable is
/// not set: the check needs Graphviz, which the gates do not install. The
/// rules of the labels are asserted without Graphviz by the tests above.
///
/// It also writes the Mermaid text of each of those charts under
/// `mermaid/`, and the DOT and Mermaid text of every example chart under
/// `examples/`, and the charts of `drawing_oracle_charts` beside those of
/// `dot_oracle_chart_list`, and under `folded/` the DOT of each chart with a
/// compound or parallel state with the first of them folded, beside the
/// chart and the folded id. The script reads the DOT files of the top
/// folder and of `folded/`; the other files are kept so that two runs on
/// two trees can be compared file by file.
#[test]
fn dot_oracle_charts() {
    let Ok(dir) = std::env::var("SCXML_DOT_ORACLE_DIR") else {
        return;
    };
    let charts = dot_oracle_chart_list();
    let drawing = drawing_oracle_charts();

    std::fs::create_dir_all(format!("{dir}/mermaid")).unwrap();
    for (name, chart) in charts.iter().chain(&drawing) {
        std::fs::write(format!("{dir}/{name}.dot"), to_dot(chart)).unwrap();
        std::fs::write(
            format!("{dir}/{name}.json"),
            serde_json::to_string(chart).unwrap(),
        )
        .unwrap();
        std::fs::write(format!("{dir}/mermaid/{name}.mmd"), to_mermaid(chart)).unwrap();
    }
    // The DOT of each chart above that has a compound or parallel state,
    // with the first such state in document order folded, the chart, and
    // the id of that state, for the script's rules of folded states.
    std::fs::create_dir_all(format!("{dir}/folded")).unwrap();
    for (name, chart) in charts.iter().chain(&drawing) {
        let Some(id) = chart.walk().find_map(|visit| match visit {
            scxml::model::Visit::Enter { state, .. } if state.is_composite() => {
                Some(state.id.clone())
            }
            _ => None,
        }) else {
            continue;
        };
        let folded = to_dot_with(chart, &DotOptions::folding([id.clone()]));
        std::fs::write(format!("{dir}/folded/{name}.dot"), folded).unwrap();
        std::fs::write(
            format!("{dir}/folded/{name}.json"),
            serde_json::to_string(chart).unwrap(),
        )
        .unwrap();
        std::fs::write(format!("{dir}/folded/{name}.fold"), id.as_str()).unwrap();
    }
    std::fs::create_dir_all(format!("{dir}/examples")).unwrap();
    for (name, chart) in example_charts() {
        std::fs::write(format!("{dir}/examples/{name}.dot"), to_dot(&chart)).unwrap();
        std::fs::write(format!("{dir}/examples/{name}.mmd"), to_mermaid(&chart)).unwrap();
    }
}

/// The charts of the drawing rules for several initial targets,
/// transitions without a target and repeated ids, by name, for
/// `dot_oracle_charts`, which writes them beside the others. They are a list
/// of their own: `dot_oracle_chart_list` and `example_charts` are the chart
/// set the exit-order baseline is taken over.
fn drawing_oracle_charts() -> Vec<(String, Statechart)> {
    let targetless = |event: &str| Transition {
        targets: vec![],
        ..Transition::new(event, "unused")
    };
    let mut a = State::atomic("a");
    a.transitions.push(targetless("tick"));
    a.transitions.push(
        targetless("tick")
            .with_guard("g")
            .with_action(Action::raise("x")),
    );
    a.transitions.push(Transition {
        event: None,
        ..targetless("unused")
    });
    a.transitions.push(Transition::new("go", "p"));
    let mut p = State::compound("p", "b", vec![State::atomic("b")]);
    p.transitions
        .push(targetless("poll").with_action(Action::raise("y")));
    vec![
        (
            "drawing-several-initial-targets".to_string(),
            chart_with_several_initial_targets(),
        ),
        (
            "drawing-targetless".to_string(),
            Statechart::new("a", vec![a, p]),
        ),
        (
            "drawing-repeated-ids".to_string(),
            chart_with_repeated_ids(),
        ),
    ]
}

/// Every chart under examples/, by file stem, in the order of the names.
fn example_charts() -> Vec<(String, Statechart)> {
    let folder = format!("{}/examples", env!("CARGO_MANIFEST_DIR"));
    let mut names: Vec<String> = std::fs::read_dir(&folder)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .filter_map(|file| file.strip_suffix(".scxml").map(str::to_string))
        .collect();
    names.sort();
    assert!(!names.is_empty(), "no chart under {folder}");
    names
        .into_iter()
        .map(|name| {
            let chart = example(&name);
            (name, chart)
        })
        .collect()
}

/// The hand-made and generated charts of `dot_oracle_charts`, by name.
fn dot_oracle_chart_list() -> Vec<(String, Statechart)> {
    let texts = dot_hostile_texts();
    let mut charts: Vec<(String, Statechart)> = Vec::new();

    // Each text as a leaf id, an event, a guard, a delay, an argument and a
    // name of an action, and a target that names no state; with a quorum,
    // without an event, without a label, and to several targets.
    for (i, text) in texts.iter().enumerate() {
        let missing = format!("{text}?");
        let mut leaf = State::atomic(text.as_str());
        leaf.on_entry
            .push(Action::log(Some(text.as_str().into()), None));
        leaf.on_entry.push(Action::custom(text.as_str()));
        leaf.on_exit.push(Action::raise(text.as_str()));
        leaf.transitions.push(
            Transition::new(text.as_str(), "z")
                .with_guard(text.as_str())
                .with_delay(text.as_str()),
        );
        leaf.transitions
            .push(Transition::new("go", missing.as_str()));
        leaf.transitions
            .push(Transition::new(text.as_str(), "z").with_quorum(3));
        let mut guarded = Transition::eventless("z").with_guard(text.as_str());
        leaf.transitions.push(guarded.clone());
        guarded.guard = None;
        leaf.transitions.push(guarded);
        leaf.transitions.push(
            transition_to(text.as_str(), &["z", missing.as_str(), text.as_str()])
                .with_guard(text.as_str()),
        );
        charts.push((
            format!("leaf{i}"),
            Statechart::new(text.as_str(), vec![leaf, State::atomic("z")]),
        ));
        // As a compound state with an edge in and out, to its child and
        // back, with a history state of each kind, and with a transition to
        // its child, itself and a state outside together.
        let mut child = State::atomic("c");
        child.transitions.push(Transition::new("up", text.as_str()));
        let mut shallow = State::history("h", scxml::model::HistoryKind::Shallow);
        shallow.transitions.push(Transition::eventless("c"));
        let deep = State::history("hd", scxml::model::HistoryKind::Deep);
        let mut compound = State::compound(
            text.as_str(),
            "c",
            vec![shallow, deep, child, State::atomic("d")],
        );
        compound.transitions.push(Transition::new("out", "z"));
        compound.transitions.push(Transition::new("down", "d"));
        compound
            .transitions
            .push(Transition::new("again", text.as_str()));
        compound
            .transitions
            .push(transition_to("all", &["d", text.as_str(), "z"]).internal());
        let mut z = State::atomic("z");
        z.transitions.push(Transition::new("in", text.as_str()));
        charts.push((
            format!("compound{i}"),
            Statechart::new(text.as_str(), vec![compound, z]),
        ));
    }
    // All texts in one chart: no two of them may draw alike.
    let refs: Vec<&str> = texts.iter().map(String::as_str).collect();
    charts.push(("all".into(), chart_of(&refs, &[])));

    // Nesting shapes.
    let mut c = State::atomic("c");
    c.transitions.push(Transition::new("restart", "p"));
    let mut p = State::compound("p", "c", vec![c, State::atomic("d")]);
    p.transitions.push(Transition::new("reset", "d"));
    p.transitions.push(Transition::new("again", "p"));
    charts.push((
        "compound-self-and-descendants".into(),
        Statechart::new("p", vec![p]),
    ));

    let mut a1 = State::atomic("a1");
    a1.transitions.push(Transition::new("cross", "b1"));
    let mut r1 = State::compound("r1", "a1", vec![a1]);
    r1.transitions.push(Transition::new("to_parent", "p"));
    r1.transitions.push(Transition::new("to_sibling", "r2"));
    let r2 = State::compound("r2", "b1", vec![State::atomic("b1")]);
    let mut par = State::parallel("p", vec![r1, r2]);
    par.transitions.push(Transition::new("to_region", "r1"));
    par.transitions.push(Transition::new("self", "p"));
    charts.push(("parallel-regions".into(), Statechart::new("p", vec![par])));

    let mut deep = State::atomic("c");
    deep.transitions.push(Transition::new("to_a", "a"));
    deep.transitions.push(Transition::new("to_b", "b"));
    let mut b = State::compound("b", "c", vec![deep]);
    b.transitions.push(Transition::new("self", "b"));
    let mut a = State::compound("a", "b", vec![b]);
    a.transitions.push(Transition::new("to_c", "c"));
    charts.push(("three-deep".into(), Statechart::new("a", vec![a])));

    let mut x = State::compound("x", "x1", vec![State::atomic("x1")]);
    x.transitions.push(Transition::new("to_y", "y"));
    let y = State::compound("y", "y1", vec![State::atomic("y1")]);
    charts.push((
        "cluster-to-cluster".into(),
        Statechart::new("x", vec![x, y]),
    ));

    // A transition with several targets from a nested compound state: to
    // its own child, a state outside, its parent and itself.
    let mut inner = State::compound("p", "c", vec![State::atomic("c")]);
    inner
        .transitions
        .push(transition_to("go", &["c", "out", "top", "p"]).with_delay("PT1S"));
    let top = State::compound("top", "p", vec![inner]);
    charts.push((
        "fork-from-a-nested-compound".into(),
        Statechart::new("top", vec![top, State::atomic("out")]),
    ));

    // A circle through two clusters, which Graphviz cannot rank cluster by
    // cluster.
    charts.push((
        "circle-through-two-clusters".into(),
        chart_with_a_circle_through_two_clusters(),
    ));

    // Generated charts: 300 of them, or as many as SCXML_DOT_ORACLE_RANDOM
    // says.
    let generated = std::env::var("SCXML_DOT_ORACLE_RANDOM")
        .ok()
        .and_then(|count| count.parse().ok())
        .unwrap_or(300);
    let mut rng = Lcg(0x5eed);
    for i in 0..generated {
        charts.push((format!("random{i:03}"), dot_random_chart(&mut rng, &texts)));
    }

    // Each text as the event of a send, the id of a cancel and the src of
    // an invocation, beside an invocation without a src.
    for (i, text) in texts.iter().enumerate() {
        let mut leaf = State::atomic(format!("invoking{i}"));
        leaf.on_entry.push(Action::send(text.as_str()));
        leaf.on_exit.push(Action::cancel(text.as_str()));
        leaf.invokes.push(scxml::model::Invoke {
            source: Some(scxml::model::InvokeSource::Src(
                scxml::model::ValueOrExpr::Value(text.as_str().into()),
            )),
            ..scxml::model::Invoke::new()
        });
        leaf.invokes.push(scxml::model::Invoke::new());
        leaf.transitions.push(Transition::new("go", "z"));
        charts.push((
            format!("invoke{i}"),
            Statechart::new(format!("invoking{i}"), vec![leaf, State::atomic("z")]),
        ));
    }
    charts
}

/// Writes, into the folder named by `SCXML_EXIT_ORDER_DIR`, the exit actions
/// the interpreter runs on every example chart and on every chart of
/// `dot_oracle_charts`: one file per chart, one line per step. Does nothing
/// when the variable is not set. The files record the order of exit actions
/// as this tree runs it, so that a later interpreter can be compared with
/// it chart by chart.
///
/// The first line is the initial step. Each later line sends one event: the
/// chart's own `event` attributes, each split on white space with a trailing
/// `.*` or `.` removed from each token and empty tokens dropped, without
/// repeats, in sorted order, three times round. Every guard holds. A line is
/// the event, a colon, and the exit actions in the order run, each written as
/// the exiting state, a slash and the action's position in that state's exit
/// actions; a refused step writes `refused` and its error. A chart that
/// `resolve` refuses, or that the interpreter's check refuses, has one line
/// instead: `(resolve): refused` or `(check): refused`, and the error.
#[cfg(feature = "interpret")]
#[test]
fn exit_order_of_every_chart() {
    use scxml::interpret::{Env, Event, Machine, Phase, StepResult, guards_by_text};
    use scxml::resolve::{ResolvedChart, resolve};

    // The position of an exit action is looked up from the one after the
    // last action of the same state, so that an action listed twice gets
    // its second place; a state that exits again in a later microstep
    // starts over from its first action.
    fn exits(ir: &ResolvedChart, result: &StepResult) -> String {
        let mut out = String::new();
        let mut cursor: Option<(&str, usize)> = None;
        for action in result.actions.iter().filter(|a| a.phase == Phase::Exit) {
            let state = ir.states.iter().find(|s| s.id == action.state);
            let from = match cursor {
                Some((id, next)) if id == action.state.as_str() => next,
                _ => 0,
            };
            let find = |from: usize| {
                state.and_then(|s| {
                    s.on_exit_ids
                        .iter()
                        .skip(from)
                        .position(|id| *id == action.id)
                        .map(|p| p + from)
                })
            };
            let position = find(from).or_else(|| find(0));
            match position {
                Some(p) => {
                    out.push_str(&format!(" {:?}/{p}", action.state.as_str()));
                    cursor = Some((action.state.as_str(), p + 1));
                }
                None => {
                    out.push_str(&format!(" {:?}/?{}", action.state.as_str(), action.id));
                    cursor = None;
                }
            }
        }
        out
    }

    let Ok(dir) = std::env::var("SCXML_EXIT_ORDER_DIR") else {
        return;
    };
    let mut charts: Vec<(String, Statechart)> = example_charts()
        .into_iter()
        .map(|(name, chart)| (format!("examples/{name}"), chart))
        .collect();
    charts.extend(dot_oracle_chart_list());

    std::fs::create_dir_all(format!("{dir}/examples")).unwrap();
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    for (name, chart) in &charts {
        let ir = match resolve(chart) {
            Ok(ir) => ir,
            Err(error) => {
                let line = format!("(resolve): refused {:?}\n", error.to_string());
                std::fs::write(format!("{dir}/{name}.txt"), line).unwrap();
                continue;
            }
        };
        let machine = match Machine::try_new(&ir) {
            Ok(machine) => machine,
            Err(error) => {
                let line = format!("(check): refused {:?}\n", error.to_string());
                std::fs::write(format!("{dir}/{name}.txt"), line).unwrap();
                continue;
            }
        };
        let mut events: Vec<String> = chart
            .iter_all_states()
            .flat_map(|state| state.transitions.iter())
            .filter_map(|transition| transition.event.as_deref())
            .flat_map(|attribute| attribute.split_whitespace())
            .map(|token| {
                let token = token.strip_suffix(".*").unwrap_or(token);
                token.strip_suffix('.').unwrap_or(token).to_string()
            })
            .filter(|token| !token.is_empty())
            .collect();
        events.sort();
        events.dedup();
        let mut lines = String::new();
        let mut configuration = match machine.initial(&env) {
            Ok(result) => {
                lines.push_str(&format!("(initial):{}\n", exits(&ir, &result)));
                Some(result.configuration)
            }
            Err(error) => {
                lines.push_str(&format!("(initial): refused {:?}\n", error.to_string()));
                None
            }
        };
        if let Some(cfg) = configuration.as_mut() {
            for event in events.iter().cycle().take(3 * events.len()) {
                match machine.step(cfg, &Event::new(event.as_str()), &env) {
                    Ok(result) => {
                        lines.push_str(&format!("{event:?}:{}\n", exits(&ir, &result)));
                        *cfg = result.configuration;
                    }
                    Err(error) => {
                        lines.push_str(&format!("{event:?}: refused {:?}\n", error.to_string()));
                    }
                }
            }
        }
        std::fs::write(format!("{dir}/{name}.txt"), lines).unwrap();
    }
}

// ── Labels in every exporter ────────────────────────────────────────────

#[test]
fn a_transition_without_a_target_is_a_line_of_its_state() {
    // A transition without a target runs its actions and changes no state:
    // it is drawn as a line of its state, not as an edge.
    let none: [&str; 0] = [];
    let chart = StatechartBuilder::new("a")
        .state("a", |s| {
            s.on_event_to("tick", none);
            s.on_event("go", "b");
        })
        .final_state("b")
        .build();

    let dot = to_dot(&chart);
    assert!(dot.contains("label=\"a\\ntick\"]"), "{dot}");
    assert_eq!(
        dot.matches(" -> ").count(),
        2,
        "the start edge and go:\n{dot}"
    );
    let diagram = to_mermaid(&chart);
    assert!(diagram.contains("\n  a : tick\n"), "{diagram}");
    assert!(diagram.contains("  a --> b : go\n"), "{diagram}");

    // With a guard and an action.
    let chart = StatechartBuilder::new("a")
        .state("a", |s| {
            s.on_event_to("tick", none)
                .set_guard("g")
                .add_action(Action::raise("x"));
        })
        .build();
    let dot = to_dot(&chart);
    assert!(dot.contains("label=\"a\\ntick [g] / raise(x)\"]"), "{dot}");
    let diagram = to_mermaid(&chart);
    assert!(
        diagram.contains("\n  a : tick #91;g#93; / raise(x)\n"),
        "{diagram}"
    );

    // Neither text nor actions, and only actions; `/` inside the text is
    // shown as a code, so the first raw `/` ends the text.
    let chart = StatechartBuilder::new("a")
        .state("a", |s| {
            s.always_to(none);
            s.always_to(none).add_action(Action::raise("x"));
            s.on_event_to("a/b", none);
        })
        .build();
    let dot = to_dot(&chart);
    assert!(
        dot.contains("label=\"a\\n/\\n/ raise(x)\\na\\\\u{2F}b\"]"),
        "{dot}"
    );

    // A compound state's line is on its cluster's label and on a note after
    // its block.
    let chart = StatechartBuilder::new("p")
        .compound("p", "c", |p| {
            p.state("c", |_| {});
            p.on_event_to("tick", none);
        })
        .build();
    let dot = to_dot(&chart);
    assert!(dot.contains("  label=\"p\\ntick\";\n"), "{dot}");
    let diagram = to_mermaid(&chart);
    assert!(
        diagram.contains("  }\n  note left of p : tick\n"),
        "{diagram}"
    );
}

#[test]
fn event_labels_with_wildcards_and_spaces_are_escaped_by_every_exporter() {
    // Each event once with a target and once without.
    let events = ["a b", "error.*", "*"];
    let mut a = State::atomic("a");
    for event in events {
        a.transitions.push(Transition::new(event, "b"));
        a.transitions.push(Transition {
            targets: vec![],
            ..Transition::new(event, "b")
        });
    }
    let chart = Statechart::new("a", vec![a, State::final_state("b")]);

    // DOT: each edge label and each state line is the event as it is.
    let dot = to_dot(&chart);
    for event in events {
        assert!(
            dot.contains(&format!("\"a\" -> \"b\" [label=\"{event}\"];")),
            "{event}\n{dot}"
        );
        assert!(dot.contains(&format!("\\n{event}")), "{event}\n{dot}");
    }
    // Mermaid: no `*` or space ends a text early; each decodes back.
    let diagram = to_mermaid(&chart);
    let edge_texts: Vec<String> = diagram
        .lines()
        .filter(|l| l.contains(" --> b : "))
        .map(|l| mermaid_shown(l.split_once(" : ").unwrap().1))
        .collect();
    let lines: Vec<String> = diagram
        .lines()
        .filter(|l| l.starts_with("  a : "))
        .map(|l| mermaid_shown(l.split_once(" : ").unwrap().1))
        .collect();
    for event in events {
        assert!(
            edge_texts.iter().any(|held| held == event),
            "{event}\n{diagram}"
        );
        assert!(lines.iter().any(|held| held == event), "{event}\n{diagram}");
    }
    // XML: every attribute reads back as written.
    let xml = to_xml(&chart).unwrap();
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
}

#[test]
fn event_labels_escape_star_and_spaces() {
    let chart = chart_of(&["a", "b"], &[("a", "a *", "b")]);

    let dot = to_dot(&chart);
    assert!(dot.contains("\"a\" -> \"b\" [label=\"a *\"];"), "{dot}");

    let diagram = to_mermaid(&chart);
    assert!(diagram.contains("  a --> b : a #42;\n"), "{diagram}");

    let again = parse_xml(&to_xml(&chart).unwrap()).unwrap();
    assert_eq!(again.states[0].transitions[0].event.as_deref(), Some("a *"));
}

// ── Custom actions in XML ───────────────────────────────────────────────

/// The custom actions of the first state of a chart read from JSON, with an
/// `if` whose first branch holds a custom action named `else`.
#[cfg(feature = "json")]
const CUSTOM_ACTIONS: &str = r#"{
    "initial": ["a"],
    "states": [{
        "id": "a", "kind": "atomic",
        "on_entry": [
            { "kind": { "type": "custom", "name": "send mail" } },
            { "kind": { "type": "custom", "name": "" } },
            { "kind": { "type": "if", "cond": "x",
                "actions": [
                    { "kind": { "type": "custom", "name": "else" } },
                    { "kind": { "type": "log", "label": "first" } }
                ],
                "else_actions": [
                    { "kind": { "type": "log", "label": "second" } }
                ] } },
            { "kind": { "type": "custom", "name": "9x" } },
            { "kind": { "type": "custom", "name": "a<b \"c\" & d",
                "params": [ ["to", "ops@example.com"], ["body", "line one\nline <two>"] ] } }
        ],
        "transitions": [ { "event": "go", "targets": ["b"],
            "actions": [ { "kind": { "type": "custom", "name": "on the way" } } ] } ]
    }, { "id": "b", "kind": "final" }]
}"#;

#[cfg(feature = "json")]
#[test]
fn custom_actions_survive_the_xml_round_trip() {
    let chart = parse_json(CUSTOM_ACTIONS).unwrap();
    let xml = to_xml(&chart).unwrap();
    let again = parse_xml(&xml).unwrap_or_else(|e| panic!("{e}\n{xml}"));
    assert_eq!(again.states[0].on_entry, chart.states[0].on_entry, "{xml}");
    assert_eq!(
        again.states[0].transitions[0].actions, chart.states[0].transitions[0].actions,
        "{xml}"
    );
    assert_eq!(again, chart, "{xml}");
    assert!(
        xml.contains("xmlns:gnomes=\"http://gnomes.dev/scxml\""),
        "{xml}"
    );
}

#[cfg(feature = "json")]
#[test]
fn a_custom_action_only_inside_if_or_foreach_declares_the_namespace() {
    let custom = r#"{ "kind": { "type": "custom", "name": "n" } }"#;
    let in_if =
        format!(r#"{{ "kind": {{ "type": "if", "cond": "x", "actions": [ {custom} ] }} }}"#);
    let in_foreach = format!(
        r#"{{ "kind": {{ "type": "foreach", "array": "xs", "item": "x", "actions": [ {custom} ] }} }}"#
    );
    let if_in_foreach = format!(
        r#"{{ "kind": {{ "type": "foreach", "array": "xs", "item": "x", "actions": [ {in_if} ] }} }}"#
    );
    let charts = [
        format!(r#""on_entry": [ {in_if} ]"#),
        format!(r#""on_exit": [ {in_foreach} ]"#),
        format!(
            r#""transitions": [ {{ "event": "go", "targets": ["a"], "actions": [ {if_in_foreach} ] }} ]"#
        ),
    ];
    for part in charts {
        let chart = parse_json(&format!(
            r#"{{ "initial": ["a"], "states": [ {{ "id": "a", "kind": "atomic", {part} }} ] }}"#
        ))
        .unwrap();
        let xml = to_xml(&chart).unwrap();
        // Asserted as text as well as by the round trip: the reader refuses
        // an undeclared prefix, and the text names the declaration itself.
        assert!(xml.contains(r#"<gnomes:action name="n"/>"#), "{xml}");
        assert!(xml.contains(&format!("xmlns:gnomes=\"{EXT_NS}\"")), "{xml}");
        assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    }
}

#[test]
fn the_namespace_is_declared_only_for_what_is_written() {
    // A custom action in the initial actions of a state is written, and
    // the namespace is declared for it.
    let chart = StatechartBuilder::new("p")
        .compound("p", "x", |p| {
            p.initial_action(Action::custom("n"));
            p.final_state("x");
        })
        .build();
    let xml = to_xml(&chart).unwrap();
    assert!(xml.contains(r#"<gnomes:action name="n"/>"#), "{xml}");
    assert!(xml.contains(&format!("xmlns:gnomes=\"{EXT_NS}\"")), "{xml}");
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    // So is a custom action in the `<finalize>` of an invocation.
    let mut p = State::compound("p", "x", vec![State::final_state("x")]);
    p.invokes.push(scxml::model::Invoke {
        finalize: vec![Action::custom("n")],
        ..scxml::model::Invoke::new()
    });
    let chart = Statechart::new("p", vec![p]);
    let xml = to_xml(&chart).unwrap();
    assert!(xml.contains(r#"<gnomes:action name="n"/>"#), "{xml}");
    assert!(xml.contains(&format!("xmlns:gnomes=\"{EXT_NS}\"")), "{xml}");
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    // A chart with neither a custom action nor a quorum declares nothing,
    // whatever else its invocations and initial actions hold.
    let mut p = State::compound("p", "x", vec![State::final_state("x")]);
    p.initial_actions.push(Action::raise("go"));
    p.invokes.push(scxml::model::Invoke {
        finalize: vec![Action::raise("n")],
        ..scxml::model::Invoke::new()
    });
    let xml = to_xml(&Statechart::new("p", vec![p])).unwrap();
    assert!(!xml.contains("gnomes"), "{xml}");
}

// ── Attributes of the extension in XML ─────────────────────────────────

const EXT_NS: &str = "http://gnomes.dev/scxml";

#[test]
fn the_definition_version_attribute_is_not_read() {
    // Previously: dropped by parse_xml, refused by parse_untrusted and lost
    // by to_xml. The crate does not interpret it and keeps it as the
    // chart's extension data, which the writer writes back.
    let doc = format!(
        r#"<scxml xmlns="{SCXML_NS}" xmlns:gnomes="{EXT_NS}" version="1.0" initial="a" gnomes:definition-version="v7"><final id="a"/></scxml>"#
    );
    let chart = parse_xml(&doc).unwrap();
    assert_eq!(chart.extensions.len(), 1);
    assert_eq!(chart.extensions[0].name, "definition-version");
    assert_eq!(chart.extensions[0].value, "v7");
    let limits = scxml::sanitize::InputLimits::default();
    assert_eq!(
        scxml::sanitize::parse_untrusted(&doc, &limits),
        Ok(chart.clone())
    );
    let xml = to_xml(&chart).unwrap();
    assert!(xml.contains(r#"gnomes:definition-version="v7""#), "{xml}");
    assert_eq!(parse_xml(&xml), Ok(chart));
}

#[cfg(feature = "xstate")]
#[test]
fn xstate_actions_survive_the_xml_round_trip() {
    let machine = r#"{
        "id": "m",
        "initial": "a",
        "states": {
            "a": {
                "entry": ["notify", { "type": "track", "params": { "k": 1 } }, "send mail"],
                "exit": ["leave now"],
                "on": { "GO": { "target": "b", "actions": ["log it", { "type": "audit" }] } }
            },
            "b": { "type": "final", "entry": ["done"] }
        }
    }"#;
    let chart = scxml::xstate::parse_xstate(machine).unwrap();
    let xml = to_xml(&chart).unwrap();
    let again = parse_xml(&xml).unwrap_or_else(|e| panic!("{e}\n{xml}"));
    for state in chart.iter_all_states() {
        let other = again.find_state(&state.id).unwrap();
        assert_eq!(other.on_entry, state.on_entry, "{xml}");
        assert_eq!(other.on_exit, state.on_exit, "{xml}");
        assert_eq!(other.transitions.len(), state.transitions.len(), "{xml}");
        for (t, u) in state.transitions.iter().zip(&other.transitions) {
            assert_eq!(u.actions, t.actions, "{xml}");
        }
    }
}

// ── Attribute values and script text in XML ────────────────────────────

#[cfg(feature = "json")]
fn log_chart(label: &str, expr: &str) -> Statechart {
    let json = serde_json::json!({
        "initial": ["a"],
        "states": [{ "id": "a", "kind": "atomic",
            "on_entry": [{ "kind": { "type": "log", "label": label, "expr": expr } }] }]
    });
    parse_json(&json.to_string()).unwrap()
}

fn first_log(chart: &Statechart) -> (Option<String>, Option<String>) {
    match &chart.states[0].on_entry[0].kind {
        ActionKind::Log { label, expr } => (
            label.as_ref().map(|l| l.to_string()),
            expr.as_ref().map(|e| e.to_string()),
        ),
        other => panic!("expected a log action, got {other:?}"),
    }
}

#[cfg(feature = "json")]
#[test]
fn attribute_whitespace_survives_the_xml_round_trip() {
    for expr in [
        "line one\n\tline two\r\nend",
        "line one\n\t& line two\r\nend",
    ] {
        let chart = log_chart("l", expr);
        let xml = to_xml(&chart).unwrap();
        let again = parse_xml(&xml).unwrap_or_else(|e| panic!("{e}\n{xml}"));
        assert_eq!(first_log(&again).1.as_deref(), Some(expr), "{xml}");
        assert_eq!(again, chart, "{xml}");
    }
}

#[cfg(feature = "json")]
#[test]
fn xml_refuses_noncharacters() {
    use scxml::{Field, ScxmlError, TextFault};
    for c in ['\u{FFFE}', '\u{FFFF}'] {
        let label = format!("x{c}y");
        let chart = log_chart(&label, "e");
        assert_eq!(
            to_xml(&chart),
            Err(ScxmlError::UnsafeText {
                context: Field::LogLabel,
                state: Some("a".into()),
                transition: None,
                text: label.clone(),
                fault: TextFault::Character(c),
            })
        );
    }
    // The other noncharacters are characters of XML and read back.
    let chart = log_chart("x\u{FDD0}y\u{1FFFE}z", "e");
    let xml = to_xml(&chart).unwrap();
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
}

#[test]
fn the_reader_keeps_script_whitespace_under_xml_space_preserve() {
    let script = |open: &str| {
        let chart = chart_in(
            &format!("<final id=\"a\"><onentry>{open}\n  go();&#13;\n</script></onentry></final>"),
            "a",
        );
        match &chart.states[0].on_entry[0].kind {
            ActionKind::Script { content } => content.to_string(),
            other => panic!("expected a script, got {other:?}"),
        }
    };
    assert_eq!(script(r#"<script xml:space="preserve">"#), "\n  go();\r\n");
    assert_eq!(script("<script>"), "go();");
    assert_eq!(script(r#"<script xml:space="default">"#), "go();");
    // The value is read as XML reads it.
    assert_eq!(
        script(r#"<script xml:space="&#112;reserve">"#),
        "\n  go();\r\n"
    );
    assert_eq!(
        script(r#"<script xml:space=" preserve ">"#),
        "\n  go();\r\n"
    );
    assert_eq!(script(r#"<script xml:space="keep">"#), "go();");
}

#[test]
fn the_reader_inherits_xml_space_from_an_ancestor() {
    let script_of = |doc: &str| {
        let chart = parse_xml(doc).unwrap_or_else(|e| panic!("{e}"));
        match &chart.states[0].on_entry[0].kind {
            ActionKind::Script { content } => content.to_string(),
            other => panic!("expected a script, got {other:?}"),
        }
    };
    let doc = |root: &str, onentry: &str| {
        format!(
            r#"<scxml xmlns="{SCXML_NS}" initial="a"{root}><final id="a"><onentry{onentry}><script> go(); </script></onentry></final></scxml>"#
        )
    };
    assert_eq!(script_of(&doc(r#" xml:space="preserve""#, "")), " go(); ");
    assert_eq!(script_of(&doc("", r#" xml:space="preserve""#)), " go(); ");
    // A nearer ancestor overrides a farther one.
    assert_eq!(
        script_of(&doc(r#" xml:space="preserve""#, r#" xml:space="default""#)),
        "go();"
    );
    // A value XML does not define leaves the inherited one in force.
    assert_eq!(
        script_of(&doc(r#" xml:space="preserve""#, r#" xml:space="other""#)),
        " go(); "
    );
    // A sibling's xml:space does not reach the next element.
    let chart = parse_xml(&format!(
        r#"<scxml xmlns="{SCXML_NS}" initial="a"><final id="a"><onentry><log xml:space="preserve"></log><script> go(); </script></onentry></final></scxml>"#
    ))
    .unwrap();
    assert_eq!(
        chart.states[0].on_entry[1].kind,
        ActionKind::Script {
            content: "go();".into()
        }
    );
}

#[test]
fn script_whitespace_at_the_ends_survives_the_xml_round_trip() {
    for content in ["\n  go();\r\n", " go();", "go();\t", "  ", "\r"] {
        let mut s = State::final_state("a");
        s.on_entry.push(Action::script(content));
        let chart = Statechart::new("a", vec![s]);
        let xml = to_xml(&chart).unwrap();
        assert!(xml.contains(r#"<script xml:space="preserve">"#), "{xml}");
        let again = parse_xml(&xml).unwrap_or_else(|e| panic!("{e}\n{xml}"));
        assert_eq!(again, chart, "{content:?}\n{xml}");
    }
    // A script that holds a noncharacter XML cannot hold is refused, so no
    // white space beside it can be lost.
    for content in ["x \u{FFFF}", "\u{FFFE} x"] {
        let mut s = State::final_state("a");
        s.on_entry.push(Action::script(content));
        assert!(
            to_xml(&Statechart::new("a", vec![s])).is_err(),
            "{content:?}"
        );
    }
    let mut s = State::final_state("a");
    s.on_entry.push(Action::script("go();\n stop();"));
    assert!(
        to_xml(&Statechart::new("a", vec![s]))
            .unwrap()
            .contains("<script>go();")
    );
}

#[test]
fn the_reader_refuses_characters_xml_does_not_allow() {
    let limits = scxml::sanitize::InputLimits::default();
    let doc = |body: &str| {
        format!(
            r#"<scxml xmlns="{SCXML_NS}" version="1.0" initial="a"><state id="a"><onentry>{body}</onentry><transition event="go" target="b"/></state><final id="b"/></scxml>"#
        )
    };
    for body in [
        r#"<log label="x&#1;y"/>"#,
        "<script>p&#2;q</script>",
        r#"<log label="x&#xFFFE;y"/>"#,
        "<script>p&#xFFFF;q</script>",
        "<script>p\u{1}q</script>",
        "<log label=\"x\u{FFFE}y\"/>",
        "<!-- \u{B} --><log/>",
    ] {
        let xml = doc(body);
        for result in [
            parse_xml(&xml),
            scxml::sanitize::parse_untrusted(&xml, &limits),
        ] {
            let err = result.expect_err(body).to_string();
            assert!(
                err.contains("which XML 1.0 does not allow"),
                "{body}: {err}"
            );
            assert!(err.contains("line 1"), "{body}: {err}");
        }
    }
    // A reference in text the reader does not keep is refused too.
    let xml =
        format!(r#"<scxml xmlns="{SCXML_NS}" initial="a"><final id="a">&#1;</final></scxml>"#);
    assert!(parse_xml(&xml).is_err());
    // Characters in Char are read, raw or as references.
    let xml = doc("<log label=\"&#9;&#133;&#xD7FF;&#xE000;&#xFFFD;&#x10FFFF;\u{85}\"/>");
    let chart = parse_xml(&xml).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(
        first_log(&chart).0.as_deref(),
        Some("\t\u{85}\u{D7FF}\u{E000}\u{FFFD}\u{10FFFF}\u{85}")
    );
}

#[test]
fn a_namespace_is_bound_by_its_value_with_references_replaced() {
    let limits = scxml::sanitize::InputLimits::default();
    let both = |doc: &str| {
        [
            parse_xml(doc),
            scxml::sanitize::parse_untrusted(doc, &limits),
        ]
    };
    let ext = "http://gnomes.dev/scxm&#108;";
    let scxml = "http://www.w3.org/2005/07/scxm&#108;";
    // The extension's namespace spelled with a reference is the extension.
    let quorum = format!(
        r#"<scxml xmlns="{SCXML_NS}" xmlns:gnomes="{ext}" version="1.0" initial="a"><state id="a"><transition event="go" target="b" gnomes:quorum="2"/></state><final id="b"/></scxml>"#
    );
    for read in both(&quorum) {
        let chart = read.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(chart.states[0].transitions[0].quorum, Some(2));
    }
    let action = format!(
        r#"<scxml xmlns="{SCXML_NS}" xmlns:g="{ext}" version="1.0" initial="a"><state id="a"><onentry><g:action name="notify"><g:param name="to" value="ops"/></g:action></onentry><transition event="go" target="b"/></state><final id="b"/></scxml>"#
    );
    for read in both(&action) {
        let chart = read.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(
            chart.states[0].on_entry[0].kind,
            ActionKind::Custom {
                name: "notify".into(),
                params: vec![("to".into(), "ops".into())],
            }
        );
    }
    // The SCXML namespace spelled with a reference, under a prefix and as
    // the default namespace.
    let prefixed = format!(
        r#"<scxml xmlns="{SCXML_NS}" xmlns:s="{scxml}" version="1.0" initial="a"><state id="a"><transition event="go" target="b"/><s:transition event="skip" target="b"/></state><final id="b"/></scxml>"#
    );
    for read in both(&prefixed) {
        let chart = read.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(chart.states[0].transitions.len(), 2);
        assert_eq!(
            chart.states[0].transitions[1].event.as_deref(),
            Some("skip")
        );
    }
    let default =
        format!(r#"<scxml xmlns="{scxml}" version="1.0" initial="a"><final id="a"/></scxml>"#);
    for read in both(&default) {
        assert_eq!(read.unwrap_or_else(|e| panic!("{e}")).initial, ["a"]);
    }

    // A namespace whose value is the text of those references is another
    // namespace: the reference is read once.
    let foreign = "http://gnomes.dev/scxm&amp;#108;";
    let look_alike = format!(
        r#"<scxml xmlns="{SCXML_NS}" xmlns:g="{foreign}" version="1.0" initial="a"><state id="a"><onentry><g:action name="notify"/></onentry><transition event="go" target="b" g:quorum="2"/></state><final id="b"/></scxml>"#
    );
    for read in both(&look_alike) {
        let chart = read.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(chart.states[0].transitions[0].quorum, None);
        assert_eq!(
            chart.states[0].on_entry[0].kind,
            ActionKind::Custom {
                name: "g:action".into(),
                params: vec![],
            }
        );
    }
    let reserved = look_alike
        .replace("xmlns:g=", "xmlns:gnomes=")
        .replace("g:", "gnomes:");
    for read in both(&reserved) {
        let chart = read.unwrap_or_else(|e| panic!("{e}"));
        assert_eq!(chart.states[0].transitions[0].quorum, None);
    }
    let other_default = r#"<scxml xmlns="http://www.w3.org/2005/07/scxm&amp;#108;" initial="a"><final id="a"/></scxml>"#;
    for read in both(other_default) {
        let err = read.unwrap_err().to_string();
        assert!(
            err.contains("the namespace 'http://www.w3.org/2005/07/scxm&#108;'"),
            "{err}"
        );
    }

    // The reserved namespaces of XML are compared by that value too.
    let xml_ns = "http://www.w3.org/XML/1998/namespac&#101;";
    let declared = format!(
        r#"<scxml xmlns="{SCXML_NS}" xmlns:xml="{xml_ns}" initial="a"><final id="a"/></scxml>"#
    );
    for read in both(&declared) {
        read.unwrap_or_else(|e| panic!("{e}"));
    }
    let misbound = declared.replace("xmlns:xml=", "xmlns:p=");
    for read in both(&misbound) {
        assert!(read.is_err());
    }
}

/// A document with a slot in every place the reader reads a reference:
/// text directly in `<scxml>`, in a state, in `<onentry>`, in `<datamodel>`,
/// in the content of `<data>` and of a foreign element (both skipped), in a
/// script, in a transition, and in an attribute value. `fill(k)` is the text
/// of slot `k`.
fn reference_slots(fill: impl Fn(usize) -> String) -> String {
    format!(
        r#"<scxml xmlns="{SCXML_NS}" version="1.0" initial="a">{}<datamodel>{}<data id="d">{}</data></datamodel><state id="a">{}<onentry>{}<log label="x{}"/><script>s{}</script></onentry><transition event="go" target="b">{}<f:x xmlns:f="urn:x">{}</f:x></transition></state><final id="b"/></scxml>"#,
        fill(0),
        fill(1),
        fill(2),
        fill(3),
        fill(4),
        fill(5),
        fill(6),
        fill(7),
        fill(8)
    )
}

#[test]
fn the_reader_resolves_only_the_five_predefined_entities() {
    let limits = scxml::sanitize::InputLimits::default();
    let both = |doc: &str| {
        [
            parse_xml(doc),
            scxml::sanitize::parse_untrusted(doc, &limits),
        ]
    };
    // The five and character references to allowed characters resolve
    // everywhere, also in text the reader does not keep.
    let resolved = "&amp;&lt;&gt;&apos;&quot;&#65;&#x42;";
    let doc = reference_slots(|_| resolved.to_string());
    for read in both(&doc) {
        let chart = read.unwrap_or_else(|e| panic!("{e}"));
        let entry = &chart.states[0].on_entry;
        assert_eq!(
            entry[0].kind,
            ActionKind::Log {
                label: Some("x&<>'\"AB".into()),
                expr: None
            }
        );
        assert_eq!(
            entry[1].kind,
            ActionKind::Script {
                content: "s&<>'\"AB".into()
            }
        );
    }
    // A character reference that names no character XML allows, and an
    // entity other than the five, are refused by name in every slot. `&nbsp;`
    // is one that quick-xml resolves when its escape-html feature is on.
    for reference in [
        "&#0;",
        "&#xD800;",
        "&#xD800;&#xDC00;",
        "&#x110000;",
        "&#;",
        "&more;",
        "&nbsp;",
    ] {
        let name = reference.split(';').next().unwrap();
        for slot in 0..9 {
            let doc = reference_slots(|k| {
                if k == slot {
                    reference.to_string()
                } else {
                    String::new()
                }
            });
            for read in both(&doc) {
                let err = read
                    .expect_err(&format!("{reference} in slot {slot}"))
                    .to_string();
                let shown = format!("'{name};'");
                assert!(err.contains(&shown), "{reference} in slot {slot}: {err}");
            }
        }
    }
    // An entity a DOCTYPE declares is refused rather than dropped: the
    // reader does not read the declaration, so it cannot put in the
    // transition the entity stands for.
    let declared = format!(
        r#"<!DOCTYPE scxml [<!ENTITY more "<transition event='cancel' target='b'/>">]><scxml xmlns="{SCXML_NS}" version="1.0" initial="a"><state id="a">&more;<transition event="go" target="b"/></state><final id="b"/></scxml>"#
    );
    let err = parse_xml(&declared).unwrap_err().to_string();
    assert!(err.contains("unknown entity '&more;'"), "{err}");
    assert!(
        scxml::sanitize::parse_untrusted(&declared, &limits).is_err(),
        "the untrusted entry refuses a DOCTYPE"
    );
}

#[test]
fn xml_writes_del_and_c1_controls_as_references() {
    let mut s = State::final_state("a");
    s.on_entry
        .push(Action::log(Some("x\u{85}y\u{7F}z".into()), None));
    s.on_entry.push(Action::script("p\u{9F}q"));
    let chart = Statechart::new("a", vec![s]);
    let xml = to_xml(&chart).unwrap();
    assert!(xml.contains(r#"label="x&#133;y&#127;z""#), "{xml}");
    assert!(xml.contains("<script>p&#159;q</script>"), "{xml}");
    let again = parse_xml(&xml).unwrap_or_else(|e| panic!("{e}\n{xml}"));
    assert_eq!(again, chart, "{xml}");
}

#[cfg(feature = "json")]
#[test]
fn xml_refuses_characters_xml_cannot_hold() {
    use scxml::{Field, ScxmlError, TextFault};
    // XML 1.0 holds no C0 control but tab, LF and CR, not even as a
    // reference: the writer refuses a chart that holds one.
    let chart = log_chart("a\u{1}b", "e");
    assert_eq!(
        to_xml(&chart),
        Err(ScxmlError::UnsafeText {
            context: Field::LogLabel,
            state: Some("a".into()),
            transition: None,
            text: "a\u{1}b".into(),
            fault: TextFault::Character('\u{1}'),
        })
    );
    // A state id is an identifier position.
    let chart = chart_of(&["s", "s\u{1}"], &[("s", "go", "s\u{1}")]);
    assert_eq!(
        to_xml(&chart),
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::TransitionTarget,
            state: Some("s".into()),
            transition: Some(0),
            id: "s\u{1}".into(),
            fault: TextFault::Character('\u{1}'),
        })
    );
    let chart = chart_of(&["s\u{1}"], &[]);
    assert_eq!(
        to_xml(&chart),
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::ChartInitial,
            state: None,
            transition: None,
            id: "s\u{1}".into(),
            fault: TextFault::Character('\u{1}'),
        })
    );
    let chart = chart_of(&["s\u{1}"], &[]).with_initial(Vec::<&str>::new());
    assert_eq!(
        to_xml(&chart),
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::StateId,
            state: Some("s\u{1}".into()),
            transition: None,
            id: "s\u{1}".into(),
            fault: TextFault::Character('\u{1}'),
        })
    );
    // A script is a text position.
    let mut s = State::final_state("a");
    s.on_entry.push(Action::script("go(\u{7});"));
    assert_eq!(
        to_xml(&Statechart::new("a", vec![s])),
        Err(ScxmlError::UnsafeText {
            context: Field::ScriptContent,
            state: Some("a".into()),
            transition: None,
            text: "go(\u{7});".into(),
            fault: TextFault::Character('\u{7}'),
        })
    );
    // Nothing is written for a refused chart.
    let mut out = String::new();
    assert!(scxml::export::xml::write_xml(&log_chart("\u{0}", "e"), &mut out).is_err());
    assert!(out.is_empty(), "{out}");
}

#[test]
fn script_text_keeps_raw_newlines() {
    let content = "let a = 1;\nlet b = \"two\";\r\nif (a < b && b > 0) { go(); }";
    let mut s = State::final_state("a");
    s.on_entry.push(Action::script(content));
    let chart = Statechart::new("a", vec![s]);
    let xml = to_xml(&chart).unwrap();
    assert!(
        xml.contains("<script>let a = 1;\nlet b = \"two\";"),
        "a newline and a quotation mark in a script are written as they are:\n{xml}"
    );
    let again = parse_xml(&xml).unwrap_or_else(|e| panic!("{e}\n{xml}"));
    assert_eq!(again, chart, "{xml}");
}

// ── An independent XML parser as the oracle ───────────────────────────

/// Strings with every class of character, for every position of a chart.
fn hostile_strings() -> Vec<String> {
    let mut list: Vec<String> = [
        "plain",
        "",
        " lead",
        "trail ",
        "a b",
        "<&>\"'",
        "]]>",
        "\t\n\r",
        "&amp;",
        "&#1;",
        "--",
        "<!--",
        "?>",
        "a:b",
        "\u{7F}",
        "\u{85}",
        "\u{9F}",
        "\u{A0}",
        "\u{FFFE}",
        "\u{FFFF}",
        "x \u{FFFF}",
        "\u{FFFE} x",
        "\u{FFFD}",
        "\u{D7FF}",
        "\u{E000}",
        "\u{10000}",
        "\u{10FFFF}",
        "\u{2028}",
        "\u{FEFF}",
        "\u{2401}",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    list.extend((0u32..0x20).map(|c| format!("x{}y", char::from_u32(c).unwrap())));
    // A valid delay, white space alone, a lone combining mark, and lengths
    // at and just past the identifier and free-form bounds.
    list.extend(["PT1S".to_string(), " ".to_string(), "\u{301}".to_string()]);
    list.extend([256, 257, 4096, 4097].map(|n| "a".repeat(n)));
    list
}

/// One chart per position that holds the string `v`.
fn charts_holding(v: &str) -> Vec<(&'static str, Statechart)> {
    use scxml::model::{
        DataItem, DataModel, DataValue, ElseIf, Invoke, InvokeSource, SendMessage, ValueOrExpr,
    };
    let act = |kind: ActionKind| Action { kind };
    let with_entry = |actions: Vec<Action>| {
        let mut s = State::atomic("a");
        s.on_entry = actions;
        s.transitions.push(Transition::new("go", "b"));
        Statechart::new("a", vec![s, State::final_state("b")])
    };
    let mut charts = vec![];
    let mut s = State::atomic(v);
    s.transitions.push(Transition::new("go", v));
    charts.push(("state-id", Statechart::new(v, vec![s])));
    charts.push((
        "data",
        Statechart::new("a", vec![State::final_state("a")]).with_datamodel(DataModel {
            items: vec![
                DataItem {
                    id: v.into(),
                    value: Some(DataValue::Expr(v.into())),
                },
                DataItem {
                    id: "d2".into(),
                    value: Some(DataValue::Src(v.into())),
                },
            ],
        }),
    ));
    let mut a = State::atomic("a");
    a.transitions.push(
        Transition::new(v, "b")
            .with_guard(v)
            .with_delay(v)
            .with_quorum(2),
    );
    charts.push((
        "transition",
        Statechart::new("a", vec![a, State::final_state("b")]),
    ));
    let mut actions = with_entry(vec![
        Action::log(Some(v.into()), Some(v.into())),
        Action::assign(v, v),
        act(ActionKind::Send {
            message: SendMessage::event(v),
            target: Some(ValueOrExpr::Value(v.into())),
            send_type: None,
            id: None,
            delay: Some(ValueOrExpr::Value(v.into())),
        }),
        Action::cancel(v),
        Action::raise(v),
        act(ActionKind::Foreach {
            array: v.into(),
            item: v.into(),
            index: Some(v.into()),
            actions: vec![Action::raise(v)],
        }),
        act(ActionKind::If {
            cond: v.into(),
            actions: vec![Action::log(Some(v.into()), None)],
            else_ifs: vec![ElseIf {
                cond: v.into(),
                actions: Vec::new(),
            }],
            else_actions: Some(Vec::new()),
        }),
    ]);
    actions.states[0].invokes.push(Invoke {
        id: Some(ValueOrExpr::Value(v.into())),
        invoke_type: Some(ValueOrExpr::Value(v.into())),
        source: Some(InvokeSource::Src(ValueOrExpr::Value(v.into()))),
        ..Invoke::new()
    });
    charts.push(("actions", actions));
    charts.push((
        "script",
        with_entry(vec![
            Action::script(v),
            Action::script(format!(" {v} ")),
            Action::script(format!("\n{v}\r\n")),
        ]),
    ));
    charts.push((
        "custom",
        with_entry(vec![act(ActionKind::Custom {
            name: v.into(),
            params: vec![(v.into(), v.into())],
        })]),
    ));
    let mut c = Statechart::new("a", vec![State::final_state("a")]);
    c.name = Some(v.into());
    c.version = v.into();
    charts.push(("chart", c));
    charts.extend(
        inline_places(v)
            .into_iter()
            .map(|(place, _, _, chart)| (place, chart)),
    );
    charts
}

/// Charts of a shape the reader bounds or refuses.
fn shaped_charts() -> Vec<(String, Statechart)> {
    let mut charts: Vec<(String, Statechart)> = EXAMPLES
        .iter()
        .map(|name| (format!("example-{name}"), example(name)))
        .collect();
    for levels in [32, 33, 200] {
        let mut s = State::final_state("a");
        s.on_entry.push(nested_ifs(levels));
        charts.push((format!("ifs-{levels}"), Statechart::new("a", vec![s])));
    }
    // Every field the writer writes, once with every value arm and once
    // with every expression arm and the other form of each choice.
    let strings = |prefix: &str, n: usize| -> Vec<String> {
        (0..n).map(|i| format!("{prefix}{i}")).collect()
    };
    // Inline content of markup, references, a CDATA section, a comment and a
    // processing instruction, and a text.
    let inline_contents: Vec<String> = WELL_FORMED_CONTENT
        .iter()
        .take(4)
        .chain(["<?pi data?><!-- c --><![CDATA[x<y]]>"].iter())
        .map(|s| s.to_string())
        .collect();
    for (name, arms) in [("value-arms", 0), ("expr-arms", u32::MAX)] {
        let base = xml_ids_round_trip::chart(&strings("s", 4), &strings("e", 2), &strings("d", 1));
        charts.push((
            format!("every-field-{name}"),
            xml_ids_round_trip::with_every_field(
                base,
                &strings("t", 13),
                &strings("n", 3),
                &inline_contents,
                arms,
            ),
        ));
    }
    charts.push((
        "several-initial-ids".into(),
        chart_with_several_initial_targets(),
    ));
    for (i, text) in WELL_FORMED_CONTENT.iter().enumerate() {
        for (place, _, _, chart) in inline_places(text) {
            charts.push((format!("inline-{place}-{i}"), chart));
        }
    }
    for extra in [0, 1, 2] {
        let deepest = scxml::DEFAULT_MAX_DEPTH + extra;
        let mut state = State::atomic(format!("l{deepest}"));
        state.on_entry.push(Action::custom("deep"));
        for level in (0..deepest).rev() {
            state = State::compound(format!("l{level}"), format!("l{}", level + 1), vec![state]);
        }
        charts.push((
            format!("depth-plus-{extra}"),
            Statechart::new("l0", vec![state]),
        ));
    }
    let mut h = State::history("h", scxml::model::HistoryKind::Shallow);
    h.on_entry.push(Action::custom("unwritten"));
    h.transitions.push(Transition::eventless("x"));
    charts.push((
        "history-actions".into(),
        Statechart::new(
            "p",
            vec![State::compound("p", "x", vec![State::atomic("x"), h])],
        ),
    ));
    charts.push((
        "history-top".into(),
        Statechart::new(
            "a",
            vec![
                State::final_state("a"),
                State::history("h", scxml::model::HistoryKind::Deep),
            ],
        ),
    ));
    charts
}

/// Documents the tests of this file give the reader; the oracle checks that
/// each one the reader accepts is well-formed for an independent parser.
fn reader_documents() -> Vec<(&'static str, String)> {
    let ns = SCXML_NS;
    let ext = EXT_NS;
    vec![
        (
            "plain",
            format!(r#"<scxml xmlns="{ns}" initial="a"><final id="a"/></scxml>"#),
        ),
        (
            "no-namespace",
            r#"<scxml initial="a"><final id="a"/></scxml>"#.to_string(),
        ),
        (
            "definition-version",
            format!(
                r#"<scxml xmlns="{ns}" xmlns:gnomes="{ext}" version="1.0" initial="a" gnomes:definition-version="v7"><final id="a"/></scxml>"#
            ),
        ),
        (
            "xml-space",
            format!(
                r#"<scxml xmlns="{ns}" initial="a" xml:space="preserve"><final id="a"><onentry><script xml:space="&#112;reserve"> go(); </script></onentry></final></scxml>"#
            ),
        ),
        (
            "references",
            format!(
                r#"<scxml xmlns="{ns}" initial="a"><final id="a"><onentry><log label="&#9;&#133;&#xD7FF;&#xE000;&#xFFFD;&#x10FFFF;&lt;&amp;"/><script>a &lt; b &#13;</script></onentry></final></scxml>"#
            ),
        ),
        (
            "forbidden-reference",
            format!(
                r#"<scxml xmlns="{ns}" initial="a"><final id="a"><onentry><log label="x&#1;y"/></onentry></final></scxml>"#
            ),
        ),
        (
            "forbidden-raw",
            format!(
                r#"<scxml xmlns="{ns}" initial="a"><final id="a"><onentry><script>p{}q</script></onentry></final></scxml>"#,
                '\u{1}'
            ),
        ),
        (
            "noncharacter-reference",
            format!(
                r#"<scxml xmlns="{ns}" initial="a"><final id="a"><onentry><log label="x&#xFFFE;y"/></onentry></final></scxml>"#
            ),
        ),
        (
            "final-initial",
            format!(r#"<scxml xmlns="{ns}" initial="f"><final id="f" initial="z"/></scxml>"#),
        ),
        (
            "invoke",
            format!(
                r#"<scxml xmlns="{ns}" initial="s"><state id="s"><onentry><log label="before"/></onentry><invoke type="scxml" src="child.scxml" id="i"/></state></scxml>"#
            ),
        ),
        (
            "top-history",
            format!(r#"<scxml xmlns="{ns}" initial="a"><final id="a"/><history id="h"/></scxml>"#),
        ),
        (
            "quorum",
            format!(
                r#"<scxml xmlns="{ns}" xmlns:gnomes="{ext}" initial="a"><state id="a"><transition event="go" target="b" gnomes:quorum="2"/></state><final id="b"/></scxml>"#
            ),
        ),
        (
            "namespaces-by-reference",
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxm&#108;" xmlns:gnomes="http://gnomes.dev/scxm&#108;" xmlns:s="http://www.w3.org/2005/07/scxm&#108;" initial="a"><state id="a"><onentry><gnomes:action name="n"><gnomes:param name="p" value="v"/></gnomes:action></onentry><s:transition event="go" target="b" gnomes:quorum="2"/></state><final id="b"/></scxml>"#
                .to_string(),
        ),
        (
            "namespace-look-alike",
            format!(
                r#"<scxml xmlns="{ns}" xmlns:g="http://gnomes.dev/scxm&amp;#108;" initial="a"><state id="a"><onentry><g:action name="n"/></onentry><transition event="go" target="b" g:quorum="2"/></state><final id="b"/></scxml>"#
            ),
        ),
        (
            "predefined-entities-everywhere",
            reference_slots(|_| "&amp;&lt;&gt;&apos;&quot;&#65;".to_string()),
        ),
        (
            "unresolvable-reference-unkept",
            format!(r#"<scxml xmlns="{ns}" initial="a"><final id="a">&#0;</final></scxml>"#),
        ),
        (
            "surrogate-reference-unkept",
            format!(r#"<scxml xmlns="{ns}" initial="a"><final id="a">&#xD800;</final></scxml>"#),
        ),
        (
            "undeclared-entity-unkept",
            format!(r#"<scxml xmlns="{ns}" initial="a"><final id="a">&more;</final></scxml>"#),
        ),
        (
            "html-entity",
            format!(
                r#"<scxml xmlns="{ns}" initial="a"><final id="a"><onentry><log label="a&nbsp;b"/></onentry></final></scxml>"#
            ),
        ),
        (
            "lenient-undeclared-gnomes",
            format!(
                r#"<scxml xmlns="{ns}" initial="a"><final id="a"><onentry><gnomes:action name="n"/></onentry></final></scxml>"#
            ),
        ),
    ]
}

/// With `SCXML_XMLLINT_DIR` set, writes the XML export of every hostile
/// chart the writer accepts to `<dir>/export/`, and the name and the error of
/// every one it refuses to `<dir>/refused.txt`, and every document the
/// reader accepts to `<dir>/reader/`, for `xmllint --noout` to check the
/// written documents. Without it, does nothing.
#[test]
fn xml_oracle_files() {
    let Some(dir) = std::env::var_os("SCXML_XMLLINT_DIR") else {
        return;
    };
    let dir = std::path::PathBuf::from(dir);
    let (export, reader) = (dir.join("export"), dir.join("reader"));
    std::fs::create_dir_all(&export).unwrap();
    std::fs::create_dir_all(&reader).unwrap();
    let mut refused = String::new();
    let mut write = |name: String, chart: &Statechart| match to_xml(chart) {
        Ok(text) => std::fs::write(export.join(format!("{name}.xml")), text).unwrap(),
        Err(error) => refused.push_str(&format!("{name}: {error:?}\n")),
    };
    for (i, v) in hostile_strings().iter().enumerate() {
        for (name, chart) in charts_holding(v) {
            write(format!("{name}-{i:02}"), &chart);
        }
    }
    for (name, chart) in shaped_charts() {
        write(name, &chart);
    }
    std::fs::write(dir.join("refused.txt"), refused).unwrap();
    let limits = scxml::sanitize::InputLimits::default();
    for (name, doc) in reader_documents() {
        let read = parse_xml(&doc).is_ok();
        let untrusted = scxml::sanitize::parse_untrusted(&doc, &limits).is_ok();
        println!("reader {name}: parse_xml {read}, parse_untrusted {untrusted}");
        if read || untrusted {
            std::fs::write(reader.join(format!("{name}.xml")), &doc).unwrap();
        }
    }
    // Every export the reader accepts goes to the reader set as well.
    for entry in std::fs::read_dir(&export).unwrap() {
        let path = entry.unwrap().path();
        let doc = std::fs::read_to_string(&path).unwrap();
        if parse_xml(&doc).is_ok() {
            let name = path.file_name().unwrap().to_string_lossy().to_string();
            std::fs::write(reader.join(format!("export-{name}")), &doc).unwrap();
        }
    }
}

// ── The untrusted entries accept the same text ─────────────────────────

/// A chart that sets every field of every model type, each string field to
/// its own marker. Every literal names every field, so a field added to the
/// model fails to compile here until it is given a marker. The markers are
/// identifiers, and the two delays ISO 8601 durations, so the chart passes
/// every check of the untrusted entries.
#[cfg(feature = "json")]
fn every_text_field() -> (Statechart, usize) {
    use scxml::model::statechart::Extension;
    use scxml::model::{
        Binding, DataItem, DataModel, DataValue, DoneData, ElseIf, Invoke, InvokeData,
        InvokeSource, Param, ParamValue, SendMessage, StateKind, TransitionType, ValueOrExpr,
    };
    let s = |v: &str| v.into();
    let act = |kind: ActionKind| Action { kind };
    let extension = |name: &str, value: &str| Extension {
        name: name.into(),
        value: value.into(),
    };
    let entry = vec![
        act(ActionKind::Raise { event: s("m14") }),
        act(ActionKind::Send {
            message: SendMessage::Event {
                event: ValueOrExpr::Value(s("m15")),
                namelist: vec![],
                params: vec![Param {
                    name: s("m44"),
                    value: ParamValue::Expr(s("m45")),
                }],
            },
            target: Some(ValueOrExpr::Value(s("m16"))),
            send_type: None,
            id: None,
            delay: Some(ValueOrExpr::Value(s("PT2S"))),
        }),
        act(ActionKind::Assign {
            location: s("m17"),
            value: scxml::Content::Expr(s("m18")),
        }),
        act(ActionKind::Log {
            label: Some(s("m19")),
            expr: Some(s("m20")),
        }),
        act(ActionKind::Cancel {
            sendid: ValueOrExpr::Value(s("m21")),
        }),
        act(ActionKind::If {
            cond: s("m22"),
            actions: vec![act(ActionKind::Script { content: s("m23") })],
            else_ifs: vec![ElseIf {
                cond: s("m40"),
                actions: vec![act(ActionKind::Raise { event: s("m41") })],
            }],
            else_actions: Some(vec![act(ActionKind::Raise { event: s("m42") })]),
        }),
        act(ActionKind::Foreach {
            array: s("m24"),
            item: s("m25"),
            index: Some(s("m26")),
            actions: vec![act(ActionKind::Log {
                label: Some(s("m39")),
                expr: None,
            })],
        }),
        act(ActionKind::Custom {
            name: s("m30"),
            params: vec![(s("m31"), s("m32"))],
        }),
    ];
    let child = State {
        id: s("m10"),
        kind: StateKind::Atomic,
        transitions: vec![Transition {
            event: Some(s("m11")),
            guard: Some(s("m12")),
            targets: vec![s("m13")],
            transition_type: TransitionType::External,
            actions: vec![act(ActionKind::Custom {
                name: s("m38"),
                params: vec![],
            })],
            delay: Some(s("PT1S")),
            quorum: Some(2),
            extensions: vec![extension("m54", "m55")],
            children_before: 0,
        }],
        on_entry: vec![],
        on_exit: vec![],
        children: vec![],
        initial: vec![],
        initial_actions: vec![],
        invokes: vec![],
        datamodel: Default::default(),
        donedata: Default::default(),
        extensions: Vec::new(),
    };
    let parent = State {
        id: s("m02"),
        kind: StateKind::Compound,
        transitions: vec![],
        on_entry: entry,
        on_exit: vec![act(ActionKind::Raise { event: s("m37") })],
        children: vec![child],
        initial: vec![s("m10")],
        initial_actions: vec![],
        invokes: vec![Invoke {
            id: Some(ValueOrExpr::Value(s("m29"))),
            invoke_type: Some(ValueOrExpr::Value(s("m27"))),
            source: Some(InvokeSource::Src(ValueOrExpr::Value(s("m28")))),
            autoforward: false,
            data: InvokeData::Params(vec![Param {
                name: s("m46"),
                value: ParamValue::Location(s("m47")),
            }]),
            finalize: vec![],
        }],
        datamodel: DataModel::default(),
        donedata: Default::default(),
        extensions: vec![extension("m52", "m53")],
    };
    let done = State {
        id: s("m13"),
        kind: StateKind::Final,
        transitions: vec![],
        on_entry: vec![],
        on_exit: vec![],
        children: vec![],
        initial: vec![],
        initial_actions: vec![],
        invokes: vec![],
        datamodel: Default::default(),
        donedata: DoneData::Params(vec![Param {
            name: s("m48"),
            value: ParamValue::Expr(s("m49")),
        }]),
        extensions: Vec::new(),
    };
    let chart = Statechart {
        name: Some(s("m01")),
        initial: vec![s("m02")],
        states: vec![parent, done],
        datamodel: DataModel {
            items: vec![
                DataItem {
                    id: s("m03"),
                    value: Some(DataValue::Expr(s("m04"))),
                },
                DataItem {
                    id: s("m43"),
                    value: Some(DataValue::Src(s("m05"))),
                },
            ],
        },
        binding: Binding::Early,
        version: s("m06"),
        xmlns: s("m07"),
        script: None,
        datamodel_language: None,
        extensions: vec![extension("m50", "m51")],
    };
    // String fields set: 8 on the chart and its two data items, 4 state ids
    // and initials, 4 on the transition, 26 in the actions (one of them in
    // the body of the foreach, a free-form field, which only the text pass
    // reads), 6 in the params of a send, an invocation and done data, and 6
    // in the extension attributes of the chart, a state and a transition.
    (chart, 54)
}

/// Whether a string is one of the markers of `every_text_field`.
#[cfg(feature = "json")]
fn is_marker(v: &str) -> bool {
    matches!(v, "PT1S" | "PT2S")
        || (v.len() == 3 && v.starts_with('m') && v[1..].chars().all(|c| c.is_ascii_digit()))
}

/// The markers of a JSON value, with the count of string leaves holding one.
#[cfg(feature = "json")]
fn markers(value: &serde_json::Value, found: &mut Vec<String>) {
    match value {
        serde_json::Value::String(v) if is_marker(v) => found.push(v.clone()),
        serde_json::Value::Array(items) => items.iter().for_each(|v| markers(v, found)),
        serde_json::Value::Object(map) => map.values().for_each(|v| markers(v, found)),
        _ => {}
    }
}

/// The value with every string leaf equal to `marker` replaced by `with`.
#[cfg(feature = "json")]
fn replace_marker(value: &mut serde_json::Value, marker: &str, with: &str) {
    match value {
        serde_json::Value::String(v) if v == marker => *v = with.to_string(),
        serde_json::Value::Array(items) => items
            .iter_mut()
            .for_each(|v| replace_marker(v, marker, with)),
        serde_json::Value::Object(map) => map
            .values_mut()
            .for_each(|v| replace_marker(v, marker, with)),
        _ => {}
    }
}

#[cfg(feature = "json")]
#[test]
fn the_json_entry_refuses_a_noncharacter_in_every_text_field() {
    let limits = scxml::sanitize::InputLimits::default();
    let (chart, fields) = every_text_field();
    let template = scxml::export::json::to_json(&chart).unwrap();
    let text = template.to_string();
    let accepted = scxml::sanitize::parse_json_untrusted(&text, &limits)
        .unwrap_or_else(|e| panic!("the template is refused: {e}\n{text}"));
    assert_eq!(accepted, chart);
    let mut found = Vec::new();
    markers(&template, &mut found);
    assert_eq!(found.len(), fields, "{found:?}");
    found.sort();
    found.dedup();
    // Each marker in turn, everywhere it stands, so that ids and the
    // initials and targets naming them change together.
    for marker in &found {
        for ch in ['\u{FFFE}', '\u{FFFF}'] {
            let mut value = template.clone();
            let with = format!("{}{ch}{}", &marker[..1], &marker[1..]);
            replace_marker(&mut value, marker, &with);
            let err = scxml::sanitize::parse_json_untrusted(&value.to_string(), &limits)
                .expect_err(&format!("{marker} with U+{:04X}", ch as u32))
                .to_string();
            let named = format!("U+{:04X}", ch as u32);
            let escaped = format!("\\u{{{:x}}}", ch as u32);
            assert!(
                err.contains(&named) || err.contains(&escaped),
                "{marker}: {err}"
            );
        }
    }
}

#[cfg(feature = "json")]
#[test]
fn the_text_pass_reads_the_actions_inside_a_foreach() {
    let limits = scxml::sanitize::InputLimits::default();
    let json = r#"{"initial": ["a"],"states":[{"id":"a","kind":"final","on_entry":[{"kind":{"type":"foreach","array":"xs","item":"i","actions":[{"kind":{"type":"log","label":"x\ufffey"}}]}}]}]}"#;
    let err = scxml::sanitize::parse_json_untrusted(json, &limits).unwrap_err();
    assert!(
        matches!(
            err,
            scxml::ScxmlError::UnsafeText {
                context: scxml::Field::LogLabel,
                fault: scxml::TextFault::Character('\u{FFFE}'),
                ..
            }
        ),
        "{err}"
    );
    // DEL is a character XML carries, so the XML entry reads it and the
    // text pass refuses it.
    let xml = format!(
        r#"<scxml xmlns="{SCXML_NS}" version="1.0" initial="a"><final id="a"><onentry><foreach array="xs" item="i"><log label="a&#127;b"/></foreach></onentry></final></scxml>"#
    );
    let err = scxml::sanitize::parse_untrusted(&xml, &limits)
        .unwrap_err()
        .to_string();
    assert!(err.contains("holds the character U+007F"), "{err}");
}

#[cfg(feature = "xstate")]
#[test]
fn the_xstate_entry_refuses_a_noncharacter_in_every_string_it_keeps() {
    // The strict XState entry runs the same text pass. Every string it keeps
    // lands in an identifier position: the machine id, state keys, events,
    // guards, targets, action names and delays.
    let limits = scxml::sanitize::InputLimits::default();
    let machine = |id: &str, key: &str, event: &str, guard: &str, action: &str, delay: &str| {
        serde_json::json!({
            "id": id,
            "initial": key,
            "states": {
                key: {
                    "entry": [action],
                    "on": { event: { "target": "done", "guard": guard } },
                    "after": { delay: { "target": "done" } }
                },
                "done": { "type": "final" }
            }
        })
        .to_string()
    };
    let plain = machine("m", "a", "GO", "ok", "act", "1000");
    scxml::xstate::parse_xstate_untrusted(&plain, &limits).unwrap_or_else(|e| panic!("{e}"));
    for ch in ['\u{FFFE}', '\u{FFFF}'] {
        let x = |v: &str| format!("{v}{ch}");
        for doc in [
            machine(&x("m"), "a", "GO", "ok", "act", "1000"),
            machine("m", &x("a"), "GO", "ok", "act", "1000"),
            machine("m", "a", &x("GO"), "ok", "act", "1000"),
            machine("m", "a", "GO", &x("ok"), "act", "1000"),
            machine("m", "a", "GO", "ok", &x("act"), "1000"),
            machine("m", "a", "GO", "ok", "act", &x("PT1S")),
        ] {
            let err = scxml::xstate::parse_xstate_untrusted(&doc, &limits)
                .expect_err(&doc)
                .to_string()
                .to_lowercase();
            assert!(err.contains(&format!("{:x}", ch as u32)), "{doc}: {err}");
        }
    }
}

/// A string written in XML so that it reads back as itself: markup as
/// entities and every character outside printable ASCII as a character
/// reference.
#[cfg(feature = "json")]
fn faithful_xml(v: &str) -> String {
    v.chars()
        .map(|c| match c {
            '&' => "&amp;".to_string(),
            '<' => "&lt;".to_string(),
            '>' => "&gt;".to_string(),
            '"' => "&quot;".to_string(),
            '\'' => "&apos;".to_string(),
            ' '..='~' => c.to_string(),
            _ => format!("&#x{:X};", c as u32),
        })
        .collect()
}

/// The JSON and XML texts of the chart `name` of `charts_holding(v)`, the
/// XML written so that it reads back as `v` wherever `v` stands.
#[cfg(feature = "json")]
fn both_texts(v: &str, name: &str) -> (String, String) {
    const HOLE: &str = "zqzqzq";
    let pick = |charts: Vec<(&'static str, Statechart)>| {
        charts.into_iter().find(|(n, _)| *n == name).unwrap().1
    };
    let json = scxml::export::json::to_json_string(&pick(charts_holding(v))).unwrap();
    let xml = to_xml(&pick(charts_holding(HOLE)))
        .unwrap()
        .replace(HOLE, &faithful_xml(v));
    (json, xml)
}

#[cfg(feature = "json")]
#[test]
fn ids_with_white_space_around_them() {
    use scxml::{Field, ScxmlError, TextFault};
    // In XML an id's type is ID, whose white space collapses, so ` lead` is
    // read as the id `lead`; in JSON the string is the value, and it holds
    // white space. The writer refuses such an id, since it would not read
    // back as itself.
    let limits = scxml::sanitize::InputLimits::default();
    for (v, id) in [(" lead", "lead"), ("trail ", "trail")] {
        for name in ["state-id", "data"] {
            let (json, xml) = both_texts(v, name);
            let chart = scxml::sanitize::parse_untrusted(&xml, &limits)
                .unwrap_or_else(|e| panic!("{name} {v:?}: {e}"));
            let read = match name {
                "state-id" => chart.states[0].id.clone(),
                _ => chart.datamodel.items[0].id.clone(),
            };
            assert_eq!(read, id, "{name} {v:?}");
            assert!(
                scxml::sanitize::parse_json_untrusted(&json, &limits).is_err(),
                "{name} {v:?}"
            );
            let chart = charts_holding(v)
                .into_iter()
                .find(|(n, _)| *n == name)
                .unwrap()
                .1;
            // The chart's initial names the state, and it is checked first.
            let context = match name {
                "state-id" => Field::ChartInitial,
                _ => Field::DataId,
            };
            assert_eq!(
                to_xml(&chart),
                Err(ScxmlError::UnsafeIdentifier {
                    context,
                    state: None,
                    transition: None,
                    id: v.into(),
                    fault: TextFault::Character(' '),
                }),
                "{name} {v:?}"
            );
        }
    }
    // White space inside an id is refused by both readers.
    for name in ["state-id", "data"] {
        let (json, xml) = both_texts("a b", name);
        assert!(
            scxml::sanitize::parse_untrusted(&xml, &limits).is_err(),
            "{name}"
        );
        assert!(
            scxml::sanitize::parse_json_untrusted(&json, &limits).is_err(),
            "{name}"
        );
    }
}

/// The fields of `every_text_field` by the position `charts_holding` names
/// for them, or `params` and `extensions` for the params and the extension
/// attributes, each given every hostile string alone, the others kept valid.
/// A marker stands for its field; `target-alone` is the transition's target
/// without the id of the state it names, and `initial-alone` the initial of
/// the compound state without the id of its child. The chart's xmlns (m07)
/// has no place: XML always reads the SCXML namespace.
#[cfg(feature = "json")]
const POSITIONS: [(&str, &[&str]); 9] = [
    ("state-id", &["m02", "m10", "m13", "initial-alone"]),
    ("data", &["m03", "m04", "m43", "m05"]),
    ("transition", &["m11", "m12", "PT1S", "target-alone"]),
    (
        "actions",
        &[
            "m14", "m15", "m16", "PT2S", "m17", "m18", "m19", "m20", "m21", "m22", "m24", "m25",
            "m26", "m27", "m28", "m29", "m37", "m39", "m40", "m41", "m42",
        ],
    ),
    ("script", &["m23"]),
    ("custom", &["m30", "m31", "m32", "m38"]),
    ("chart", &["m01", "m06"]),
    ("params", &["m44", "m45", "m46", "m47", "m48", "m49"]),
    ("extensions", &["m50", "m51", "m52", "m53", "m54", "m55"]),
];

/// The markers of `every_text_field` that are names the readers read
/// without the XML white space at their ends: the chart's name, a custom
/// action's name and its param's name, and the name of a param of a send, an
/// invocation and done data.
#[cfg(feature = "json")]
const NAME_MARKERS: [&str; 7] = ["m01", "m30", "m31", "m38", "m44", "m46", "m48"];

/// The name the marker `marker` of `NAME_MARKERS` stands for, read from a
/// chart of the shape of `every_text_field`.
#[cfg(feature = "json")]
fn name_of(chart: &Statechart, marker: &str) -> Option<String> {
    use scxml::model::{DoneData, InvokeData, SendMessage};
    let parent = chart.states.first()?;
    let custom = |action: &Action| match &action.kind {
        ActionKind::Custom { name, params } => Some((name.clone(), params.clone())),
        _ => None,
    };
    let name = match marker {
        "m01" => chart.name.clone()?,
        "m30" => custom(parent.on_entry.last()?)?.0,
        "m31" => custom(parent.on_entry.last()?)?.1.first()?.0.clone(),
        "m38" => {
            custom(
                parent
                    .children
                    .first()?
                    .transitions
                    .first()?
                    .actions
                    .first()?,
            )?
            .0
        }
        "m44" => match &parent.on_entry.get(1)?.kind {
            ActionKind::Send {
                message: SendMessage::Event { params, .. },
                ..
            } => params.first()?.name.clone(),
            _ => return None,
        },
        "m46" => match &parent.invokes.first()?.data {
            InvokeData::Params(params) => params.first()?.name.clone(),
            InvokeData::Namelist(_) => return None,
        },
        "m48" => match &chart.states.get(1)?.donedata {
            DoneData::Params(params) => params.first()?.name.clone(),
            DoneData::Content(_) => return None,
        },
        _ => return None,
    };
    Some(name.to_string())
}

/// The markers of `every_text_field` that are ids of the XML type ID or
/// IDREF, which the reader reads without the white space around them: the
/// cancel's send id (m21) and the invocation's id (m29) among them.
#[cfg(feature = "json")]
const ID_MARKERS: [&str; 7] = ["m02", "m10", "m13", "m03", "m43", "m21", "m29"];

/// The markers of `every_text_field` that are names of extension
/// attributes, which XML writes as the names of attributes: as they are, a
/// name holding no reference.
#[cfg(feature = "json")]
const EXTENSION_NAME_MARKERS: [&str; 3] = ["m50", "m52", "m54"];

/// Whether `v` in the id field `field` is written in XML with white space
/// around an id: the ID type collapses that white space, so the text names
/// the id without it, which `ids_with_white_space_around_them` checks. The
/// white space after the name of an attribute is no part of the name
/// either.
#[cfg(feature = "json")]
fn collapses_to_another_id(field: &str, v: &str) -> bool {
    let trimmed = v.trim_matches([' ', '\t', '\n', '\r']);
    (ID_MARKERS.contains(&field) || EXTENSION_NAME_MARKERS.contains(&field))
        && trimmed != v
        && !trimmed.is_empty()
        && !trimmed.contains([' ', '\t', '\n', '\r'])
}

/// The JSON and XML texts of `every_text_field` with `v` in `field` (see
/// `POSITIONS`). The XML text writes `v` so that it reads back as `v`, and
/// its script carries `xml:space="preserve"`, so that XML reads the script
/// text verbatim as JSON does.
#[cfg(feature = "json")]
fn texts_with(field: &str, v: &str) -> (String, String) {
    let (mut chart, _) = every_text_field();
    // The writer writes only the SCXML namespace, and XML reads only it.
    let mut written_chart = chart.clone();
    written_chart.xmlns = SCXML_NS.into();
    let template = to_xml(&written_chart).unwrap();
    let script = r#"<script xml:space="preserve">m23</script>"#;
    assert_eq!(
        template.matches("<script>m23</script>").count(),
        1,
        "{template}"
    );
    let template = template.replace("<script>m23</script>", script);
    let replace_once = |old: &str, new: &str| {
        assert_eq!(template.matches(old).count(), 1, "{old} in {template}");
        template.replace(old, new)
    };
    // The name of an attribute holds no reference: it is written as it is.
    let written = if EXTENSION_NAME_MARKERS.contains(&field) {
        v.to_string()
    } else {
        faithful_xml(v)
    };
    match field {
        "target-alone" => {
            chart.states[0].children[0].transitions[0].targets = vec![v.into()];
            let json = scxml::export::json::to_json_string(&chart).unwrap();
            (
                json,
                replace_once(r#"target="m13""#, &format!(r#"target="{written}""#)),
            )
        }
        "initial-alone" => {
            chart.states[0].initial = vec![v.into()];
            let json = scxml::export::json::to_json_string(&chart).unwrap();
            (
                json,
                replace_once(r#"initial="m10""#, &format!(r#"initial="{written}""#)),
            )
        }
        marker => {
            let mut value = scxml::export::json::to_json(&chart).unwrap();
            replace_marker(&mut value, marker, v);
            assert!(template.contains(marker), "{marker} in {template}");
            (value.to_string(), template.replace(marker, &written))
        }
    }
}

/// The untrusted JSON and XML entries accept the same text, but for an id
/// or an id reference that is no NCName (such as `--` or `a:b`), which the
/// JSON entry keeps, as `parse_json` does, and the XML entry refuses as the
/// Recommendation types ids. The XML writer refuses the chart the JSON
/// entry read then, so no such id reaches an XML document.
#[cfg(feature = "json")]
#[test]
fn the_json_and_xml_entries_accept_the_same_text() {
    let limits = scxml::sanitize::InputLimits::default();
    // Every field of the template has its place in POSITIONS.
    let (chart, _) = every_text_field();
    let mut found = Vec::new();
    markers(&scxml::export::json::to_json(&chart).unwrap(), &mut found);
    found.sort();
    found.dedup();
    let mut placed: Vec<String> = POSITIONS
        .iter()
        .flat_map(|(_, fields)| fields.iter())
        .filter(|field| is_marker(field))
        .map(|field| field.to_string())
        .chain(["m07".to_string()])
        .collect();
    placed.sort();
    assert_eq!(placed, found);

    let mut differences: Vec<String> = Vec::new();
    let mut untested: Vec<String> = Vec::new();
    // The ids that are no NCName, which only the JSON entry kept.
    let mut kept_keys = 0usize;
    // For each name, the padded strings both entries accepted.
    let mut trimmed_names: Vec<(&str, usize)> = NAME_MARKERS.iter().map(|m| (*m, 0)).collect();
    for (position, fields) in POSITIONS {
        for field in fields {
            let (mut both_accept, mut both_refuse) = (false, false);
            // A target or an initial alone names a state only when it is
            // that state's id, so the id is one more string for it.
            let own = match *field {
                "target-alone" => Some("m13".to_string()),
                "initial-alone" => Some("m10".to_string()),
                _ => None,
            };
            for v in hostile_strings().into_iter().chain(own) {
                if collapses_to_another_id(field, &v) {
                    continue;
                }
                let (json, xml) = texts_with(field, &v);
                let from_json = scxml::sanitize::parse_json_untrusted(&json, &limits);
                let from_xml = scxml::sanitize::parse_untrusted(&xml, &limits);
                match (from_json, from_xml) {
                    (Ok(mut read), Ok(xml_read)) => {
                        both_accept = true;
                        read.xmlns = xml_read.xmlns.clone();
                        if read != xml_read {
                            differences.push(format!("{position} {field} {v:?}: read differently"));
                        }
                        // Both entries read a name without the XML white
                        // space at its ends.
                        let trimmed = v.trim_matches([' ', '\t', '\n', '\r']);
                        if let Some(count) = trimmed_names
                            .iter_mut()
                            .find(|(m, _)| m == field)
                            .map(|(_, count)| count)
                        {
                            for (entry, chart) in [("json", &read), ("xml", &xml_read)] {
                                let name = name_of(chart, field);
                                if name.as_deref() != Some(trimmed) {
                                    differences.push(format!(
                                        "{position} {field} {v:?}: {entry} reads the name {name:?}"
                                    ));
                                }
                            }
                            if trimmed != v {
                                *count += 1;
                            }
                        }
                        // What the entries accepted survives a write and a read.
                        match to_xml(&read) {
                            Ok(text) => {
                                let again = scxml::sanitize::parse_untrusted(&text, &limits);
                                if again.as_ref() != Ok(&read) {
                                    differences.push(format!(
                                        "{position} {field} {v:?}: not written back"
                                    ));
                                }
                            }
                            Err(e) => differences.push(format!(
                                "{position} {field} {v:?}: refused by the writer: {e}"
                            )),
                        }
                    }
                    (Err(_), Err(_)) => both_refuse = true,
                    (Ok(mut read), Err(scxml::ScxmlError::UnsafeIdentifier { id, .. }))
                        if id == v.trim_matches([' ', '\t', '\n', '\r']) =>
                    {
                        // The writer writes only the SCXML namespace.
                        read.xmlns = SCXML_NS.into();
                        match to_xml(&read) {
                            Err(scxml::ScxmlError::UnsafeIdentifier { id: written, .. })
                                if written == id =>
                            {
                                kept_keys += 1;
                            }
                            other => differences.push(format!(
                                "{position} {field} {v:?}: json kept {id:?}, the writer gave {:?}",
                                other.map(drop)
                            )),
                        }
                    }
                    (json, xml) => differences.push(format!(
                        "{position} {field} {v:?}: json {:?}, xml {:?}",
                        json.map(|_| ()),
                        xml.map(|_| ())
                    )),
                }
            }
            if !(both_accept && both_refuse) {
                untested.push(format!(
                    "{position} {field}: accepted {both_accept}, refused {both_refuse}"
                ));
            }
        }
    }
    assert!(differences.is_empty(), "{differences:#?}");
    assert!(kept_keys > 0, "no id that is no NCName met");
    // Every field meets a string both entries accept and one both refuse,
    // so the check above compares text in each of them.
    assert!(untested.is_empty(), "{untested:#?}");
    // Every name meets a string with white space at its ends that both
    // entries accept, so the trim is checked in each of them.
    assert!(
        trimmed_names.iter().all(|(_, count)| *count > 0),
        "{trimmed_names:?}"
    );
}

// ── Ids in XML ──────────────────────────────────────────────────────────

#[test]
fn xml_refuses_ids_that_do_not_read_back() {
    use scxml::model::{DataItem, DataModel};
    use scxml::{Field, ScxmlError, TextFault};
    let unsafe_id = |context, state: Option<&str>, transition, id: &str, fault| {
        Err(ScxmlError::UnsafeIdentifier {
            context,
            state: state.map(str::to_string),
            transition,
            id: id.into(),
            fault,
        })
    };
    let space = TextFault::Character(' ');
    // A state id with white space inside, before it and after it: the reader
    // refuses the first and trims the others.
    for id in ["b c", " a", "a "] {
        let chart = chart_of(&["s", id], &[]);
        assert_eq!(
            to_xml(&chart),
            unsafe_id(Field::StateId, Some(id), None, id, space),
            "{id:?}"
        );
    }
    // A target the reader would split.
    let chart = chart_of(&["a", "b"], &[("a", "go", "b c")]);
    assert_eq!(
        to_xml(&chart),
        unsafe_id(Field::TransitionTarget, Some("a"), Some(0), "b c", space)
    );
    // A data id the reader would trim, and an empty one.
    let data = |id: &str| {
        Statechart::new("s", vec![State::final_state("s")])
            .with_datamodel(DataModel::new().with_item(DataItem::new(id)))
    };
    assert_eq!(
        to_xml(&data(" x")),
        unsafe_id(Field::DataId, None, None, " x", space)
    );
    assert_eq!(
        to_xml(&data("")),
        unsafe_id(Field::DataId, None, None, "", TextFault::Empty)
    );
    // An empty state id, with its pre-order position.
    let chart = Statechart::new(
        "p",
        vec![State::compound(
            "p",
            "a",
            vec![State::atomic("a"), State::atomic("")],
        )],
    );
    assert_eq!(to_xml(&chart), Err(ScxmlError::EmptyStateId { index: 2 }));
    // An initial id the reader would split, on the chart and on a state.
    let chart = Statechart::new("a b", vec![State::atomic("a")]);
    assert_eq!(
        to_xml(&chart),
        unsafe_id(Field::ChartInitial, None, None, "a b", space)
    );
    let chart = Statechart::new(
        "p",
        vec![State::compound("p", "a\tb", vec![State::atomic("a")])],
    );
    assert_eq!(
        to_xml(&chart),
        unsafe_id(
            Field::StateInitial,
            Some("p"),
            None,
            "a\tb",
            TextFault::Character('\t')
        )
    );
}

/// The round trip over ids and texts drawn from an alphabet that holds what
/// the reader trims, splits and refuses.
mod xml_ids_round_trip {
    use super::*;
    use proptest::prelude::*;

    /// Identifier characters, XML white space, C0 controls, the two
    /// noncharacters XML cannot hold, markup characters and characters of
    /// more than one byte.
    const CHARS: &[char] = &[
        'a',
        'b',
        'Z',
        '0',
        '9',
        '_',
        '-',
        '.',
        ':',
        ' ',
        '\t',
        '\n',
        '\r',
        '\u{1}',
        '\u{1F}',
        '\u{FFFE}',
        '\u{FFFF}',
        '<',
        '>',
        '&',
        '"',
        '\'',
        '\u{85}',
        '\u{A0}',
        '\u{E9}',
        '\u{4E2D}',
        '\u{1F600}',
    ];

    fn text() -> impl Strategy<Value = String> {
        proptest::collection::vec(proptest::sample::select(CHARS), 0..6)
            .prop_map(|chars| chars.into_iter().collect())
    }

    /// The characters of `CHARS` that XML 1.0 holds.
    pub(super) fn held() -> Vec<char> {
        CHARS
            .iter()
            .copied()
            .filter(|c| !matches!(c, '\u{1}' | '\u{1F}' | '\u{FFFE}' | '\u{FFFF}'))
            .collect()
    }

    /// A string for a free-text position: nine in ten of the characters
    /// XML 1.0 holds, white space and markup among them, and one in ten
    /// from every character of `CHARS`.
    fn free_text() -> impl Strategy<Value = String> {
        let held = proptest::collection::vec(proptest::sample::select(held()), 0..6)
            .prop_map(|chars| chars.into_iter().collect::<String>());
        prop_oneof![9 => held, 1 => text()]
    }

    /// A string for an identifier position: nine in ten a name of one to
    /// five characters XML 1.0 holds, none of them white space, and one in
    /// ten from every character of `CHARS`.
    fn name() -> impl Strategy<Value = String> {
        let chars: Vec<char> = held()
            .into_iter()
            .filter(|c| !matches!(c, ' ' | '\t' | '\n' | '\r'))
            .collect();
        let name = proptest::collection::vec(proptest::sample::select(chars), 1..6)
            .prop_map(|chars| chars.into_iter().collect::<String>());
        prop_oneof![9 => name, 1 => text()]
    }

    /// The value arm of a pair when bit `bit` of `arms` is clear, the
    /// expression arm when it is set.
    fn arm(arms: u32, bit: u32, text: &str) -> scxml::model::ValueOrExpr {
        use scxml::model::ValueOrExpr;
        if arms & (1 << bit) == 0 {
            ValueOrExpr::Value(text.into())
        } else {
            ValueOrExpr::Expr(text.into())
        }
    }

    /// `chart` with every other field the writer writes set from `texts`
    /// (free text), `names` (identifiers) and `contents` (inline content),
    /// the arm of each pair and each choice between two forms taken from a
    /// bit of `arms`: the chart's script and data model language; on its
    /// first state, which is compound, a second initial id, initial actions
    /// holding a send, a cancel and an assign of inline content, a data item
    /// by expression and one of inline content, and an invocation; and done
    /// data on its last state, which is final. A send's content, an
    /// invocation's and done data are by expression or inline.
    pub(super) fn with_every_field(
        mut chart: Statechart,
        texts: &[String],
        names: &[String],
        contents: &[String],
        arms: u32,
    ) -> Statechart {
        use scxml::model::{
            Content, DataItem, DataModel, DataValue, DoneData, Invoke, InvokeData, InvokeSource,
            Param, ParamValue, SendMessage,
        };
        let t = |i: usize| texts[i].as_str();
        let c = |i: usize| contents[i].as_str();
        let bit = |b: u32| arms & (1 << b) != 0;
        let content = |b: u32, expr: &str, inline: &str| {
            if bit(b) {
                Content::Inline(inline.into())
            } else {
                Content::Expr(expr.into())
            }
        };
        let param = || Param {
            name: t(9).into(),
            value: if bit(2) {
                ParamValue::Location(t(10).into())
            } else {
                ParamValue::Expr(t(10).into())
            },
        };
        chart.script = Some(t(0).into());
        chart.datamodel_language = Some(t(1).into());
        let message = if bit(0) {
            SendMessage::Content(content(16, t(11), c(0)))
        } else {
            SendMessage::Event {
                event: arm(arms, 1, t(3)),
                namelist: vec![names[0].as_str().into()],
                params: vec![param()],
            }
        };
        let send = Action {
            kind: ActionKind::Send {
                message,
                target: Some(arm(arms, 3, t(4))),
                send_type: Some(arm(arms, 4, t(5))),
                id: Some(arm(arms, 5, t(6))),
                delay: Some(arm(arms, 6, t(7))),
            },
        };
        let cancel = Action {
            kind: ActionKind::Cancel {
                sendid: arm(arms, 7, t(6)),
            },
        };
        let compound = &mut chart.states[0];
        if bit(8) {
            compound.initial.push(names[1].as_str().into());
        }
        let assign = Action {
            kind: ActionKind::Assign {
                location: t(3).into(),
                value: Content::Inline(c(1).into()),
            },
        };
        compound.initial_actions = vec![send, cancel, assign];
        compound.datamodel = DataModel {
            items: vec![
                DataItem::with_expr(names[2].as_str(), t(2)),
                DataItem {
                    id: "inline_item".into(),
                    value: Some(DataValue::Content(c(2).into())),
                },
            ],
        };
        compound.invokes.push(Invoke {
            id: Some(arm(arms, 9, t(8))),
            invoke_type: Some(arm(arms, 10, t(12))),
            source: Some(if bit(11) {
                InvokeSource::Content(content(17, t(11), c(3)))
            } else {
                InvokeSource::Src(arm(arms, 12, t(4)))
            }),
            autoforward: bit(13),
            data: if bit(14) {
                InvokeData::Namelist(vec![names[0].as_str().into()])
            } else {
                InvokeData::Params(vec![param()])
            },
            finalize: vec![Action::raise(t(3))],
        });
        if let Some(last) = chart.states.last_mut() {
            last.donedata = if bit(15) {
                DoneData::Content(content(18, t(11), c(4)))
            } else {
                DoneData::Params(vec![param()])
            };
        }
        chart
    }

    /// A compound state holding the first id's child, then a chain of
    /// states through every other id to a final state, with data items, a
    /// log action and a guard.
    pub(super) fn chart(ids: &[String], events: &[String], data: &[String]) -> Statechart {
        let mut child = State::atomic(ids[1].as_str());
        child.transitions.push(
            Transition::new(events[0].as_str(), ids[2].as_str()).with_guard(events[1].as_str()),
        );
        child
            .on_entry
            .push(Action::log(Some(events[1].as_str().into()), None));
        let mut states = vec![State::compound(
            ids[0].as_str(),
            ids[1].as_str(),
            vec![child],
        )];
        for (i, id) in ids.iter().enumerate().skip(2) {
            match ids.get(i + 1) {
                Some(next) => {
                    let mut s = State::atomic(id.as_str());
                    let event = events[i % events.len()].as_str();
                    s.transitions.push(Transition::new(event, next.as_str()));
                    states.push(s);
                }
                None => states.push(State::final_state(id.as_str())),
            }
        }
        let mut model = scxml::model::DataModel::new();
        for (i, item) in data.iter().enumerate() {
            let expr = &events[i % events.len()];
            model = model.with_item(scxml::model::DataItem::with_expr(
                item.as_str(),
                expr.as_str(),
            ));
        }
        Statechart::new(ids[0].as_str(), states).with_datamodel(model)
    }

    proptest! {
        #[test]
        fn a_chart_the_writer_accepts_reads_back_equal(
            ids in proptest::collection::btree_set(name(), 3..7),
            events in proptest::collection::vec(free_text(), 2..4),
            data in proptest::collection::vec(name(), 0..4),
            texts in proptest::collection::vec(free_text(), 13),
            names in proptest::collection::vec(name(), 3),
            contents in proptest::collection::vec(super::inline_content_round_trip::mixed(), 5),
            arms in any::<u32>(),
        ) {
            let ids: Vec<String> = ids.into_iter().collect();
            let chart =
                with_every_field(chart(&ids, &events, &data), &texts, &names, &contents, arms);
            // The param's name, written in a send, an invocation or done
            // data unless each of them takes its other form.
            let param_name = texts[9].as_str();
            let bit = |b: u32| arms & (1 << b) != 0;
            let space = |c: char| matches!(c, ' ' | '\t' | '\n' | '\r');
            let padded = (param_name.starts_with(space) || param_name.ends_with(space))
                && !(bit(0) && bit(14) && bit(15));
            match to_xml(&chart) {
                Ok(xml) => {
                    let again = parse_xml(&xml)
                        .map_err(|e| TestCaseError::fail(format!("{e}\n{xml}")))?;
                    prop_assert_eq!(again, chart);
                    prop_assert!(!padded, "the param name {:?} is written", param_name);
                }
                Err(e) => {
                    prop_assert!(writes_as(&e), "{e:?}");
                    // A param's name is refused at its first character XML
                    // cannot hold, else for the white space at its ends.
                    if let scxml::ScxmlError::UnsafeText {
                        context: scxml::Field::ParamName,
                        text,
                        fault,
                        ..
                    } = &e
                    {
                        prop_assert_eq!(text.as_str(), param_name);
                        let fault_wanted = match param_name.chars().find(|c| !held().contains(c)) {
                            Some(c) => scxml::TextFault::Character(c),
                            None => scxml::TextFault::WhiteSpaceAtEnd,
                        };
                        prop_assert_eq!(*fault, fault_wanted);
                    }
                }
            }
        }
    }
}

// ── History and final states in XML ────────────────────────────────────

/// Charts whose document the reader would refuse or read as another chart,
/// each with the refusal of the writer.
fn charts_the_reader_would_misread() -> Vec<(&'static str, Statechart, scxml::ScxmlError)> {
    use scxml::ScxmlError;
    use scxml::model::{DataItem, DataModel, HistoryKind, StateKind};
    let mut charts = Vec::new();
    // A compound state without children reads back atomic.
    let mut s = State::atomic("a");
    s.kind = StateKind::Compound;
    charts.push((
        "a compound state without children",
        Statechart::new("a", vec![s]),
        ScxmlError::CompoundNoInitial("a".into()),
    ));
    // An atomic state with children reads back compound.
    let mut s = State::atomic("p");
    s.children.push(State::final_state("q"));
    charts.push((
        "an atomic state with children",
        Statechart::new("p", vec![s]),
        ScxmlError::ChildrenNotAllowed("p".into()),
    ));
    // The reader refuses a quorum of 0.
    let mut a = State::atomic("a");
    a.transitions
        .push(Transition::new("go", "b").with_quorum(0));
    charts.push((
        "a quorum of zero",
        Statechart::new("a", vec![a, State::final_state("b")]),
        ScxmlError::ZeroQuorum {
            state: "a".into(),
            transition: 0,
        },
    ));
    // The reader refuses a data id declared twice.
    charts.push((
        "a data id twice",
        Statechart::new("s", vec![State::final_state("s")]).with_datamodel(
            DataModel::new()
                .with_item(DataItem::with_expr("x", "1"))
                .with_item(DataItem::with_expr("x", "2")),
        ),
        ScxmlError::DuplicateId {
            kind: scxml::IdKind::Data,
            state: None,
            transition: None,
            id: "x".into(),
        },
    ));
    // The reader refuses a history state directly in `<scxml>`.
    charts.push((
        "a history state at the top level",
        Statechart::new(
            "a",
            vec![
                State::final_state("a"),
                State::history("h", HistoryKind::Shallow),
            ],
        ),
        ScxmlError::OrphanHistory("h".into()),
    ));
    // The reader reads only a document in the SCXML namespace.
    let mut chart = Statechart::new("a", vec![State::final_state("a")]);
    chart.xmlns = "urn:other".into();
    charts.push((
        "another namespace",
        chart,
        ScxmlError::InvalidAttribute {
            element: "scxml",
            attribute: "xmlns",
            value: "urn:other".into(),
        },
    ));
    // SCXML gives `<final>` no initial and no transitions.
    charts.push((
        "an initial on a final state",
        Statechart::new("f", vec![State::final_state("f").with_initial(["z"])]),
        ScxmlError::InitialNotAllowed("f".into()),
    ));
    let mut f = State::final_state("f");
    f.transitions.push(Transition::new("go", "f"));
    charts.push((
        "a final state with a transition",
        Statechart::new("f", vec![f]),
        ScxmlError::FinalHasTransitions("f".into()),
    ));
    charts
}

#[test]
fn xml_refuses_what_its_reader_would_read_as_another_chart() {
    for (what, chart, error) in charts_the_reader_would_misread() {
        assert_eq!(to_xml(&chart), Err(error), "{what}");
        let mut out = String::new();
        assert!(
            scxml::export::xml::write_xml(&chart, &mut out).is_err(),
            "{what}"
        );
        assert!(out.is_empty(), "{what}: {out}");
    }
}

/// The writer refuses a history state among the chart's own states
/// (`OrphanHistory`, above); a document that holds one is refused by both
/// readers.
#[test]
fn a_history_state_at_the_top_level_is_refused_on_reading() {
    let xml = format!(
        r#"<scxml xmlns="{SCXML_NS}" version="1.0" initial="a"><final id="a"/><history id="h"/></scxml>"#
    );
    let limits = scxml::sanitize::InputLimits::default();
    for result in [
        parse_xml(&xml),
        scxml::sanitize::parse_untrusted(&xml, &limits),
    ] {
        let err = result.unwrap_err().to_string();
        assert!(
            err.contains("history state 'h' has no parent compound/parallel state"),
            "{err}"
        );
    }
}

#[test]
fn xml_refuses_a_history_state_with_content() {
    use scxml::ScxmlError;
    use scxml::model::{DataItem, DataModel, HistoryKind, Invoke};
    // A chart whose history state `h` is changed by `edit`.
    let with = |edit: &dyn Fn(&mut State)| {
        let mut h = State::history("h", HistoryKind::Deep);
        h.transitions.push(Transition::eventless("x"));
        edit(&mut h);
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("go", "f"));
        Statechart::new(
            "p",
            vec![
                State::compound("p", "x", vec![x, h]),
                State::final_state("f"),
            ],
        )
    };
    let h = || "h".to_string();
    type Edit = Box<dyn Fn(&mut State)>;
    let cases: Vec<(&str, Edit, ScxmlError)> = vec![
        (
            "entry actions",
            Box::new(|h: &mut State| h.on_entry.push(Action::raise("e"))),
            ScxmlError::HistoryHasActions(h()),
        ),
        (
            "exit actions",
            Box::new(|h: &mut State| h.on_exit.push(Action::raise("e"))),
            ScxmlError::HistoryHasActions(h()),
        ),
        (
            "a child",
            Box::new(|h: &mut State| h.children.push(State::atomic("inner"))),
            ScxmlError::ChildrenNotAllowed(h()),
        ),
        (
            "an initial",
            Box::new(|h: &mut State| h.initial = vec!["x".into()]),
            ScxmlError::InitialNotAllowed(h()),
        ),
        (
            "initial content",
            Box::new(|h: &mut State| h.initial_actions.push(Action::raise("e"))),
            ScxmlError::InitialNotAllowed(h()),
        ),
        (
            "an invoke",
            Box::new(|h: &mut State| h.invokes.push(Invoke::new())),
            ScxmlError::ContentNotAllowed {
                state: h(),
                element: "invoke",
            },
        ),
        (
            "a data model",
            Box::new(|h: &mut State| h.datamodel = DataModel::new().with_item(DataItem::new("d"))),
            ScxmlError::ContentNotAllowed {
                state: h(),
                element: "datamodel",
            },
        ),
        (
            "two transitions",
            Box::new(|h: &mut State| h.transitions.push(Transition::eventless("x"))),
            ScxmlError::HistorySeveralTransitions(h()),
        ),
        (
            "a transition with an event",
            Box::new(|h: &mut State| h.transitions[0].event = Some("go".into())),
            ScxmlError::HistoryTransitionConditional(h()),
        ),
        (
            "a transition with a guard",
            Box::new(|h: &mut State| h.transitions[0].guard = Some("ok".into())),
            ScxmlError::HistoryTransitionConditional(h()),
        ),
        (
            "a transition with no target",
            Box::new(|h: &mut State| h.transitions[0].targets.clear()),
            ScxmlError::HistoryTransitionWithoutTarget(h()),
        ),
    ];
    for (what, edit, error) in cases {
        let chart = with(&*edit);
        assert_eq!(to_xml(&chart), Err(error), "{what}");
    }
    // A history state with one plain transition is written and reads back.
    let chart = with(&|_| {});
    let xml = to_xml(&chart).unwrap();
    assert!(
        xml.contains(
            "    <history id=\"h\" type=\"deep\">\n      <transition target=\"x\"/>\n    </history>\n"
        ),
        "{xml}"
    );
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
}

// ── Nested actions in XML ───────────────────────────────────────────────

/// A log action inside `levels` nested `<if>` blocks.
#[test]
fn known_elements_where_the_reader_does_not_read_them_are_refused() {
    let limits = scxml::sanitize::InputLimits::default();
    let doc = |body: &str| {
        format!(
            r#"<scxml xmlns="{SCXML_NS}" xmlns:s="{SCXML_NS}" version="1.0" initial="p">{body}<final id="f"/></scxml>"#
        )
    };
    let state = |inner: &str| {
        format!(r#"<state id="p"><transition event="go" target="f"/>{inner}</state>"#)
    };
    let entry = |inner: &str| state(&format!("<onentry>{inner}</onentry>"));
    for (body, error) in [
        (
            r#"<state id="p" initial="a"><state id="a"><transition event="go" target="f"/></state><history id="h"><state id="x"><transition event="e" target="f"/></state><transition target="a"/></history></state>"#.to_string(),
            "element <state> is not allowed inside <history>",
        ),
        (
            format!(r#"<transition event="e" target="f"/>{}"#, state("")),
            "element <transition> is not allowed inside <scxml>",
        ),
        (
            format!(r#"<datamodel><state id="x"/></datamodel>{}"#, state("")),
            "element <state> is not allowed inside <datamodel>",
        ),
        (
            format!(r#"<datamodel><s:state id="x"/></datamodel>{}"#, state("")),
            "element <s:state> is not allowed inside <datamodel>",
        ),
        (state(r#"<raise event="e"/>"#), "element <raise> is not allowed inside <state>"),
        (state(r#"<data id="d"/>"#), "element <data> is not allowed inside <state>"),
        (entry(r#"<state id="x"/>"#), "element <state> is not allowed inside <onentry>"),
        (entry(r#"<elseif cond="c"/>"#), "element <elseif> is not allowed inside <onentry>"),
        (
            state(r#"<transition event="e" target="f"><data id="d"/></transition>"#),
            "element <data> is not allowed inside <transition>",
        ),
        (
            entry(r#"<if cond="a"><elseif cond="b"><raise event="e"/></elseif></if>"#),
            "element <raise> is not allowed inside <elseif>",
        ),
        (
            entry(r#"<if cond="a"><else><raise event="e"/></else></if>"#),
            "element <raise> is not allowed inside <else>",
        ),
        (
            entry(r#"<log label="l"><transition target="f"/></log>"#),
            "element <transition> is not allowed inside <log>",
        ),
        (
            entry(r#"<raise event="e"><raise event="g"/></raise>"#),
            "element <raise> is not allowed inside <raise>",
        ),
        (
            entry(r#"<cancel sendid="c"><raise event="g"/></cancel>"#),
            "element <raise> is not allowed inside <cancel>",
        ),
    ] {
        let xml = doc(&body);
        for read in [
            parse_xml(&xml),
            scxml::sanitize::parse_untrusted(&xml, &limits),
        ] {
            let err = read.expect_err(&xml).to_string();
            assert!(err.contains(error), "{xml}: {err}");
        }
    }
    // Unknown elements, elements of other namespaces and the markup a value
    // may hold are still skipped.
    for body in [
        state(r#"<f:x xmlns:f="urn:x"><state id="y"/></f:x>"#),
        format!(
            r#"<datamodel><data id="d"><state id="x"/></data><f:x xmlns:f="urn:x"/></datamodel>{}"#,
            state("")
        ),
        entry(
            r#"<send><content><state id="x"/></content></send><log label="l"><f:x xmlns:f="urn:x"/></log>"#,
        ),
        state(r#"<invoke type="scxml"><content><scxml><state id="x"/></scxml></content></invoke>"#),
    ] {
        let xml = doc(&body);
        parse_xml(&xml).unwrap_or_else(|e| panic!("{xml}: {e}"));
        scxml::sanitize::parse_untrusted(&xml, &limits).unwrap_or_else(|e| panic!("{xml}: {e}"));
    }
}

fn nested_ifs(levels: usize) -> Action {
    let mut action = Action::log(Some("leaf".into()), None);
    for _ in 0..levels {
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

#[test]
fn to_xml_refuses_deeply_nested_actions_without_recursion() {
    // 2 MiB of stack, the default of a spawned thread, and 200,000 levels.
    let refused = std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(|| {
            let mut s = State::final_state("a");
            s.on_entry.push(nested_ifs(200_000));
            let chart = Statechart::new("a", vec![s]);
            to_xml(&chart)
        })
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(
        refused,
        Err(scxml::ScxmlError::LimitExceeded {
            what: scxml::Limit::ActionNesting,
            limit: scxml::MAX_ACTION_DEPTH,
            actual: scxml::MAX_ACTION_DEPTH + 1,
        })
    );
}

#[test]
fn xml_refuses_actions_nested_past_the_reader_bound() {
    let nested = |levels: usize| {
        let mut s = State::final_state("a");
        s.on_entry.push(nested_ifs(levels));
        Statechart::new("a", vec![s])
    };
    // 32 levels below the top-level action are written and read back.
    let chart = nested(scxml::MAX_ACTION_DEPTH);
    let xml = to_xml(&chart).unwrap();
    assert_eq!(
        xml.matches("<if cond=\"c\">").count(),
        scxml::MAX_ACTION_DEPTH
    );
    assert_eq!(parse_xml(&xml).unwrap(), chart);
    // One level more is refused.
    assert_eq!(
        to_xml(&nested(scxml::MAX_ACTION_DEPTH + 1)),
        Err(scxml::ScxmlError::LimitExceeded {
            what: scxml::Limit::ActionNesting,
            limit: scxml::MAX_ACTION_DEPTH,
            actual: scxml::MAX_ACTION_DEPTH + 1,
        })
    );
}

// ── Depth and action nesting in JSON ──────────────────────────────────

/// A chain of `n` states, `s0` to `s{n-1}` at depths 0 to `n - 1`: each
/// compound state holds the next and names it as its initial, and the last
/// is final.
#[cfg(feature = "json")]
fn chain(n: usize) -> Statechart {
    let mut state = State::final_state(format!("s{}", n - 1));
    for i in (0..n - 1).rev() {
        let initial = state.id.clone();
        state = State::compound(format!("s{i}"), initial, vec![state]);
    }
    Statechart::new("s0", vec![state])
}

#[cfg(feature = "json")]
#[test]
fn to_json_refuses_a_chart_past_the_depth_ceiling() {
    use scxml::export::json::{to_json, to_json_string};
    use scxml::{Depth, ScxmlError};
    let ceiling = Depth::CEILING;
    // A state one level past the ceiling is refused, by name.
    let past = chain(ceiling + 2);
    let too_deep = || ScxmlError::DepthLimitExceeded {
        state: format!("s{}", ceiling + 1),
        limit: ceiling,
    };
    assert_eq!(to_json(&past).map(|_| ()), Err(too_deep()));
    assert_eq!(to_json_string(&past).map(|_| ()), Err(too_deep()));
    // The chain down to the ceiling is written, and reads back equal through
    // the untrusted entry with a depth limit at the ceiling.
    let at_ceiling = chain(ceiling + 1);
    assert!(to_json_string(&at_ceiling).is_ok());
    let text = to_json(&at_ceiling).unwrap().to_string();
    let limits =
        scxml::sanitize::InputLimits::default().with_max_depth(Depth::new(ceiling).unwrap());
    assert_eq!(
        scxml::sanitize::parse_json_untrusted(&text, &limits),
        Ok(at_ceiling)
    );
    // The chain down to the default depth reads back through `parse_json`.
    let within = chain(scxml::DEFAULT_MAX_DEPTH + 1);
    assert_eq!(parse_json(&to_json_string(&within).unwrap()), Ok(within));
    // Actions nested to the bound are written and read back; one level
    // more is refused.
    let nested = |levels: usize| {
        let mut s = State::final_state("a");
        s.on_entry.push(nested_ifs(levels));
        Statechart::new("a", vec![s])
    };
    let chart = nested(scxml::MAX_ACTION_DEPTH);
    assert_eq!(parse_json(&to_json_string(&chart).unwrap()), Ok(chart));
    let too_nested = || ScxmlError::LimitExceeded {
        what: scxml::Limit::ActionNesting,
        limit: scxml::MAX_ACTION_DEPTH,
        actual: scxml::MAX_ACTION_DEPTH + 1,
    };
    let chart = nested(scxml::MAX_ACTION_DEPTH + 1);
    assert_eq!(to_json(&chart).map(|_| ()), Err(too_nested()));
    assert_eq!(to_json_string(&chart).map(|_| ()), Err(too_nested()));
}

#[cfg(feature = "json")]
#[test]
fn every_chart_written_as_json_reads_back() {
    use scxml::export::json::to_json_string;
    for (name, chart) in example_charts() {
        let text = to_json_string(&chart).unwrap();
        assert_eq!(parse_json(&text).as_ref(), Ok(&chart), "{name}");
    }
}

/// Every chart the tests of the writer's refusals give it.
#[cfg(feature = "json")]
fn refused_charts() -> Vec<(String, Statechart)> {
    let mut charts: Vec<(String, Statechart)> = charts_the_reader_would_misread()
        .into_iter()
        .map(|(what, chart, _)| (what.to_string(), chart))
        .collect();
    // The log is an entry action of a final state, so the chart holds no
    // deadlock.
    for (what, label) in [("a C0 control", "a\u{1}b"), ("a noncharacter", "x\u{FFFF}")] {
        let mut chart = log_chart(label, "e");
        chart.states[0].kind = scxml::model::StateKind::Final;
        charts.push((what.into(), chart));
    }
    // The state of the id is the one child of `p`, final, and entered by
    // default, as `p` names no initial: the chart is reachable and live, and
    // nothing names the id before the state itself.
    for id in ["b c", " a", "a ", ""] {
        let mut p = State::compound("p", id, vec![State::final_state(id)]);
        p.initial.clear();
        charts.push((
            format!("the state id {id:?}"),
            Statechart::new("p", vec![p]),
        ));
    }
    charts.push((
        "a target with white space".into(),
        chart_of(&["a", "b"], &[("a", "go", "b c")]),
    ));
    charts.push((
        "a data id with white space".into(),
        Statechart::new("s", vec![State::final_state("s")]).with_datamodel(
            scxml::model::DataModel::new().with_item(scxml::model::DataItem::new(" x")),
        ),
    ));
    let mut s = State::final_state("a");
    s.on_entry.push(nested_ifs(scxml::MAX_ACTION_DEPTH + 1));
    charts.push((
        "actions past the bound".into(),
        Statechart::new("a", vec![s]),
    ));
    let mut h = State::history("h", scxml::model::HistoryKind::Deep);
    h.on_entry.push(Action::raise("e"));
    h.transitions.push(Transition::eventless("x"));
    charts.push((
        "a history state with entry actions".into(),
        Statechart::new(
            "p",
            vec![State::compound("p", "x", vec![State::atomic("x"), h])],
        ),
    ));
    let mut h = State::history("h", scxml::model::HistoryKind::Deep);
    h.transitions.push(Transition::eventless("x"));
    h.transitions[0].targets.clear();
    charts.push((
        "a history state whose transition names no target".into(),
        Statechart::new(
            "p",
            vec![State::compound("p", "x", vec![State::atomic("x"), h])],
        ),
    ));
    charts
}

/// Whether an error is one of the variants the writer refuses by.
fn writes_as(error: &scxml::ScxmlError) -> bool {
    use scxml::ScxmlError as E;
    matches!(
        error,
        E::InvalidAttribute { .. }
            | E::UnsafeText { .. }
            | E::UnsafeIdentifier { .. }
            | E::EmptyStateId { .. }
            | E::DuplicateId { .. }
            | E::DepthLimitExceeded { .. }
            | E::LimitExceeded { .. }
            | E::CompoundNoInitial(_)
            | E::ChildrenNotAllowed(_)
            | E::OrphanHistory(_)
            | E::HistoryHasActions(_)
            | E::InitialNotAllowed(_)
            | E::ContentNotAllowed { .. }
            | E::HistorySeveralTransitions(_)
            | E::HistoryTransitionConditional(_)
            | E::HistoryTransitionWithoutTarget(_)
            | E::FinalHasTransitions(_)
            | E::ZeroQuorum { .. }
            | E::InitialActionsWithoutTarget(_)
    )
}

/// For every refused chart whose first error in `validate_all` is one of the
/// variants the writer refuses by, the writer's error equals it. The other
/// pairs are printed: `validate` gives some of its rules as text
/// (`ScxmlError::Xml`), and it checks no character of a text. Every chart
/// is reachable and live but for its fault, so the first error of
/// `validate` is never a state that cannot be reached or a deadlock, which
/// would come before its rule for the fault and hide it.
#[cfg(feature = "json")]
#[test]
fn every_refusal_matches_validate() {
    let mut compared = 0;
    for (what, chart) in refused_charts() {
        let written = to_xml(&chart).expect_err(&what);
        let Some(first) = scxml::validate_all(&chart).into_iter().next() else {
            println!("{what}: validate accepts the chart; the writer refuses it as {written:?}");
            continue;
        };
        assert!(
            !matches!(
                first,
                scxml::ScxmlError::Unreachable(_) | scxml::ScxmlError::Deadlock(_)
            ),
            "{what}: validate first gives {first:?}, which hides its rule for the fault"
        );
        if writes_as(&first) {
            compared += 1;
            assert_eq!(written, first, "{what}");
        } else {
            println!("{what}: the writer gives {written:?}, validate first gives {first:?}");
        }
    }
    assert!(compared > 0, "no pair was compared");
}

// ── Invoke as a child of its state ──────────────────────────────────────

#[test]
fn invoke_is_exported_as_a_child_of_its_state() {
    let invoke = r#"<invoke type="scxml" src="child.scxml" id="i"/>"#;
    for body in [
        format!(r#"<state id="s">{invoke}</state>"#),
        format!(
            r#"<state id="s"><onentry><log label="before"/></onentry>{invoke}<onentry><log label="after"/><raise event="e"/></onentry></state>"#
        ),
        format!(r#"<state id="s">{invoke}{invoke}<onentry><log label="after"/></onentry></state>"#),
    ] {
        let chart = chart_in(&body, "s");
        let xml = to_xml(&chart).unwrap();
        let mut in_onentry = false;
        let mut invokes = 0;
        for line in xml.lines() {
            match line.trim() {
                "<onentry>" => in_onentry = true,
                "</onentry>" => in_onentry = false,
                t if t.starts_with("<invoke") => {
                    assert!(!in_onentry, "invoke inside onentry:\n{xml}");
                    // A direct child of <state id="s">, which is at the first level.
                    assert!(line.starts_with("    <invoke"), "{xml}");
                    invokes += 1;
                }
                _ => {}
            }
        }
        assert!(invokes > 0, "{xml}");
        let again = parse_xml(&xml).unwrap_or_else(|e| panic!("{e}\n{xml}"));
        assert_eq!(again, chart, "{xml}");
    }
}

// ── Depth ───────────────────────────────────────────────────────────────

#[test]
fn chart_at_the_deepest_accepted_nesting_survives_every_exporter() {
    let deepest = scxml::DEFAULT_MAX_DEPTH;
    let mut xml = format!(r#"<scxml xmlns="{SCXML_NS}" version="1.0" initial="l0">"#);
    for level in 0..deepest {
        xml.push_str(&format!(
            r#"<state id="l{level}" initial="l{}">"#,
            level + 1
        ));
    }
    xml.push_str(&format!(
        r#"<state id="l{deepest}"><transition event="loop" target="l0"/></state>"#
    ));
    for _ in 0..deepest {
        xml.push_str("</state>");
    }
    xml.push_str("</scxml>");
    let chart = parse_xml(&xml).expect("parse_xml accepts a state at depth DEFAULT_MAX_DEPTH");

    let exported = to_xml(&chart).unwrap();
    assert_eq!(parse_xml(&exported).unwrap(), chart);

    let dot = to_dot(&chart);
    assert!(dot.contains(&format!("\"l{deepest}\" [shape=box")), "{dot}");
    // l0 is a compound state, drawn as a cluster with an anchor node; the
    // edge starts inside that cluster, so it ends at the anchor.
    assert!(
        dot.contains(&format!("\"l{deepest}\" -> \"l0\\@\" [label=\"loop\"];")),
        "{dot}"
    );

    // l0 holds the deepest state, and Mermaid draws no line for an edge
    // that joins a block with a state inside it: the transition goes
    // through a fork beside l0, at the top level.
    let diagram = to_mermaid(&chart);
    assert!(
        diagram.contains(&format!(
            "\n  [*] --> l0\n  state s0 [[fork]]\n  l{deepest} --> s0 : loop\n  s0 --> l0\n"
        )),
        "{diagram}"
    );
}

#[test]
fn existing_export_output_is_unchanged() {
    for name in EXAMPLES {
        let chart = example(name);
        assert_eq!(
            to_mermaid(&chart),
            fixture("mermaid", &format!("{name}.mmd"))
        );
        assert_eq!(
            to_xml(&chart).unwrap(),
            fixture("export", &format!("{name}.xml"))
        );
        assert_eq!(to_dot(&chart), fixture("export", &format!("{name}.dot")));
    }
}

// ── The namespace of the document element ──────────────────────────────

// ── The `if` without a branch ──────────────────────────────────────────

/// An `if` has a condition and actions of its own, so neither the JSON form
/// of an `if` without a condition nor the form of 0.2.3, a list of branches,
/// reads as a chart.
#[cfg(feature = "json")]
#[test]
fn an_if_without_a_condition_is_refused_as_json() {
    for action in [
        r#"{"kind": {"type": "if", "actions": []}}"#,
        r#"{"kind": {"type": "if", "branches": [], "actions": []}}"#,
    ] {
        let chart = format!(
            r#"{{"initial": ["a"], "states": [{{"id": "a", "kind": "atomic", "on_entry": [{action}]}}]}}"#
        );
        let read = parse_json(&chart);
        assert!(
            matches!(read, Err(scxml::ScxmlError::Json(_))),
            "{action}: {read:?}"
        );
    }
}

// ── Several initial targets ─────────────────────────────────────────────

/// A chart whose initial names `a` and `b` in two regions of the parallel
/// state `p`, beside a compound state `c` whose initial names `x` and `y` in
/// two regions of its parallel child `q`.
fn chart_with_several_initial_targets() -> Statechart {
    // Two regions, each a compound state `<id>_region` holding one atomic
    // state `<id>`.
    fn regions(p: &mut CompoundBuilder, ids: [&str; 2]) {
        for id in ids {
            p.compound(format!("{id}_region"), id, |r| r.state(id, |_| {}));
        }
    }
    StatechartBuilder::new("a")
        .initial(["a", "b"])
        .parallel("p", |p| regions(p, ["a", "b"]))
        .compound("c", "x", |c| {
            c.initial(["x", "y"]);
            c.parallel("q", |q| regions(q, ["x", "y"]));
        })
        .build()
}

#[test]
fn dot_draws_an_entry_edge_to_every_initial_target() {
    let dot = to_dot(&chart_with_several_initial_targets());
    let start = start_node(&dot);
    // One start node, with an edge to each initial target.
    assert_eq!(
        dot.matches(" [shape=point, width=0.2, height=0.2];")
            .count(),
        1,
        "{dot}"
    );
    assert!(
        dot.contains(&format!("  {start} -> \"a\";\n  {start} -> \"b\";\n")),
        "{dot}"
    );
    // The default-entry point of `c` has an edge to each of its initial
    // targets, both drawn inside it.
    assert_eq!(dot.matches("\"c\\i\" [shape=point").count(), 1, "{dot}");
    for target in ["x", "y"] {
        assert!(
            dot.contains(&format!("\"c\\i\" -> \"{target}\";")),
            "{target}\n{dot}"
        );
    }
}

#[test]
fn mermaid_draws_an_entry_to_every_initial_target() {
    let diagram = to_mermaid(&chart_with_several_initial_targets());
    for target in ["a", "b"] {
        assert!(
            diagram.lines().any(|l| l == format!("  [*] --> {target}")),
            "{target}\n{diagram}"
        );
    }
}

#[test]
fn sends_and_invokes_survive_the_xml_round_trip_attribute_for_attribute() {
    use scxml::model::{
        Content, Invoke, InvokeData, InvokeSource, Param, ParamValue, SendMessage, ValueOrExpr,
    };
    let value = |v: &str| ValueOrExpr::Value(v.into());
    let expr = |v: &str| ValueOrExpr::Expr(v.into());
    let param = |name: &str, value: ParamValue| Param {
        name: name.into(),
        value,
    };
    let send = |message, target, send_type, id, delay| Action {
        kind: ActionKind::Send {
            message,
            target,
            send_type,
            id,
            delay,
        },
    };
    let mut s = State::atomic("s");
    s.on_entry = vec![
        // Every value arm, a param of each kind and a namelist.
        send(
            SendMessage::Event {
                event: value("ping"),
                namelist: vec!["a".into(), "b".into()],
                params: vec![
                    param("p", ParamValue::Expr("1".into())),
                    param("q", ParamValue::Location("x.y".into())),
                ],
            },
            Some(value("#_internal")),
            Some(value("x")),
            Some(value("t1")),
            Some(value("2s")),
        ),
        // Every expression arm.
        send(
            SendMessage::Event {
                event: expr("name()"),
                namelist: Vec::new(),
                params: Vec::new(),
            },
            Some(expr("where()")),
            Some(expr("kind()")),
            Some(expr("slot")),
            Some(expr("later()")),
        ),
        // Content by expression in place of an event.
        send(
            SendMessage::Content(Content::Expr("body()".into())),
            None,
            None,
            None,
            None,
        ),
        Action::cancel("t1"),
        Action {
            kind: ActionKind::Cancel {
                sendid: expr("last()"),
            },
        },
    ];
    s.invokes = vec![
        Invoke {
            id: Some(value("i1")),
            invoke_type: Some(value("scxml")),
            source: Some(InvokeSource::Content(Content::Expr("doc()".into()))),
            autoforward: true,
            data: InvokeData::Params(vec![param("p", ParamValue::Expr("1".into()))]),
            finalize: vec![Action::raise("done")],
        },
        Invoke {
            id: Some(expr("where.id")),
            invoke_type: Some(expr("kind()")),
            source: Some(InvokeSource::Src(expr("url()"))),
            autoforward: false,
            data: InvokeData::Namelist(vec!["a".into(), "b".into()]),
            finalize: Vec::new(),
        },
        Invoke {
            data: InvokeData::Namelist(Vec::new()),
            source: Some(InvokeSource::Src(value("child.scxml"))),
            ..Invoke::new()
        },
    ];
    let chart = Statechart::new("s", vec![s]);
    let xml = to_xml(&chart).unwrap();
    for line in [
        r##"<send event="ping" target="#_internal" type="x" id="t1" delay="2s" namelist="a b">"##,
        r#"<param name="p" expr="1"/>"#,
        r#"<param name="q" location="x.y"/>"#,
        r#"<send eventexpr="name()" targetexpr="where()" typeexpr="kind()" idlocation="slot" delayexpr="later()"/>"#,
        r#"<content expr="body()"/>"#,
        r#"<cancel sendid="t1"/>"#,
        r#"<cancel sendidexpr="last()"/>"#,
        r#"<invoke type="scxml" id="i1" autoforward="true">"#,
        r#"<content expr="doc()"/>"#,
        r#"<finalize>"#,
        r#"<raise event="done"/>"#,
        r#"<invoke typeexpr="kind()" srcexpr="url()" idlocation="where.id" namelist="a b"/>"#,
        r#"<invoke src="child.scxml" namelist=""/>"#,
    ] {
        assert!(xml.lines().any(|l| l.trim() == line), "{line}\n{xml}");
    }
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    // A name of a namelist is an identifier: the reader splits the
    // attribute at white space.
    let mut s = State::atomic("s");
    s.on_entry.push(send(
        SendMessage::Event {
            event: value("e"),
            namelist: vec!["a b".into()],
            params: Vec::new(),
        },
        None,
        None,
        None,
        None,
    ));
    assert_eq!(
        to_xml(&Statechart::new("s", vec![s])),
        Err(scxml::ScxmlError::UnsafeIdentifier {
            context: scxml::Field::SendNamelist,
            state: Some("s".into()),
            transition: None,
            id: "a b".into(),
            fault: scxml::TextFault::Character(' '),
        })
    );
}

#[test]
fn the_chart_script_language_and_done_data_survive_the_xml_round_trip() {
    use scxml::model::{Content, DoneData, Param, ParamValue};
    let param = |name: &str, value: ParamValue| Param {
        name: name.into(),
        value,
    };
    let mut f = State::final_state("f");
    f.donedata = DoneData::Params(vec![
        param("total", ParamValue::Expr("sum()".into())),
        param("where", ParamValue::Location("x.y".into())),
    ]);
    let mut g = State::final_state("g");
    g.donedata = DoneData::Content(Content::Expr("result()".into()));
    let p = State::parallel(
        "p",
        vec![
            State::compound("r1", "f", vec![f]),
            State::compound("r2", "g", vec![g]),
        ],
    );
    let mut chart = Statechart::new("p", vec![p]);
    chart.datamodel_language = Some("ecmascript".into());
    // Markup characters, and white space at both ends, which the reader keeps
    // only under `xml:space="preserve"`.
    chart.script = Some("\n  if (a < b && c) { go(); }\n".into());
    let xml = to_xml(&chart).unwrap();
    assert!(xml.contains(" datamodel=\"ecmascript\""), "{xml}");
    assert!(
        xml.contains(
            "  <script xml:space=\"preserve\">\n  if (a &lt; b &amp;&amp; c) { go(); }\n</script>\n"
        ),
        "{xml}"
    );
    for line in [
        "<donedata>",
        r#"<param name="total" expr="sum()"/>"#,
        r#"<param name="where" location="x.y"/>"#,
        r#"<content expr="result()"/>"#,
    ] {
        assert!(xml.lines().any(|l| l.trim() == line), "{line}\n{xml}");
    }
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    // A script without white space at its ends is written without
    // `xml:space`.
    chart.script = Some("init()".into());
    let xml = to_xml(&chart).unwrap();
    assert!(xml.contains("  <script>init()</script>\n"), "{xml}");
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    // Done data and an assign of inline content hold the text as the model
    // holds it.
    let mut f = State::final_state("f");
    f.donedata = DoneData::Content(Content::Inline("{\"a\":1}".into()));
    f.on_entry.push(Action {
        kind: ActionKind::Assign {
            location: "x".into(),
            value: Content::Inline("{\"a\":1}".into()),
        },
    });
    let chart = Statechart::new("f", vec![f]);
    let xml = to_xml(&chart).unwrap();
    assert!(
        xml.contains("    <donedata>\n      <content>{\"a\":1}</content>\n    </donedata>\n"),
        "{xml}"
    );
    assert!(
        xml.contains("<assign location=\"x\">{\"a\":1}</assign>\n"),
        "{xml}"
    );
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
}

#[test]
fn a_state_data_model_survives_the_xml_round_trip() {
    use scxml::model::{DataItem, DataModel, DataValue};
    // The chart holds `x`, the state `s` holds `z`, and its child `t` holds
    // `y` with a `src`.
    let mut t = State::atomic("t");
    t.datamodel = DataModel {
        items: vec![DataItem {
            id: "y".into(),
            value: Some(DataValue::Src("data.json".into())),
        }],
    };
    let mut s = State::compound("s", "t", vec![t]);
    s.datamodel = DataModel::new().with_item(DataItem::with_expr("z", "{'a':1}"));
    let chart = Statechart::new("s", vec![s])
        .with_datamodel(DataModel::new().with_item(DataItem::with_expr("x", "0")));
    let xml = to_xml(&chart).unwrap();
    // A state's data model is its first child.
    assert!(
        xml.contains(
            "  <state id=\"s\" initial=\"t\">\n    <datamodel>\n      <data id=\"z\" expr=\"{&apos;a&apos;:1}\"/>\n    </datamodel>\n"
        ),
        "{xml}"
    );
    assert!(
        xml.contains(
            "    <state id=\"t\">\n      <datamodel>\n        <data id=\"y\" src=\"data.json\"/>\n      </datamodel>\n    </state>\n"
        ),
        "{xml}"
    );
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    // A data id of a state's data model counts against the chart's.
    let mut s = State::atomic("s");
    s.datamodel = DataModel::new().with_item(DataItem::new("x"));
    let twice = Statechart::new("s", vec![s])
        .with_datamodel(DataModel::new().with_item(DataItem::new("x")));
    assert_eq!(
        to_xml(&twice),
        Err(scxml::ScxmlError::DuplicateId {
            kind: scxml::IdKind::Data,
            state: Some("s".into()),
            transition: None,
            id: "x".into(),
        })
    );
    // An item's inline content is the text of its `<data>`, as the model
    // holds it.
    let mut s = State::atomic("s");
    s.datamodel = DataModel {
        items: vec![DataItem {
            id: "c".into(),
            value: Some(DataValue::Content("{'a':1}".into())),
        }],
    };
    let chart = Statechart::new("s", vec![s]);
    let xml = to_xml(&chart).unwrap();
    assert!(xml.contains("<data id=\"c\">{'a':1}</data>\n"), "{xml}");
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
}

// ── Inline content in XML ──────────────────────────────────────────────

/// One chart for each place that holds inline content, holding `text`
/// there: its name, the field of a refusal, whether the reader reads an
/// empty element there as the empty text, and the chart.
fn inline_places(text: &str) -> Vec<(&'static str, scxml::Field, bool, Statechart)> {
    use scxml::Field;
    use scxml::model::{
        Content, DataItem, DataModel, DataValue, DoneData, Invoke, InvokeSource, SendMessage,
    };
    let item = || DataModel {
        items: vec![DataItem {
            id: "d".into(),
            value: Some(DataValue::Content(text.into())),
        }],
    };
    let assign = || Action {
        kind: ActionKind::Assign {
            location: "x".into(),
            value: Content::Inline(text.into()),
        },
    };
    let leaving = |mut a: State| {
        a.transitions.push(Transition::new("go", "b"));
        Statechart::new("a", vec![a, State::final_state("b")])
    };
    let mut places = vec![(
        "chart-data",
        Field::DataContent,
        false,
        Statechart::new("a", vec![State::final_state("a")]).with_datamodel(item()),
    )];
    let mut a = State::atomic("a");
    a.datamodel = item();
    places.push(("state-data", Field::DataContent, false, leaving(a)));
    let mut a = State::atomic("a");
    a.on_entry.push(assign());
    places.push(("entry-assign", Field::AssignContent, false, leaving(a)));
    let mut p = State::compound("p", "a", vec![State::atomic("a")]);
    p.initial_actions.push(Action {
        kind: ActionKind::If {
            cond: "c".into(),
            actions: vec![assign()],
            else_ifs: Vec::new(),
            else_actions: None,
        },
    });
    places.push((
        "initial-if-assign",
        Field::AssignContent,
        false,
        Statechart::new("p", vec![p]),
    ));
    let mut a = State::atomic("a");
    a.transitions
        .push(Transition::new("go", "b").with_action(Action {
            kind: ActionKind::Send {
                message: SendMessage::Content(Content::Inline(text.into())),
                target: None,
                send_type: None,
                id: None,
                delay: None,
            },
        }));
    places.push((
        "transition-send",
        Field::SendContent,
        true,
        Statechart::new("a", vec![a, State::final_state("b")]),
    ));
    let mut a = State::atomic("a");
    a.invokes.push(Invoke {
        source: Some(InvokeSource::Content(Content::Inline(text.into()))),
        ..Invoke::new()
    });
    places.push(("invoke-content", Field::InvokeContent, true, leaving(a)));
    let mut a = State::atomic("a");
    a.invokes.push(Invoke {
        finalize: vec![assign()],
        ..Invoke::new()
    });
    places.push(("finalize-assign", Field::AssignContent, false, leaving(a)));
    let mut f = State::final_state("f");
    f.donedata = DoneData::Content(Content::Inline(text.into()));
    places.push((
        "donedata",
        Field::DoneDataContent,
        true,
        Statechart::new("f", vec![f]),
    ));
    places
}

/// Well-formed element content: markup with attributes and namespace
/// declarations of its own, references, CDATA sections, comments,
/// processing instructions, SCXML's own elements and white space at the
/// ends.
const WELL_FORMED_CONTENT: &[&str] = &[
    "{\"a\": [1, 2]}",
    "a > b and ]] and ]",
    "&amp;&lt;&gt;&apos;&quot;&#65;&#x4E2D;",
    "<e a=\"1\" b='&amp;'/>",
    "\n  <p:e xmlns:p=\"urn:p\" p:a=\"x\"><p:f/></p:e>\n",
    "<e xmlns=\"urn:d\"><f>text</f></e>",
    "<![CDATA[a < b && c]]>",
    "<!-- note - here --><?pi data?>",
    "<state id=\"x\"/><transition target=\"y\"/>",
    "inside <![CDATA[</data>]]> and after",
];

/// Texts that are not well-formed element content where they stand, or
/// that would read back as another chart.
const NOT_ELEMENT_CONTENT: &[&str] = &[
    "</data><data id=\"y\">",
    "</content><content>",
    "</assign>",
    "<e>",
    "<e></f>",
    "a < b",
    "a & b",
    "&nbsp;",
    "&#1;",
    "]]>",
    "<!-- a -- b -->",
    "<?xml version=\"1.0\"?>",
    "<!DOCTYPE x>",
    "<p:e/>",
    "<e a=\"1\"b=\"2\"/>",
    "<e a=\"<\"/>",
    "<e a=\"1\" a=\"2\"/>",
    "<e xmlns:p=\"\"/>",
    "<![CDATA[x",
    " ",
];

#[test]
fn inline_content_is_written_as_the_model_holds_it_in_every_place() {
    for text in WELL_FORMED_CONTENT {
        for (place, _, _, chart) in inline_places(text) {
            let xml = to_xml(&chart).unwrap_or_else(|e| panic!("{place} {text:?}: {e}"));
            assert!(xml.contains(&format!(">{text}</")), "{place}\n{xml}");
            assert_eq!(parse_xml(&xml).unwrap(), chart, "{place}\n{xml}");
        }
    }
    // The empty text is the empty `<content>`, and reads back as itself;
    // `<data>` and `<assign>` read an empty element as no content.
    for (place, field, keeps_empty, chart) in inline_places("") {
        match to_xml(&chart) {
            Ok(xml) => {
                assert!(keeps_empty, "{place}\n{xml}");
                assert!(xml.contains("<content></content>"), "{place}\n{xml}");
                assert_eq!(parse_xml(&xml).unwrap(), chart, "{place}\n{xml}");
            }
            Err(error) => {
                assert!(!keeps_empty, "{place}: {error}");
                assert!(
                    matches!(&error, scxml::ScxmlError::UnsafeText { context, fault: scxml::TextFault::NotElementContent, .. } if *context == field),
                    "{place}: {error:?}"
                );
            }
        }
    }
}

#[test]
fn inline_content_that_is_not_element_content_is_refused_in_every_place() {
    use scxml::{ScxmlError, TextFault};
    for text in NOT_ELEMENT_CONTENT {
        for (place, field, _, chart) in inline_places(text) {
            match to_xml(&chart) {
                Err(ScxmlError::UnsafeText {
                    context,
                    text: held,
                    fault: TextFault::NotElementContent,
                    ..
                }) => {
                    assert_eq!(context, field, "{place} {text:?}");
                    assert_eq!(held, *text, "{place}");
                }
                other => panic!("{place} {text:?}: {other:?}"),
            }
        }
    }
    // A character XML 1.0 cannot hold is refused by name, as in every
    // other text.
    for (place, field, _, chart) in inline_places("a\u{1}b") {
        assert!(
            matches!(to_xml(&chart), Err(ScxmlError::UnsafeText { context, fault: TextFault::Character('\u{1}'), .. }) if context == field),
            "{place}"
        );
    }
}

#[test]
fn the_extension_namespace_is_declared_for_inline_content_that_names_its_prefix() {
    let declared = format!("xmlns:gnomes=\"{EXT_NS}\"");
    for (place, _, _, chart) in inline_places("<gnomes:e gnomes:a=\"1\"/>") {
        let xml = to_xml(&chart).unwrap_or_else(|e| panic!("{place}: {e}"));
        assert!(xml.contains(&declared), "{place}\n{xml}");
        assert_eq!(parse_xml(&xml).unwrap(), chart, "{place}\n{xml}");
    }
    // Content that declares the prefix itself binds it there, and the root
    // declares nothing for it.
    for (place, _, _, chart) in inline_places("<gnomes:e xmlns:gnomes=\"urn:x\"/>") {
        let xml = to_xml(&chart).unwrap_or_else(|e| panic!("{place}: {e}"));
        assert!(!xml.contains(&declared), "{place}\n{xml}");
        assert_eq!(parse_xml(&xml).unwrap(), chart, "{place}\n{xml}");
    }
}

#[test]
fn inline_content_nests_as_deep_as_the_reader_reads_in_every_place() {
    // The reader counts the levels of elements in sixteen bits. In each
    // place the writer accepts the deepest nesting whose document the
    // reader reads back, and refuses one level more, which the reader
    // refuses too.
    let nested = |n: usize| format!("{}{}", "<e>".repeat(n), "</e>".repeat(n));
    for (place, field, _, _) in inline_places("") {
        let chart = |n: usize| {
            inline_places(&nested(n))
                .into_iter()
                .find(|(name, ..)| *name == place)
                .map(|(.., chart)| chart)
                .unwrap()
        };
        let (mut low, mut high) = (0usize, usize::from(u16::MAX));
        while low < high {
            let mid = (low + high).div_ceil(2);
            if to_xml(&chart(mid)).is_ok() {
                low = mid;
            } else {
                high = mid - 1;
            }
        }
        assert!(low > 65_000, "{place}: {low}");
        let deepest = chart(low);
        let xml = to_xml(&deepest).unwrap();
        assert_eq!(parse_xml(&xml).unwrap(), deepest, "{place}");
        let deeper = xml.replacen(&nested(low), &nested(low + 1), 1);
        assert!(parse_xml(&deeper).is_err(), "{place}");
        assert!(
            matches!(to_xml(&chart(low + 1)), Err(scxml::ScxmlError::UnsafeText { context, fault: scxml::TextFault::NotElementContent, .. }) if context == field),
            "{place}"
        );
    }
}

mod inline_content_round_trip {
    use super::*;
    use proptest::prelude::*;

    /// Pieces of well-formed element content. None starts with `>`, so no
    /// two side by side form `]]>`.
    const PIECES: &[&str] = &[
        "text",
        " ",
        "\n",
        "\t",
        "a > b",
        "]",
        "]]",
        "\"q\" 'a'",
        "\u{E9}\u{4E2D}\u{1F600}",
        "\u{85}",
        "&amp;",
        "&lt;",
        "&#65;",
        "&#x4E2D;",
        "<![CDATA[a < b & ]]>",
        "<!-- c - d -->",
        "<?pi data?>",
        "<e/>",
        "<e a=\"1\" b='&amp;'/>",
        "<p:e xmlns:p=\"urn:p\" p:a=\"x\"/>",
        "<state id=\"x\"/>",
    ];

    /// Start tags, with the name of their end tag.
    const ELEMENTS: &[(&str, &str)] = &[
        ("e", "e"),
        ("e x=\"1\"", "e"),
        ("p:e xmlns:p=\"urn:p\"", "p:e"),
        ("e xmlns=\"urn:d\"", "e"),
        ("data", "data"),
    ];

    /// Well-formed element content, of pieces and elements nested three
    /// levels deep.
    pub(super) fn fragment() -> impl Strategy<Value = String> {
        let piece = proptest::sample::select(PIECES).prop_map(str::to_string);
        piece.prop_recursive(3, 24, 4, |inner| {
            let list = proptest::collection::vec(inner, 0..4).prop_map(|v| v.concat());
            prop_oneof![
                list.clone(),
                (proptest::sample::select(ELEMENTS), list)
                    .prop_map(|((open, close), body)| format!("<{open}>{body}</{close}>")),
            ]
        })
    }

    /// Well-formed content, a text of `NOT_ELEMENT_CONTENT`, the prefix of
    /// the extension, or such a text inside well-formed content.
    pub(super) fn mixed() -> impl Strategy<Value = String> {
        let broken = || {
            prop_oneof![
                proptest::sample::select(NOT_ELEMENT_CONTENT).prop_map(str::to_string),
                Just("<gnomes:e/>".to_string()),
                Just("\u{FFFF}".to_string()),
            ]
        };
        prop_oneof![
            2 => fragment(),
            1 => broken(),
            2 => (fragment(), broken(), fragment()).prop_map(|(a, b, c)| format!("{a}{b}{c}")),
            1 => (fragment(), broken()).prop_map(|(a, b)| format!("<e>{a}{b}</e>")),
        ]
    }

    proptest! {
        #[test]
        fn well_formed_content_is_written_and_read_back_in_every_place(text in fragment()) {
            for (place, _, keeps_empty, chart) in inline_places(&text) {
                let blank = text.chars().all(|c| matches!(c, ' ' | '\t' | '\n' | '\r'));
                match to_xml(&chart) {
                    Ok(xml) => {
                        prop_assert!(!blank || (keeps_empty && text.is_empty()), "{place}\n{xml}");
                        let again = parse_xml(&xml)
                            .map_err(|e| TestCaseError::fail(format!("{place}: {e}\n{xml}")))?;
                        prop_assert_eq!(again, chart, "{}", place);
                    }
                    Err(e) => prop_assert!(blank, "{place} {text:?}: {e}"),
                }
            }
        }

        #[test]
        fn inline_content_the_writer_accepts_reads_back_in_every_place(text in mixed()) {
            use scxml::{ScxmlError, TextFault};
            for (place, field, _, chart) in inline_places(&text) {
                match to_xml(&chart) {
                    Ok(xml) => {
                        let again = parse_xml(&xml)
                            .map_err(|e| TestCaseError::fail(format!("{place}: {e}\n{xml}")))?;
                        prop_assert_eq!(again, chart, "{}", place);
                    }
                    Err(ScxmlError::UnsafeText {
                        context,
                        fault: TextFault::NotElementContent | TextFault::Character(_),
                        ..
                    }) => prop_assert_eq!(context, field, "{}", place),
                    Err(e) => prop_assert!(false, "{place} {text:?}: {e:?}"),
                }
            }
        }
    }
}

#[test]
fn the_xml_round_trip_keeps_initial_content() {
    let then = Action {
        kind: ActionKind::If {
            cond: "ready".into(),
            actions: vec![Action::raise("go")],
            else_ifs: Vec::new(),
            else_actions: Some(vec![Action::log(Some("wait".into()), None)]),
        },
    };
    let chart = StatechartBuilder::new("s")
        .compound("s", "b", |s| {
            s.initial_action(Action::assign("x", "1"))
                .initial_action(then);
            s.state("a", |_| {});
            s.final_state("b");
        })
        .build();
    let xml = to_xml(&chart).unwrap();
    // The actions stand inside the transition of `<initial>`, which names
    // the one id, and no `initial` attribute is written beside it.
    assert!(
        xml.contains(
            "  <state id=\"s\">\n    <initial>\n      <transition target=\"b\">\n        <assign location=\"x\" expr=\"1\"/>\n        <if cond=\"ready\">\n"
        ),
        "{xml}"
    );
    assert!(xml.contains("    </initial>\n"), "{xml}");
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
}

#[cfg(feature = "json")]
#[test]
fn the_writers_refuse_initial_actions_without_an_initial_target() {
    // Initial actions beside an empty list have no document: the transition
    // of `<initial>` needs a target. Every writer refuses the chart before
    // it writes anything.
    let chart = StatechartBuilder::new("s")
        .compound("s", "b", |s| {
            s.initial(Vec::<&str>::new())
                .initial_action(Action::raise("go"));
            s.final_state("b");
        })
        .build();
    let refusal = scxml::ScxmlError::InitialActionsWithoutTarget("s".into());
    assert_eq!(to_xml(&chart), Err(refusal.clone()));
    let mut out = String::new();
    assert_eq!(
        scxml::export::xml::write_xml(&chart, &mut out),
        Err(refusal.clone())
    );
    assert!(out.is_empty(), "{out}");
    assert_eq!(
        scxml::export::json::to_json(&chart).err(),
        Some(refusal.clone())
    );
    assert_eq!(
        scxml::export::json::to_json_string(&chart).err(),
        Some(refusal)
    );
    // With an initial id the same actions stand in `<initial>`, and every
    // writer writes the chart.
    let mut named = chart.clone();
    named.states[0].initial = vec!["b".into()];
    assert_eq!(parse_xml(&to_xml(&named).unwrap()).unwrap(), named);
    assert_eq!(
        parse_json(&scxml::export::json::to_json_string(&named).unwrap()).unwrap(),
        named
    );
}

#[test]
fn the_xml_round_trip_keeps_several_initial_targets() {
    let chart = chart_with_several_initial_targets();
    let xml = to_xml(&chart).unwrap();
    // The chart's list is its attribute, the ids joined by one space.
    assert!(xml.contains(" initial=\"a b\""), "{xml}");
    // The list of `c` is the element, with one transition to both ids.
    assert!(
        xml.contains(
            "  <state id=\"c\">\n    <initial>\n      <transition target=\"x y\"/>\n    </initial>\n"
        ),
        "{xml}"
    );
    // A list of one id is still the attribute.
    assert!(
        xml.contains("<state id=\"a_region\" initial=\"a\">"),
        "{xml}"
    );
    assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    // An empty list on the chart writes no attribute and reads back empty,
    // and so does a chart without states.
    let none = Vec::<&str>::new;
    for chart in [
        StatechartBuilder::new("a")
            .initial(none())
            .final_state("a")
            .build(),
        StatechartBuilder::new("a").initial(none()).build(),
    ] {
        let xml = to_xml(&chart).unwrap();
        assert!(!xml.contains("initial="), "{xml}");
        assert_eq!(parse_xml(&xml).unwrap(), chart, "{xml}");
    }
}

// ── Folded states in DOT ──────────────────────────────────────────────

#[test]
fn folding_draws_a_composite_state_as_one_node() {
    let chart = example("parallel_checks");
    let dot = to_dot_with(&chart, &DotOptions::folding(["screening"]));
    assert!(!dot.contains("cluster_screening"), "{dot}");
    assert!(!dot.contains("screening\\@"), "no anchor\n{dot}");
    let names = dot_node_names(&dot);
    assert_eq!(
        names.iter().filter(|n| **n == "screening").count(),
        1,
        "{dot}"
    );
    assert!(
        dot.contains(
            "  \"screening\" [shape=box, style=filled, fillcolor=\"#FF8C00\", fontcolor=white, label=\"screening\"];\n"
        ),
        "{dot}"
    );
    // No state inside it is drawn.
    for inner in [
        "sanctions_screening",
        "sanctions_pending",
        "sanctions_escalated",
        "sanctions_passed",
        "sanctions_blocked",
        "fraud_screening",
        "fraud_pending",
        "fraud_manual_review",
        "fraud_passed",
        "fraud_blocked",
    ] {
        assert!(!dot.contains(&format!("\"{inner}")), "{inner}\n{dot}");
    }
    // One edge at it for each transition that crosses its border: its own
    // three, and the start edge. No edge lies inside it.
    let at_it: Vec<&str> = dot
        .lines()
        .filter(|l| l.contains(" -> ") && l.contains("\"screening\""))
        .collect();
    assert_eq!(at_it.len(), 4, "{at_it:#?}\n{dot}");
    assert!(
        dot.contains(&format!("  {} -> \"screening\";\n", start_node(&dot))),
        "{dot}"
    );
    for edge in [
        "  \"screening\" -> \"ready_to_release\" [label=\"checks_complete [ops.all_clear]\"];\n",
        "  \"screening\" -> \"blocked\" [label=\"check_failed\"];\n",
        "  \"screening\" -> \"blocked\" [label=\"timeout \u{23F1}PT30M\", style=dashed, color=\"#E74C3C\"];\n",
    ] {
        assert!(dot.contains(edge), "{edge}\n{dot}");
    }
    assert_eq!(dot.matches(" -> ").count(), 5, "and release:\n{dot}");
}

#[test]
fn folding_a_state_keeps_its_loop_and_draws_merged_edges_once() {
    // `p` holds `a` and `b`; both have a transition `out` to `z`, `a` one to
    // `b`, and `p` one to itself and one to `a`.
    let chart = StatechartBuilder::new("p")
        .compound("p", "a", |p| {
            p.state("a", |s| {
                s.on_event("out", "z");
                s.on_event("next", "b");
            });
            p.state("b", |s| {
                s.on_event("out", "z");
            });
            p.on_event("again", "p");
            p.on_event("reset", "a");
        })
        .state("z", |s| {
            s.on_event("back", "b");
        })
        .build();

    let dot = to_dot_with(&chart, &DotOptions::folding(["p"]));
    // The loop of `p` to itself is drawn; its transition to `a` and the one
    // of `a` to `b` lie inside it and are not.
    assert!(
        dot.contains("  \"p\" -> \"p\" [label=\"again\"];\n"),
        "{dot}"
    );
    assert!(!dot.contains("label=\"reset\""), "{dot}");
    assert!(!dot.contains("label=\"next\""), "{dot}");
    // `out` of `a` and of `b` draw the same edge, once; `back` ends at `p`.
    assert_eq!(
        dot.matches("  \"p\" -> \"z\" [label=\"out\"];\n").count(),
        1,
        "{dot}"
    );
    assert!(
        dot.contains("  \"z\" -> \"p\" [label=\"back\"];\n"),
        "{dot}"
    );
    // The start edge ends at the folded state.
    assert!(
        dot.contains(&format!("  {} -> \"p\";\n", start_node(&dot))),
        "{dot}"
    );
}

#[test]
fn folding_an_unknown_id_draws_as_to_dot() {
    let chart = example("parallel_checks");
    let plain = to_dot(&chart);
    assert_eq!(to_dot_with(&chart, &DotOptions::default()), plain);
    assert_eq!(to_dot_with(&chart, &DotOptions::folding(["nope"])), plain);
    // An atomic state is not folded either.
    assert_eq!(
        to_dot_with(&chart, &DotOptions::folding(["ready_to_release"])),
        plain
    );
    let mut out = String::new();
    write_dot_with(&chart, &DotOptions::folding(["nope"]), &mut out).unwrap();
    assert_eq!(out, plain);
}

#[test]
fn a_folded_id_with_a_quote_is_escaped() {
    let id = "a\"b\\c";
    let chart = StatechartBuilder::new(id)
        .compound(id, "x", |c| {
            c.state("x", |s| {
                s.on_event("go", "out");
            })
        })
        .state("out", |_| {})
        .build();
    let dot = to_dot_with(&chart, &DotOptions::folding([id]));
    assert_eq!(
        dot_node_names(&dot)
            .iter()
            .filter(|n| **n == "a\\\"b\\\\c")
            .count(),
        1,
        "{dot}"
    );
    assert!(!dot.contains("cluster_"), "{dot}");
    assert!(!dot.contains("\"x\""), "{dot}");
    assert!(
        dot.contains("  \"a\\\"b\\\\c\" -> \"out\" [label=\"go\"];\n"),
        "{dot}"
    );
}

// ── Names with white space at their ends ───────────────────────────────

/// The places that hold a name the readers read without the XML white
/// space at its ends, each with the field the writers name for it and the
/// state that holds it: the chart's name, the name of a param of a send, a
/// custom action's name and the name of its param, and the name of a param
/// of an invocation and of done data.
const NAME_PLACES: [(&str, scxml::Field, Option<&str>); 6] = [
    ("chart-name", scxml::Field::ChartName, None),
    ("send-param", scxml::Field::ParamName, Some("a")),
    ("custom-act", scxml::Field::CustomActionName, Some("a")),
    ("custom-key", scxml::Field::CustomActionParamName, Some("a")),
    ("invoke-param", scxml::Field::ParamName, Some("a")),
    ("done-param", scxml::Field::ParamName, Some("b")),
];

/// A chart with a name in each place of `NAME_PLACES`, each the one `name`
/// gives for it: the chart's name; a send with a param and a custom action
/// with a param, as entry actions of `a`; an invocation of `a` with a param;
/// and done data with a param on the final state `b`.
fn chart_named(name: impl Fn(&str) -> String) -> Statechart {
    use scxml::model::{
        DoneData, Invoke, InvokeData, InvokeSource, Param, ParamValue, SendMessage, ValueOrExpr,
    };
    let param = |place: &str, expr: &str| Param {
        name: name(place).into(),
        value: ParamValue::Expr(expr.into()),
    };
    let mut a = State::atomic("a");
    a.on_entry.push(Action {
        kind: ActionKind::Send {
            message: SendMessage::Event {
                event: ValueOrExpr::Value("e".into()),
                namelist: vec![],
                params: vec![param("send-param", "1")],
            },
            target: None,
            send_type: None,
            id: None,
            delay: None,
        },
    });
    a.on_entry.push(Action {
        kind: ActionKind::Custom {
            name: name("custom-act").into(),
            params: vec![(name("custom-key").into(), "v".into())],
        },
    });
    a.invokes.push(Invoke {
        invoke_type: Some(ValueOrExpr::Value("t".into())),
        source: Some(InvokeSource::Src(ValueOrExpr::Value("s".into()))),
        data: InvokeData::Params(vec![param("invoke-param", "2")]),
        ..Invoke::new()
    });
    a.transitions.push(Transition::new("go", "b"));
    let mut b = State::final_state("b");
    b.donedata = DoneData::Params(vec![param("done-param", "3")]);
    let mut chart = Statechart::new("a", vec![a, b]);
    chart.name = Some(name("chart-name").into());
    chart
}

/// `chart_named` with `name` in `place` and the name `n` everywhere else.
fn chart_naming(place: &str, name: &str) -> Statechart {
    chart_named(|p| (if p == place { name } else { "n" }).to_string())
}

/// The refusal of the name `name` in `place` by every writer.
fn padded_name_refusal(place: &str, name: &str) -> scxml::ScxmlError {
    let (_, context, state) = NAME_PLACES
        .iter()
        .find(|(p, _, _)| *p == place)
        .copied()
        .unwrap();
    scxml::ScxmlError::UnsafeText {
        context,
        state: state.map(str::to_string),
        transition: None,
        text: name.into(),
        fault: scxml::TextFault::WhiteSpaceAtEnd,
    }
}

#[test]
fn the_writer_refuses_a_name_with_white_space_at_its_ends_in_every_place() {
    for (place, _, _) in NAME_PLACES {
        for name in [" x", "x\t", "\r\nx \n", " "] {
            let chart = chart_naming(place, name);
            assert_eq!(
                to_xml(&chart),
                Err(padded_name_refusal(place, name)),
                "{place} {name:?}"
            );
            // Nothing is written for the refused chart.
            let mut out = String::new();
            assert_eq!(
                scxml::export::xml::write_xml(&chart, &mut out),
                Err(padded_name_refusal(place, name)),
                "{place} {name:?}"
            );
            assert!(out.is_empty(), "{place} {name:?}: {out}");
        }
    }
}

#[cfg(feature = "json")]
#[test]
fn to_json_refuses_a_name_with_white_space_at_its_ends_in_every_place() {
    use scxml::export::json::{to_json, to_json_string};
    for (place, _, _) in NAME_PLACES {
        for name in [" x", "x\t", "\r\nx \n", " "] {
            let chart = chart_naming(place, name);
            assert_eq!(
                to_json(&chart).map(|_| ()),
                Err(padded_name_refusal(place, name)),
                "{place} {name:?}"
            );
            assert_eq!(
                to_json_string(&chart).map(|_| ()),
                Err(padded_name_refusal(place, name)),
                "{place} {name:?}"
            );
        }
    }
}

#[cfg(feature = "json")]
#[test]
fn the_writer_writes_a_name_with_white_space_inside_and_reads_it_back() {
    use scxml::export::json::to_json_string;
    for (place, _, _) in NAME_PLACES {
        for name in ["a b", "a\tb", ""] {
            let chart = chart_naming(place, name);
            let xml = to_xml(&chart).unwrap_or_else(|e| panic!("{place} {name:?}: {e}"));
            assert_eq!(
                parse_xml(&xml),
                Ok(chart.clone()),
                "{place} {name:?}\n{xml}"
            );
            let json = to_json_string(&chart).unwrap_or_else(|e| panic!("{place} {name:?}: {e}"));
            assert_eq!(parse_json(&json), Ok(chart), "{place} {name:?}\n{json}");
        }
    }
}

#[cfg(feature = "json")]
mod name_rule {
    use super::*;
    use proptest::prelude::*;

    const XML_SPACE: [char; 4] = [' ', '\t', '\n', '\r'];

    /// A name of zero to six characters XML 1.0 holds, white space among
    /// them.
    fn name() -> impl Strategy<Value = String> {
        proptest::collection::vec(
            proptest::sample::select(super::xml_ids_round_trip::held()),
            0..7,
        )
        .prop_map(|chars| chars.into_iter().collect())
    }

    /// Zero to two characters of XML white space.
    fn pad() -> impl Strategy<Value = String> {
        proptest::collection::vec(proptest::sample::select(XML_SPACE.to_vec()), 0..3)
            .prop_map(|chars| chars.into_iter().collect())
    }

    /// A document with a name in each place of `NAME_PLACES`, each written
    /// as `written` gives it, in the shape of `chart_named`.
    fn document(written: &str) -> String {
        format!(
            r#"<scxml xmlns="{SCXML_NS}" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" name="{written}" initial="a">
  <state id="a">
    <onentry>
      <send event="e"><param name="{written}" expr="1"/></send>
      <gnomes:action name="{written}"><gnomes:param name="{written}" value="v"/></gnomes:action>
    </onentry>
    <invoke type="t" src="s"><param name="{written}" expr="2"/></invoke>
    <transition event="go" target="b"/>
  </state>
  <final id="b"><donedata><param name="{written}" expr="3"/></donedata></final>
</scxml>"#
        )
    }

    /// White space in an attribute, as itself or as character references.
    fn space_in_xml(space: &str, references: bool) -> String {
        if references {
            space.chars().map(|c| format!("&#{};", c as u32)).collect()
        } else {
            space.to_string()
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(256))]

        /// The rule of the writers is the readers' trim: a name is refused
        /// exactly when it begins or ends with XML white space, and any
        /// other name is written and read back equal.
        #[test]
        fn the_writer_refuses_exactly_the_names_the_readers_trim(
            name in name(),
            place in 0..NAME_PLACES.len(),
        ) {
            use scxml::export::json::{to_json, to_json_string};
            let (place, _, _) = NAME_PLACES[place];
            let chart = chart_naming(place, &name);
            if name.trim_matches(XML_SPACE) != name {
                prop_assert_eq!(to_xml(&chart), Err(padded_name_refusal(place, &name)));
                prop_assert_eq!(
                    to_json(&chart).map(|_| ()),
                    Err(padded_name_refusal(place, &name))
                );
            } else {
                let xml = to_xml(&chart)
                    .map_err(|e| TestCaseError::fail(format!("{place} {name:?}: {e}")))?;
                prop_assert_eq!(parse_xml(&xml), Ok(chart.clone()));
                let json = to_json_string(&chart)
                    .map_err(|e| TestCaseError::fail(format!("{place} {name:?}: {e}")))?;
                prop_assert_eq!(parse_json(&json), Ok(chart));
            }
        }

        /// The refusal is sound: every chart a reader of the crate returns,
        /// from a document whose names carry white space at their ends, as
        /// itself or as references in XML and escaped in JSON, is written by
        /// both writers, and the XML reads back equal.
        #[test]
        fn every_name_a_reader_returns_is_written(
            name in name(),
            before in pad(),
            after in pad(),
            references in any::<bool>(),
        ) {
            use scxml::export::json::to_json;
            let limits = scxml::sanitize::InputLimits::default();
            let written = format!(
                "{}{}{}",
                space_in_xml(&before, references),
                faithful_xml(&name),
                space_in_xml(&after, references)
            );
            let xml = document(&written);
            let padded = format!("{before}{name}{after}");
            let mut json = scxml::export::json::to_json_string(&chart_named(|p| format!("zq{p}")))
                .map_err(|e| TestCaseError::fail(e.to_string()))?;
            for (place, _, _) in NAME_PLACES {
                let quoted = format!("\"zq{place}\"");
                prop_assert_eq!(json.matches(&quoted).count(), 1);
                json = json.replace(&quoted, &serde_json::to_string(&padded).unwrap());
            }
            // The trusted readers read both documents.
            let read = [
                ("parse_xml", parse_xml(&xml)),
                ("parse_untrusted", scxml::sanitize::parse_untrusted(&xml, &limits)),
                ("parse_json", parse_json(&json)),
                ("parse_json_untrusted", scxml::sanitize::parse_json_untrusted(&json, &limits)),
            ];
            prop_assert!(read[0].1.is_ok(), "{:?}\n{}", read[0].1, xml);
            prop_assert!(read[2].1.is_ok(), "{:?}\n{}", read[2].1, json);
            for (reader, chart) in read {
                let Ok(chart) = chart else { continue };
                let text = to_xml(&chart)
                    .map_err(|e| TestCaseError::fail(format!("{reader}: {e}\n{xml}")))?;
                prop_assert_eq!(parse_xml(&text), Ok(chart.clone()), "{}", reader);
                prop_assert!(to_json(&chart).is_ok(), "{}: {:?}", reader, to_json(&chart));
            }
        }
    }
}
