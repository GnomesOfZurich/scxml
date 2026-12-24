//! `diagnose`: every finding of a document with its own range.

use scxml::validate::{Diagnosis, diagnose, warnings};
use scxml::{ScxmlError, XmlOptions, parse_xml_with, validate_all};

const NS: &str = "xmlns=\"http://www.w3.org/2005/07/scxml\"";

/// The document without its `«` and `»`, and what each pair encloses, as a
/// byte range with the text.
fn unmark(marked: &str) -> (String, Vec<(usize, String)>) {
    let marked = marked.replace("NS", NS);
    let (mut text, mut marks) = (String::new(), Vec::new());
    for (i, part) in marked.split(['«', '»']).enumerate() {
        if i % 2 == 1 {
            marks.push((text.len(), part.to_string()));
        }
        text.push_str(part);
    }
    (text, marks)
}

fn placed(xml: &str, found: &Diagnosis) -> Vec<(usize, String)> {
    let mut places: Vec<(usize, String)> = found
        .errors
        .iter()
        .map(|error| error.span)
        .chain(found.warnings.iter().map(|warning| warning.span))
        .map(|span| (span.offset, xml[span.range()].to_string()))
        .collect();
    places.sort();
    places
}

/// The findings of the document are at the marked ranges, no more and no
/// fewer, and their kinds are `kinds`, sorted.
#[track_caller]
fn finds(kinds: &[&str], marked: &str) -> Diagnosis {
    let (xml, marks) = unmark(marked);
    let found = diagnose(&xml, &XmlOptions::default());
    let texts: Vec<String> = found
        .errors
        .iter()
        .map(|error| format!("{:?}", error.item))
        .chain(found.warnings.iter().map(|w| format!("{:?}", w.item)))
        .collect();
    assert_eq!(placed(&xml, &found), marks, "{texts:#?}");
    let mut names: Vec<&str> = texts
        .iter()
        .map(|text| text.split([' ', '(', '{']).next().unwrap_or_default())
        .collect();
    names.sort_unstable();
    let mut kinds = kinds.to_vec();
    kinds.sort_unstable();
    assert_eq!(names, kinds);
    found
}

#[test]
fn each_state_with_a_repeated_id_keeps_its_own_findings() {
    finds(
        &[
            "DuplicateStateId",
            "UnknownTarget",
            "UnknownTarget",
            "InvalidDelay",
        ],
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"«x»\"/></state><state id=\"«a»\"><transition event=\"e\" delay=\"«soon»\" target=\"«x»\"/></state></scxml>",
    );
}

#[test]
fn equal_findings_are_each_at_their_own_place() {
    finds(
        &["UnknownTarget", "UnknownTarget", "IllegalTargetSet"],
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"«x» a «x» «b»\"/></state><final id=\"b\"/></scxml>",
    );
    finds(
        &[
            "BlankIfCondition",
            "BlankIfCondition",
            "InvalidDelay",
            "InvalidDelay",
        ],
        "<scxml NS><state id=\"a\"><onexit><if cond=\"« »\"><send event=\"x\" delay=\"«1»\"/></if></onexit><onentry><send event=\"x\" delay=\"«1»\"/><if «cond=\"\"»/></onentry><transition event=\"e\" target=\"a\"/></state></scxml>",
    );
    finds(
        &["NestedRaise", "NestedRaise"],
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"a\"><if cond=\"c\">«<raise event=\"r\"/>»<else/>«<send event=\"r\" target=\"#_internal\"/>»</if></transition></state></scxml>",
    );
}

#[test]
fn a_document_that_reads_is_diagnosed_as_it_is_validated() {
    for entry in std::fs::read_dir("examples").expect("the examples") {
        let path = entry.expect("an entry").path();
        if path.extension().is_none_or(|e| e != "scxml") {
            continue;
        }
        let xml = std::fs::read_to_string(&path).expect("a text");
        // A target is broken, so there is something to find.
        let broken = xml.replacen(" target=\"", " target=\"nowhere ", 1);
        for xml in [xml, broken] {
            let found = diagnose(&xml, &XmlOptions::default());
            let parsed = parse_xml_with(&xml, &XmlOptions::default()).expect("the example reads");
            let errors: Vec<ScxmlError> = found.errors.into_iter().map(|e| e.item).collect();
            assert_eq!(errors, validate_all(&parsed.chart), "{path:?}");
            let mut listed = parsed.warnings.clone();
            listed.extend(warnings(&parsed.chart));
            let named: Vec<_> = found.warnings.into_iter().map(|w| w.item).collect();
            assert_eq!(named, listed, "{path:?}");
            assert_eq!(found.chart.as_ref(), Some(&parsed.chart));
            assert_eq!(found.spans, parsed.spans);
            assert!(found.complete);
        }
    }
}

#[test]
fn a_nested_raise_is_found_among_those_that_are_not() {
    finds(
        &["NestedRaise", "NestedRaise", "NestedRaise"],
        "<scxml NS><state id=\"a\"><onentry><raise event=\"r\"/><if cond=\"c\"><foreach array=\"x\" item=\"y\"><log/></foreach>«<raise event=\"r\"/>»</if><raise event=\"r\"/></onentry><transition event=\"e\" target=\"a\"><raise event=\"r\"/><if cond=\"c\"><send event=\"r\" target=\"t\"/>«<raise event=\"r\"/>»</if></transition><transition event=\"f\" target=\"a\"><foreach array=\"x\" item=\"y\">«<raise event=\"r\"/>»</foreach></transition></state></scxml>",
    );
}

// ── Documents the reader refuses ───────────────────────────────────────

#[test]
fn every_refused_attribute_is_found_and_so_is_what_follows() {
    let found = finds(
        &[
            "UnexpectedAttribute",
            "UnexpectedAttribute",
            "InvalidAttribute",
            "UnsafeIdentifier",
            "MissingAttribute",
            "UnknownTarget",
            "InvalidDelay",
        ],
        "<scxml NS initial=\"a\"><state id=\"a\" «colour»=\"red\" «name»=\"x\"><onentry>«<raise/>»</onentry><transition event=\"e\" type=\"«odd»\" target=\"b\"/><transition event=\"f\" delay=\"«soon»\" target=\"«nowhere»\"/></state><state id=\"b\"><transition event=\"e\" target=\"«2» a\"/></state></scxml>",
    );
    assert!(found.complete);
    assert_eq!(found.chart.expect("a chart").states.len(), 2);
}

#[test]
fn an_element_left_open_ends_before_the_next_part_of_its_state() {
    let found = finds(
        &["UnexpectedElement", "UnknownTarget"],
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"b\">\n«<transition event=\"f\" target=\"nowhere\"/>»</state>\n<state id=\"b\"><transition event=\"g\" target=\"«gone»\"/></state></scxml>"
            .replace("nowhere", "b")
            .as_str(),
    );
    let chart = found.chart.expect("a chart");
    assert_eq!(chart.states[0].transitions.len(), 2);
    assert_eq!(chart.states.len(), 2);
    finds(
        &["UnexpectedElement", "UnknownTarget"],
        "<scxml NS><state id=\"a\"><onentry><raise event=\"r\">«<log/>»</onentry><transition event=\"g\" target=\"«gone»\"/></state></scxml>",
    );
    // One that is misplaced and not left open: its parent's end tag stands.
    finds(
        &["UnexpectedElement", "UnknownTarget"],
        "<scxml NS><state id=\"a\"><onentry>«<state id=\"b\">»<transition event=\"e\" target=\"a\"/></state></onentry><transition event=\"g\" target=\"«gone»\"/></state></scxml>",
    );
}

#[test]
fn an_end_tag_that_does_not_match_ends_what_it_names() {
    finds(
        &["Xml", "UnknownTarget"],
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"b\"/><onentry><log/>«</state>»<state id=\"b\"><transition event=\"g\" target=\"«gone» a\"/></state></scxml>",
    );
    finds(
        &["Xml", "UnknownTarget"],
        "<scxml NS><state id=\"a\"><transition event=\"g\" target=\"«gone»\"/>«</transition>»</state></scxml>",
    );
    finds(
        &["Xml", "UnknownTarget"],
        "<scxml NS><state id=\"a\"><transition event=\"g\" target=\"«gone»\"/>«»",
    );
}

#[test]
fn a_tag_that_is_being_written_hides_nothing_after_it() {
    let rest =
        "\n</state>\n<state id=\"b\"><transition event=\"g\" target=\"«gone»\"/></state></scxml>";
    for typed in [
        "<transition event=\"e\"",
        "<transition event=\"e\" target=\"b",
        "<transition event=",
        "<transition ",
        "<tran",
        "<",
        "<!-- note",
    ] {
        let (xml, marks) = unmark(&format!("<scxml NS><state id=\"a\">\n{typed}{rest}"));
        let found = diagnose(&xml, &XmlOptions::default());
        let unknown: Vec<_> = found
            .errors
            .iter()
            .filter(|e| matches!(e.item, ScxmlError::UnknownTarget { .. }))
            .map(|e| (e.span.offset, xml[e.span.range()].to_string()))
            .collect();
        assert_eq!(unknown, marks, "{typed}: {:#?}", found.errors);
        assert_eq!(found.errors.len(), 2, "{typed}: {:#?}", found.errors);
        assert_eq!(found.errors[0].span.line, 2, "{typed}: {:#?}", found.errors);
    }
}

#[test]
fn what_a_lost_part_may_hold_is_not_reported_missing() {
    // The state `b` is inside an element that is not read there.
    let found = finds(
        &["UnexpectedElement"],
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"b\"/></state><datamodel>«<assign location=\"x\">»<state id=\"b\"/></assign></datamodel></scxml>",
    );
    assert!(!found.complete);
    // An attribute after a fault of the syntax is not read.
    let found = finds(
        &["Xml"],
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"b\"/></state><state «name» id=\"b\"/></scxml>",
    );
    assert!(!found.complete);
}

#[test]
fn a_limit_ends_the_reading_and_keeps_the_findings_before_it() {
    use scxml::sanitize::InputLimits;
    let options = XmlOptions::untrusted(InputLimits::default().with_max_states(2));
    let (xml, marks) = unmark(
        "<scxml NS><state id=\"a\" «x»=\"1\"/><state id=\"b\"/>«<state id=\"c\"/>»<state y=\"1\"/></scxml>",
    );
    let found = diagnose(&xml, &options);
    assert_eq!(placed(&xml, &found), marks);
    assert!(matches!(
        found.errors[1].item,
        ScxmlError::LimitExceeded { .. }
    ));
    assert!(!found.complete);
    assert_eq!(found.chart, None);
}

/// Every document the strict reader refuses is diagnosed with that refusal
/// first in the document or beside others, at the same range; one it reads
/// is diagnosed as read. The documents are the examples with one edit each.
#[test]
fn the_refusal_of_the_strict_reader_is_among_the_findings() {
    use std::panic::catch_unwind;
    let mut state = 0x9E37_79B9_7F4A_7C15_u64;
    let mut random = move |below: usize| {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        (state % below.max(1) as u64) as usize
    };
    let pieces = [
        "<",
        ">",
        "\"",
        "/",
        "&",
        "</state>",
        "<state>",
        "<transition>",
        "</",
        "]]>",
        "<!--",
        "-->",
        "<![CDATA[",
        "<?xml?>",
        "=",
        " ",
        "x",
        "<onentry>",
        "<initial>",
        "é",
        "\n",
        "<!DOCTYPE a>",
        "<send>",
        "</scxml>",
        "<scxml>",
        "<if cond=\"c\">",
        "&nope;",
        "<datamodel>",
        "<history id=\"h\">",
        " id=\"2\"",
        "xmlns:p=\"\"",
        "<p:q>",
    ];
    let mut documents = Vec::new();
    for entry in std::fs::read_dir("examples").expect("the examples") {
        let path = entry.expect("an entry").path();
        if path.extension().is_some_and(|e| e == "scxml") {
            documents.push(std::fs::read_to_string(&path).expect("a text"));
        }
    }
    let (mut refused, mut read) = (0, 0);
    for round in 0..4_000 {
        let source = &documents[round % documents.len()];
        let mut at = random(source.len());
        while !source.is_char_boundary(at) {
            at -= 1;
        }
        let mut to = (at + random(12)).min(source.len());
        while !source.is_char_boundary(to) {
            to += 1;
        }
        let xml = match random(3) {
            0 => format!("{}{}", &source[..at], &source[to..]),
            1 => format!(
                "{}{}{}",
                &source[..at],
                pieces[random(pieces.len())],
                &source[at..]
            ),
            _ => format!(
                "{}{}{}",
                &source[..at],
                pieces[random(pieces.len())],
                &source[to..]
            ),
        };
        let options = XmlOptions::default();
        let found = catch_unwind(|| diagnose(&xml, &options))
            .unwrap_or_else(|_| panic!("diagnose panics on {xml}"));
        for span in found
            .errors
            .iter()
            .map(|e| e.span)
            .chain(found.warnings.iter().map(|w| w.span))
        {
            assert!(xml.get(span.range()).is_some(), "{span:?} in {xml}");
        }
        match scxml::parse_xml_located(&xml, &options) {
            Ok(parsed) => {
                read += 1;
                assert!(found.complete);
                assert_eq!(found.chart, Some(parsed.chart));
                assert_eq!(found.spans, parsed.spans);
            }
            Err(refusal) => {
                refused += 1;
                assert!(
                    found.errors.contains(&refusal),
                    "{refusal:#?} is not among {:#?} in {xml}",
                    found.errors
                );
            }
        }
    }
    assert!(
        refused > 1_000 && read > 500,
        "{refused} refused, {read} read"
    );
}

/// A tag that is not well-formed is refused for that before what it says is
/// read, so the attributes after the fault change nothing in the refusal.
#[test]
fn the_first_finding_is_the_refusal_of_the_strict_reader() {
    use scxml::sanitize::InputLimits;
    let limits = InputLimits::default().with_max_attribute_bytes(300);
    let long = "x".repeat(301);
    let id = "x".repeat(257);
    for marked in [
        "<scxml «x» p:q=\"1\"/>",
        "<scxml «x» xmlns:p=\"\"/>",
        "<scxml NS a=\"1\" «a=\"2\"» b=\"&n;\"/>",
        "<scxml p:q=\"1\" «x»/>",
        // The prefix is bound after the fault.
        "<p:scxml «x» xmlns:p=\"http://www.w3.org/2005/07/scxml\"/>",
        "<scxml p:q=\"1\" «x» xmlns:p=\"u\"/>",
        // A limit ends the reading, and is not reached before the fault.
        &format!("<scxml «x» name=\"{long}\"/>"),
        &format!("<scxml NS><state «x» id=\"{id}\"/></scxml>"),
    ] {
        let (xml, marks) = unmark(marked);
        for options in [XmlOptions::default(), XmlOptions::untrusted(limits.clone())] {
            let found = diagnose(&xml, &options);
            let refusal = scxml::parse_xml_located(&xml, &options).expect_err("it is refused");
            assert_eq!(found.errors[0], *refusal, "{xml}: {:#?}", found.errors);
            let at = (refusal.span.offset, xml[refusal.span.range()].to_string());
            assert_eq!([at], marks[..], "{xml}");
        }
    }
}

/// Past markup without an end the reader goes on at the next line, so a state
/// on the rest of the line may be the one an id names.
#[test]
fn a_state_after_markup_without_an_end_is_not_said_to_be_missing() {
    let options = XmlOptions::default();
    let unknown = |xml: &str| {
        let found = diagnose(xml, &options);
        assert!(!found.complete, "{xml}");
        let of_b =
            |e: &scxml::Located<ScxmlError>| e.item == ScxmlError::InvalidInitial("b".into());
        found.errors.iter().any(of_b)
    };
    for open in ["<state id=\"a>", "<!-- ", "<![CDATA["] {
        let line = |line: &str| format!("<scxml {NS} initial=\"b\">\n{open}{line}\n</scxml>");
        assert!(!unknown(&line("<state id=\"b\"/>")), "{open}");
        // A state cut short has an id that is not read either.
        assert_eq!(unknown(&line("")), !open.starts_with("<state"), "{open}");
    }
}

/// Each document has one fault and names a state that stands in it, where the
/// fault keeps the reader from it.
#[test]
fn a_fault_that_hides_a_state_does_not_make_it_missing() {
    let options = XmlOptions::default();
    for body in [
        // The stray quote pairs the others another way, up to a `>`.
        "<state id=\"a\" \"x=\"1\"/><state id=\"b\"/>\"/>",
        // The content of an element without its end tag goes on up to the end
        // of the one around it.
        "<datamodel><data id=\"d\">x<state id=\"b\"/></datamodel>",
        "<state id=\"a\"><onentry><assign location=\"x\"><state id=\"b\"/></state>",
        // An end tag with a stray quote goes on up to a `>` in a value.
        "<state id=\"a\"></\"state><state id=\"b\"><onentry><log expr=\"1 > 0\"/></onentry></state>",
        // The state is in another one after the end.
        "<state id=\"a\"/></scxml><state id=\"c\"><state id=\"b\"/></state>",
        // The list is kept as written for its last word.
        "<state id=\"b\"/><state id=\"a\"><transition event=\"e\" target=\"&#98; &97;\"/></state>",
    ] {
        let end = if body.contains("</scxml>") {
            ""
        } else {
            "</scxml>"
        };
        let xml = format!("<scxml {NS} initial=\"b\">{body}{end}");
        let found = diagnose(&xml, &options);
        let refused = |e: &scxml::Located<ScxmlError>| matches!(e.item, ScxmlError::Xml(_));
        assert!(refused(&found.errors[0]), "{xml}");
        for error in &found.errors {
            let unknown = matches!(
                error.item,
                ScxmlError::InvalidInitial(_) | ScxmlError::UnknownTarget { .. }
            );
            assert!(!unknown, "{xml}: {error:?}");
        }
    }
}

/// The end tag of a foreign element is missing, so what follows it is read as
/// its content. A rule about what the chart lacks has no ground then.
#[test]
fn what_an_unclosed_foreign_element_holds_is_not_said_to_be_missing() {
    let options = XmlOptions::default();
    for body in [
        "<x><state id=\"b\"/>",
        "<state id=\"a\"><transition event=\"e\" target=\"b\"/><x><state id=\"b\"/></state>",
        "<state id=\"b\"><transitionx></transition><transition event=\"e\" target=\"b\"/></state><state id=\"c\"/>",
        "<state id=\"b\"><onentry><x></onentry><transition event=\"e\" target=\"c\"/></state><y><state id=\"c\"/>",
    ] {
        for end in ["</scxml>", ""] {
            let xml = format!("<scxml {NS} initial=\"b\">{body}{end}");
            let found = diagnose(&xml, &options);
            assert!(!found.complete, "{xml}");
            let read = |e: &scxml::Located<ScxmlError>| matches!(e.item, ScxmlError::Xml(_));
            assert!(found.errors.iter().all(read), "{xml}: {:#?}", found.errors);
        }
    }
    // One that is closed is skipped with what it holds.
    let xml = format!("<scxml {NS} initial=\"b\"><x><state id=\"b\"/></x></scxml>");
    let found = diagnose(&xml, &options);
    assert!(found.complete);
    assert_eq!(found.errors[0].item, ScxmlError::InvalidInitial("b".into()));
}

/// The strict reader counts every element among actions before it asks whether
/// it is one, so a limit comes first there, and so it does here.
#[test]
fn a_limit_on_actions_comes_before_the_refusal_of_what_is_no_action() {
    use scxml::sanitize::InputLimits;
    let deep = format!(
        "<scxml NS><state id=\"a\"><onentry>{}<state id=\"b\"/>",
        "<if cond=\"c\">".repeat(33)
    );
    let one = "<scxml NS><state id=\"a\"><onentry><log/><datamodel/></onentry></state></scxml>";
    for (xml, actions) in [(deep.as_str(), 100), (one, 1)] {
        let xml = xml.replace("NS", NS);
        let limits = InputLimits::default().with_max_actions(actions);
        let options = XmlOptions::untrusted(limits);
        let refusal = scxml::parse_xml_located(&xml, &options).expect_err("it is refused");
        assert!(matches!(refusal.item, ScxmlError::LimitExceeded { .. }));
        assert_eq!(diagnose(&xml, &options).errors, [*refusal], "{xml}");
    }
}

#[test]
fn a_byte_order_mark_moves_every_range_and_changes_no_finding() {
    let options = XmlOptions::default();
    for marked in [
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"a\"/></state></scxml>",
        "<?xml version=\"1.0\"?>\n<scxml NS><state id=\"é\" x=\"1\"><datamodel><data id=\"d\">123456</data></datamodel><transition event=\"e\" target=\"b\"/></state></scxml>",
        "<scxml NS><state id=\"a\"><transition event=\"e\"\n</state><state id=\"a\"/></scxml>",
        "<scxml NS><state id=\"a\">]]></state></state></scxml>",
        "<scxml NS><state id=\"a\"></scxml>",
        "<scx",
    ] {
        let xml = marked.replace("NS", NS);
        let bare = diagnose(&xml, &options);
        let marked = format!("\u{feff}{xml}");
        let found = diagnose(&marked, &options);
        assert_eq!(found.chart, bare.chart, "{xml}");
        let moved: Vec<_> = placed(&xml, &bare)
            .into_iter()
            .map(|(at, text)| (at + '\u{feff}'.len_utf8(), text))
            .collect();
        assert_eq!(placed(&marked, &found), moved, "{:#?}", found.errors);
        match scxml::parse_xml_located(&marked, &options) {
            Ok(parsed) => assert_eq!(parsed.spans, found.spans),
            Err(refusal) => assert!(found.errors.contains(&refusal), "{refusal:#?}"),
        }
    }
}

#[test]
fn an_id_over_its_bound_ends_the_reading_under_limits() {
    use scxml::sanitize::{InputLimits, parse_untrusted};
    let options = XmlOptions::untrusted(InputLimits::default());
    // `written` is how the state writes its id, which its targets name.
    let document = |written: &str, id: &str| {
        let transitions: String = (0..100)
            .map(|i| format!("<transition event=\"a{i} b{i}\" target=\"{id}\"/>"))
            .collect();
        format!("<scxml {NS}><state id=\"{written}\">{transitions}</state></scxml>")
    };

    let long = "a".repeat(257);
    let xml = document(&long, &long);
    let found = diagnose(&xml, &options);
    assert!(!found.complete);
    assert_eq!(found.warnings, []);
    let [error] = found.errors.as_slice() else {
        panic!("{:?}", found.errors)
    };
    assert_eq!(xml[error.span.range()], long);
    // It is the refusal `check` has for the id.
    let refused = parse_untrusted(&xml, &InputLimits::default());
    assert_eq!(refused.as_ref(), Err(&error.item));
    let unbounded = parse_xml_with(&xml, &XmlOptions::default()).expect("no limit is set");
    assert_eq!(
        scxml::sanitize::check(&unbounded.chart, &InputLimits::default()),
        Err(error.item.clone())
    );

    // References to characters count as the characters they are.
    let xml = document(&"&#97;".repeat(256), &"a".repeat(256));
    assert_eq!(diagnose(&xml, &options).warnings.len(), 100);
}

#[test]
fn an_initial_is_not_refused_while_its_child_is_being_written() {
    for typed in ["<", "<sta", "<state id=\"a"] {
        let xml = format!("<scxml {NS}><state id=\"p\" initial=\"a\">\n{typed}\n</state></scxml>");
        let found = diagnose(&xml, &XmlOptions::default());
        assert!(!found.complete, "{typed}");
        let refused =
            |e: &scxml::Located<ScxmlError>| matches!(e.item, ScxmlError::InitialNotAllowed(_));
        assert!(
            !found.errors.iter().any(refused),
            "{typed}: {:#?}",
            found.errors
        );
    }
    finds(
        &["InitialNotAllowed"],
        "<scxml NS><state id=\"p\" initial=\"«a»\"><transition event=\"e\" target=\"p\"/></state></scxml>",
    );
}

/// A comment is refused at its first `--`, wherever a single hyphen stands
/// before it and however many bytes its characters take.
#[test]
fn a_double_hyphen_in_a_comment_is_refused_where_it_stands() {
    for marked in [
        "<scxml NS><!-- a«-- b -->»<final id=\"a\"/></scxml>",
        "<scxml NS><!-- a-b c«-- d -->»<final id=\"a\"/></scxml>",
        "<scxml NS><!--éééé-1«--x -->»<final id=\"a\"/></scxml>",
        "<scxml NS><!-- -1 é- «--->»<final id=\"a\"/></scxml>",
    ] {
        finds(&["Xml"], marked);
    }
}

/// A value one of whose references names nothing is kept as it is written,
/// so its words are those between the white space written there.
#[test]
fn the_words_of_a_value_that_is_kept_as_written_have_their_own_ranges() {
    for (value, words) in [
        ("a & b; c", &["a", "&", "b;", "c"][..]),
        ("a&#32;b &n; c", &["a&#32;b", "&n;", "c"]),
        ("a&#32;b & c", &["a&#32;b", "&", "c"]),
    ] {
        let xml = format!(
            "<scxml {NS}><state id=\"s\"><transition event=\"{value}\" target=\"{value}\"/></state></scxml>"
        );
        let found = diagnose(&xml, &XmlOptions::default());
        let references = found.spans.references();
        let targets: Vec<_> = references.map(|r| (r.id, &xml[r.span.range()])).collect();
        let events = found.spans.event_descriptors();
        let events: Vec<_> = events.map(|(id, span)| (id, &xml[span.range()])).collect();
        let expected: Vec<_> = words.iter().map(|word| (*word, *word)).collect();
        assert_eq!(targets, expected);
        assert_eq!(events, expected);
    }
}

/// The value of a repeated attribute is left out whole: a word in it is no
/// attribute.
#[test]
fn nothing_is_read_inside_the_value_of_a_repeated_attribute() {
    for value in ["x == 'y'", "f(x, y='1')", "a target='nowhere' b", "a b"] {
        finds(
            &["Xml", "UnknownTarget"],
            &format!(
                "<scxml NS><state id=\"a\"><transition event=\"e\" cond=\"c\" «cond=\"{value}\"» target=\"«gone»\"/></state></scxml>"
            ),
        );
    }
}

/// A tag cut off right behind an attribute has no `>`: what is wrong in the
/// attribute is found where it is.
#[test]
fn the_last_attribute_of_a_tag_without_its_end_has_its_own_range() {
    let long = "a".repeat(257);
    let limits = scxml::sanitize::InputLimits::default();
    let options = XmlOptions::default().with_limits(limits);
    for (before, wrong) in [
        ("<final id=\"", long.as_str()),
        ("<final id=\"", "a b"),
        ("<final id=\"", "é:é"),
        ("<state id=\"a\"><transition target=\"", "b"),
        ("<state id=\"a\"><transition delay=\"", "soon"),
        ("<state id=\"a\"><onentry><cancel sendid=\"", "é:é"),
        ("<datamodel><data id=\"", "é:é"),
    ] {
        let cut = format!("<scxml {NS}>{before}{wrong}\"");
        let errors = diagnose(&cut, &options).errors;
        let texts: Vec<_> = errors
            .iter()
            .filter(|e| !matches!(e.item, ScxmlError::Xml(_)))
            .map(|e| &cut[e.span.range()])
            .collect();
        assert_eq!(texts, [wrong], "{before}: {errors:?}");
    }
}

/// A comment that is begun and not closed runs on to the end of the next
/// one: the state it swallows stands in the document and is not missing.
#[test]
fn a_state_inside_a_refused_comment_is_not_said_to_be_missing() {
    for cut in [
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"b\"/></state><!-- c <state id=\"b\"><!-- d --></state></scxml>",
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"b\"<!-- c /></state><state id=\"b\"><!-- d --></state></scxml>",
    ] {
        let (xml, _) = unmark(cut);
        let found = diagnose(&xml, &XmlOptions::default());
        assert!(!found.errors.is_empty());
        let missing = |e: &ScxmlError| matches!(e, ScxmlError::UnknownTarget { .. });
        assert!(!found.errors.iter().any(|e| missing(&e.item)), "{found:#?}");
    }
}
