//! Where a finding stands in the source: every refusal of the XML reader,
//! every finding of validation and every warning has a range, its start and
//! its end.
//!
//! A document is written with the range it expects between `«` and `»`; the
//! two marks are taken out before the document is read.

use scxml::sanitize::{InputLimits, check};
use scxml::validate::warnings;
use scxml::{
    Depth, Position, Span, StateId, TransitionId, Warning, XmlOptions, parse_xml_located,
    parse_xml_with, validate_all, validate_report_for_input,
};

const NS: &str = "xmlns=\"http://www.w3.org/2005/07/scxml\"";

/// The document without its marks, and the byte range between them.
fn unmark(marked: &str) -> (String, std::ops::Range<usize>) {
    let marked = marked.replace("NS", NS);
    let start = marked.find('«').expect("the document marks a start");
    let end = marked.find('»').expect("the document marks an end") - '«'.len_utf8();
    (marked.replace(['«', '»'], ""), start..end)
}

/// The line and column of `offset`, counted from the text.
fn counted(text: &str, offset: usize) -> Position {
    let before = &text[..offset];
    Position {
        offset,
        line: 1 + before.matches('\n').count(),
        column: 1 + before.rsplit('\n').next().unwrap_or("").chars().count(),
    }
}

/// `span` covers `range` of `text`, and its lines and columns are those
/// counted from the text.
#[track_caller]
fn assert_covers(text: &str, span: Span, range: std::ops::Range<usize>) {
    assert_eq!(
        text.get(span.range()),
        text.get(range.clone()),
        "at {:?}, expected {range:?} in {text}",
        span.range()
    );
    assert_eq!(span.range(), range, "{text}");
    assert_eq!(span.start(), counted(text, range.start));
    assert_eq!(span.end, counted(text, range.end));
}

/// The error of validation named `kind` in a document that reads covers the
/// marked range.
#[track_caller]
fn finding(kind: &str, marked: &str) {
    let (xml, range) = unmark(marked);
    let parsed = parse_xml_with(&xml, &XmlOptions::default()).expect("the document reads");
    let errors = validate_all(&parsed.chart);
    let error = errors
        .iter()
        .find(|error| format!("{error:?}").starts_with(kind))
        .unwrap_or_else(|| panic!("no {kind} among {errors:?}"));
    let span = parsed
        .spans
        .span_of(error)
        .expect("the finding has a range");
    assert_covers(&xml, span, range);
}

#[test]
fn a_target_finding_covers_the_target() {
    finding(
        "UnknownTarget",
        "<scxml NS initial=\"a\">\n  <state id=\"a\">\n    <transition event=\"é𝄞\" target=\"b «nowhere»\"/>\n  </state>\n  <state id=\"b\"/>\n</scxml>",
    );
    finding(
        "IllegalTargetSet",
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"b «c»\"/></state><final id=\"b\"/><final id=\"c\"/></scxml>",
    );
    finding(
        "InternalTargetNotDescendant",
        "<scxml NS><state id=\"a\"><transition type=\"internal\" event=\"e\" target=\"«b»\"/></state><final id=\"b\"/></scxml>",
    );
}

#[test]
fn a_target_written_with_references_is_covered_as_written() {
    finding(
        "UnknownTarget",
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"a&#32;«n&#111;»&#x9;a\"/></state></scxml>",
    );
}

#[test]
fn a_transition_finding_covers_the_attribute_at_fault() {
    finding(
        "EmptyEventDescriptor",
        "<scxml NS><state id=\"a\"><transition event=\"«x .»\" target=\"a\"/></state></scxml>",
    );
    // An empty value has no text to cover, so the attribute is.
    finding(
        "EmptyEventDescriptor",
        "<scxml NS><state id=\"a\"><transition «event=\"\"» target=\"a\"/></state></scxml>",
    );
    finding(
        "InvalidDelay",
        "<scxml NS><state id=\"a\"><transition event=\"e\" delay=\"«soon»\" target=\"a\"/></state></scxml>",
    );
    finding(
        "ConflictingTransitions",
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"a\"/><transition event=\"«e»\" target=\"a\"/></state></scxml>",
    );
    finding(
        "ConflictingTransitions",
        "<scxml NS><state id=\"a\"><transition target=\"b\"/>«<transition target=\"b\">»<log/></transition></state><final id=\"b\"/></scxml>",
    );
}

#[test]
fn an_action_finding_covers_the_attribute_at_fault() {
    finding(
        "InvalidDelay",
        "<scxml NS><state id=\"a\"><onentry><send event=\"x\" delay=\"PT1S\"/><if cond=\"c\"><send event=\"x\" delay=\"«1 fortnight»\"/></if></onentry><transition event=\"e\" target=\"a\"/></state></scxml>",
    );
    finding(
        "BlankIfCondition",
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"a\"><if cond=\"x\"><elseif cond=\"« »\"/></if></transition></state></scxml>",
    );
    finding(
        "DuplicateId",
        "<scxml NS><state id=\"a\"><onentry><send event=\"x\" id=\"s\"/></onentry><transition event=\"e\" target=\"a\"><send event=\"x\" id=\" «s» \"/></transition></state></scxml>",
    );
    finding(
        "DuplicateId",
        "<scxml NS><state id=\"a\"><invoke id=\"i\" src=\"x\"/><invoke id=\"«i»\" src=\"x\"/><transition event=\"e\" target=\"a\"/></state></scxml>",
    );
}

#[test]
fn an_initial_finding_covers_the_id() {
    finding(
        "InvalidInitial",
        "<scxml NS initial=\"«nowhere»\"><final id=\"a\"/></scxml>",
    );
    finding("InvalidInitial(\"\")", "«<scxml NS>»</scxml>");
    finding(
        "IllegalInitialSet",
        "<scxml NS initial=\"a «b»\"><final id=\"a\"/><final id=\"b\"/></scxml>",
    );
    finding(
        "UnknownInitial",
        "<scxml NS><state id=\"p\" initial=\"«nowhere»\"><final id=\"a\"/></state></scxml>",
    );
    finding(
        "UnknownInitial",
        "<scxml NS><state id=\"p\"><initial><transition target=\"«nowhere»\"/></initial><final id=\"a\"/></state></scxml>",
    );
    finding(
        "InitialNotDescendant",
        "<scxml NS><state id=\"p\" initial=\"«q»\"><final id=\"a\"/></state><final id=\"q\"/></scxml>",
    );
}

#[test]
fn a_state_finding_covers_its_start_tag_or_its_id() {
    finding(
        "DuplicateStateId",
        "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"a\"/></state><final id=\"«a»\"/></scxml>",
    );
    finding(
        "Unreachable",
        "<scxml NS><final id=\"a\"/>\n«<state\n  id=\"b\">»<transition event=\"e\" target=\"a\"/></state></scxml>",
    );
    finding("Deadlock", "<scxml NS>«<state id=\"a\"/>»</scxml>");
    finding(
        "FinalInParallel",
        "<scxml NS><parallel id=\"p\">«<final id=\"f\"/>»<state id=\"r\"/></parallel></scxml>",
    );
    finding(
        "FinalHasTransitions",
        "<scxml NS><final id=\"f\">«<transition event=\"e\" target=\"f\"/>»</final></scxml>",
    );
    finding(
        "CompoundNoInitial",
        "<scxml NS>«<state id=\"p\">»<history id=\"h\"/></state></scxml>",
    );
    finding(
        "ParallelWithoutRegion",
        "<scxml NS>«<parallel id=\"p\">»</parallel></scxml>",
    );
    finding(
        "ChildrenNotAllowed",
        "<scxml NS>«<final id=\"f\">»<state id=\"a\"/></final></scxml>",
    );
    finding(
        "ContentNotAllowed",
        "<scxml NS><final id=\"f\">«<invoke src=\"x\">»</invoke></final></scxml>",
    );
    finding(
        "ContentNotAllowed",
        "<scxml NS><state id=\"f\">«<donedata>»<param name=\"p\" expr=\"1\"/></donedata></state></scxml>",
    );
    let (xml, range) = unmark(
        "<scxml NS initial=\"a\"><state id=\"a\" initial=\"b\">«<state id=\"b\"/>»</state></scxml>",
    );
    let parsed = parse_xml_with(&xml, &XmlOptions::default()).expect("the document reads");
    let limits = InputLimits::default().with_max_depth(Depth::new(0).expect("a depth"));
    let error = check(&parsed.chart, &limits).expect_err("the state is too deep");
    assert_covers(&xml, parsed.spans.span_of(&error).expect("a range"), range);
}

#[test]
fn a_history_finding_covers_its_default() {
    let chart = |history: &str| {
        format!(
            "<scxml NS initial=\"p\"><state id=\"p\" initial=\"a\"><history id=\"h\">{history}</history><state id=\"a\"><transition event=\"e\" target=\"h\"/></state></state><final id=\"z\"/></scxml>"
        )
    };
    for (kind, default) in [
        ("HistoryTargetOutsideParent", "<transition target=\"«z»\"/>"),
        (
            "HistorySeveralTransitions",
            "<transition target=\"a\"/>«<transition target=\"a\"/>»",
        ),
        (
            "HistoryTransitionConditional",
            "<transition cond=\"«c»\" target=\"a\"/>",
        ),
        (
            "HistoryTransitionConditional",
            "<transition cond=\"c\" event=\"«e»\" target=\"a\"/>",
        ),
        ("HistoryTransitionWithoutTarget", "«<transition/>»"),
        ("HistoryDefaultCycle", "<transition target=\"«h»\"/>"),
    ] {
        finding(kind, &chart(default));
    }
}

/// The warnings, the reader's and validation's.
#[test]
fn a_warning_covers_what_it_names() {
    let reader = |marked: &str| {
        let (xml, range) = unmark(marked);
        let parsed = parse_xml_with(&xml, &XmlOptions::default()).expect("the document reads");
        assert_eq!(parsed.warnings.len(), 1, "{:?}", parsed.warnings);
        let span = parsed.spans.warning(0).expect("the warning has a range");
        assert_covers(&xml, span, range);
        assert_eq!(parsed.spans.warning(1), None);
    };
    reader("<scxml NS>«<meta>»<x/></meta><final id=\"a\"/></scxml>");
    reader("<scxml NS xmlns:v=\"urn:v\"><final id=\"a\" «v:x=\"1\"»/></scxml>");
    // An attribute of a skipped element goes with the element.
    reader("<scxml NS xmlns:v=\"urn:v\">«<meta v:x=\"1\"/>»<final id=\"a\"/></scxml>");

    let validation = |marked: &str, matches: fn(&Warning) -> bool| {
        let (xml, range) = unmark(marked);
        let parsed = parse_xml_with(&xml, &XmlOptions::default()).expect("the document reads");
        let found = warnings(&parsed.chart);
        let warning = found.iter().find(|w| matches(w)).expect("the warning");
        let span = parsed
            .spans
            .span_of_warning(warning)
            .expect("the warning has a range");
        assert_covers(&xml, span, range);
    };
    validation(
        "<scxml NS><state id=\"a\"><transition event=\"«x y»\" target=\"a\"/></state></scxml>",
        |w| matches!(w, Warning::SeveralEventDescriptors { .. }),
    );
    validation(
        "<scxml NS><state id=\"a\"><transition event=\"x\" target=\"a\"/><transition event=\"«x.y»\" target=\"a\"/></state></scxml>",
        |w| matches!(w, Warning::EventPrefixOverlap { .. }),
    );
    validation(
        "<scxml NS><state id=\"a\"><onentry><raise event=\"r\"/><foreach array=\"x\" item=\"y\">«<raise event=\"r\"/>»</foreach></onentry></state></scxml>",
        |w| matches!(w, Warning::NestedRaise { .. }),
    );
    validation(
        "<scxml NS><state id=\"a\">«<history id=\"h\"/>»<state id=\"b\"/></state></scxml>",
        |w| matches!(w, Warning::HistoryWithoutDefault(_)),
    );
}

/// Tables of the parts of a chart: each element whole, each start tag, each
/// id and each reference to one.
#[test]
fn the_table_gives_the_ids_and_the_references_to_them() {
    let xml = format!(
        "<scxml {NS} initial=\"p\">\n<state id=\" p \" initial=\"a\">\n<history id=\"h\"><transition target=\"a\"/></history>\n<state id=\"a\"><transition event=\"done.state.p e\" target=\"p\"/></state>\n</state></scxml>"
    );
    let parsed = parse_xml_with(&xml, &XmlOptions::default()).expect("the document reads");
    let spans = &parsed.spans;
    let text = |span: Option<Span>| span.and_then(|span| xml.get(span.range()));
    let p = spans.state_id("p").expect("the state is there");
    assert_eq!(
        text(spans.state(p)),
        Some("<state id=\" p \" initial=\"a\">")
    );
    assert_eq!(text(spans.state_name(p)), Some("p"));
    let whole = text(spans.state_element(p)).expect("the element has a range");
    assert!(whole.starts_with("<state id=\" p \"") && whole.ends_with("</state>\n</state>"));
    assert_eq!(spans.state(StateId::new(3)), None);
    let references: Vec<(&str, Option<&str>, Option<u32>)> = spans
        .references()
        .map(|r| (r.id, text(Some(r.span)), r.state.map(|s| s.index() as u32)))
        .collect();
    assert_eq!(
        references,
        [
            ("p", Some("p"), None),
            ("a", Some("a"), Some(0)),
            ("a", Some("a"), Some(1)),
            ("p", Some("p"), Some(2)),
        ]
    );
    let descriptors: Vec<(&str, Option<&str>)> = spans
        .event_descriptors()
        .map(|(event, span)| (event, text(Some(span))))
        .collect();
    assert_eq!(
        descriptors,
        [("done.state.p", Some("done.state.p")), ("e", Some("e"))]
    );
    assert_eq!(
        text(spans.transition(TransitionId::new(0))),
        Some("<transition event=\"done.state.p e\" target=\"p\"/>")
    );
}

/// `SpanTable::state_at` gives the innermost state around a place, at every
/// byte what a search of every state's element gives.
#[test]
fn a_place_is_in_its_innermost_state() {
    let src = "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\"><state id=\"a\"><onentry><log/></onentry><state id=\"b\"/> <state id=\"c\">é</state>x</state>\n<final id=\"d\"/></scxml>";
    let found = scxml::diagnose(src, &scxml::XmlOptions::default());
    let id = |at: &str| {
        let at = src.find(at).expect("the text is there");
        found.spans.state_at(at).map(StateId::index)
    };
    assert_eq!(id("<scxml"), None);
    assert_eq!(id("<state id=\"a\""), Some(0));
    assert_eq!(id("<log"), Some(0));
    assert_eq!(id("id=\"b\""), Some(1));
    assert_eq!(id(" <state id=\"c\""), Some(0));
    assert_eq!(id("é"), Some(2));
    assert_eq!(id("x</state>"), Some(0));
    assert_eq!(id("\n<final"), None);
    assert_eq!(id("<final"), Some(3));
    assert_eq!(id("</scxml>"), None);
    let elements: Vec<_> = (0..4)
        .filter_map(|i| Some(found.spans.state_element(StateId::new(i))?.range()))
        .collect();
    assert_eq!(elements.len(), 4);
    for at in 0..src.len() + 2 {
        let innermost = elements.iter().rposition(|e| e.contains(&at));
        assert_eq!(
            found.spans.state_at(at).map(StateId::index),
            innermost,
            "{at}"
        );
    }
}

/// The strict reader refuses `marked` with the error named `kind`, at the
/// marked range; `parse_xml_with` refuses it with the same error.
#[track_caller]
fn refused_with(options: &XmlOptions, kind: &str, marked: &str) {
    let (xml, range) = unmark(marked);
    let refusal = parse_xml_located(&xml, options).expect_err("the document is refused");
    assert!(
        format!("{:?}", refusal.item).starts_with(kind),
        "{kind} is not {:?}",
        refusal.item
    );
    assert_covers(&xml, refusal.span, range);
    assert_eq!(parse_xml_with(&xml, options), Err(refusal.item));
}

#[track_caller]
fn refused(kind: &str, marked: &str) {
    refused_with(&XmlOptions::default(), kind, marked);
}

#[test]
fn a_refusal_of_markup_covers_the_markup() {
    refused("Xml", "<scxml NS><state id=\"é«\u{1}»\"/></scxml>");
    refused("Xml", "<scxml NS>\n<state id=\"a\">«</scxml>»");
    refused("Xml", "<scxml NS><state id=\"a\" «id=\"b\"»/></scxml>");
    refused("Xml", "<scxml NS><state id=\"a\"«x=\"b\"»/></scxml>");
    refused("Xml", "<scxml NS><state id=\"a«<»b\"/></scxml>");
    refused("Xml", "<scxml NS><state id=\"«a&nope;»\"/></scxml>");
    refused("Xml", "<scxml NS>«&nope;»</scxml>");
    refused("Xml", "<scxml NS>a«]]>»b</scxml>");
    refused("Xml", "<scxml NS>«<p:x/>»</scxml>");
    refused("Xml", "<scxml NS><state id=\"a\" «p:x=\"1\"»/></scxml>");
    refused("Xml", "<scxml NS>«<?XmL x?>»</scxml>");
    refused("Xml", "<scxml NS><final id=\"a\"/></scxml>\n«<x/>»");
    refused("Xml", "<scxml NS><final id=\"a\"/></scxml>\n«text»");
    refused("Xml", "<scxml NS>\n<state id=\"a\">«»");
    refused("Xml", "<scxml NS>\n«<state id=\"a\"»\n</scxml");
    // Two hyphens in a comment, from them to its end.
    refused("Xml", "<scxml NS><!-- é «-- b -->»</scxml>");
    refused("Xml", "\u{feff}<scxml NS><!-- é «-- b -->»</scxml>");
}

/// The tokenizer places the `--` of a comment too early by the text before
/// the last single hyphen, which can be inside a character. The range starts
/// at the `--` whatever stands before it.
#[test]
fn a_refusal_of_a_comment_covers_whole_characters() {
    for before in ["", "a", "ab", "abc"] {
        for after in ["é", "éé", "ééé", "語", "語語", "語é", "🦀", "🦀語é"] {
            let text = format!("<scxml NS><!-- {before}- {after} -- x --></scxml>").replace(
                "NS",
                r#"xmlns="http://www.w3.org/2005/07/scxml" version="1.0""#,
            );
            let options = XmlOptions::default();
            let refusal = parse_xml_located(&text, &options).expect_err("two hyphens");
            assert!(
                text.get(refusal.span.range()).is_some(),
                "{text}: {:?}",
                refusal.span
            );
            let hyphens = text.find("-- x").expect("the two hyphens");
            assert_eq!(refusal.span.offset as usize, hyphens, "{text}");
            assert!(scxml::diagnose(&text, &options).errors.contains(&refusal));
        }
    }
}

#[test]
fn a_typed_refusal_covers_the_element_or_the_attribute() {
    for (kind, marked) in [
        ("UnexpectedElement", "«<chart>»</chart>"),
        (
            "UnexpectedElement",
            "<scxml NS>«<transition\n target=\"a\"/>»</scxml>",
        ),
        (
            "UnexpectedElement",
            "<scxml NS><state id=\"a\"><onentry>«<state>»</state></onentry></state></scxml>",
        ),
        (
            "UnexpectedElement",
            "<scxml NS><state id=\"a\"><onentry><raise event=\"e\">«<log/>»</raise></onentry></state></scxml>",
        ),
        (
            "UnexpectedElement",
            "<scxml NS><state id=\"a\"><onentry><if cond=\"c\"><else/>«<else/>»</if></onentry></state></scxml>",
        ),
        (
            "UnexpectedAttribute",
            "<scxml NS><state id=\"a\" «name»=\"b\"/></scxml>",
        ),
        (
            "UnexpectedAttribute",
            "<scxml NS><state id=\"a\"><onentry><send event=\"e\" «eventexpr»=\"b\"/></onentry></state></scxml>",
        ),
        (
            "UnexpectedAttribute",
            "<scxml NS><state id=\"p\" «initial»=\"a\"><initial><transition target=\"a\"/></initial><state id=\"a\"/></state></scxml>",
        ),
        (
            "UnexpectedAttribute",
            "<scxml NS><state id=\"p\"><initial><transition «event»=\"e\" target=\"a\"/></initial><state id=\"a\"/></state></scxml>",
        ),
        (
            "UnexpectedAttribute",
            "<scxml NS><datamodel><data id=\"d\" «expr»=\"1\">2</data></datamodel></scxml>",
        ),
        (
            "MissingAttribute",
            "<scxml NS><state id=\"a\"><onentry>«<raise/>»</onentry></state></scxml>",
        ),
        (
            "MissingAttribute",
            "<scxml NS><state id=\"p\"><initial>«<transition/>»</initial><state id=\"a\"/></state></scxml>",
        ),
        (
            "MissingElement",
            "<scxml NS><state id=\"p\">«<initial>»</initial><state id=\"a\"/></state></scxml>",
        ),
        (
            "MissingElement",
            "<scxml NS><final id=\"p\">«<donedata>» </donedata></final></scxml>",
        ),
        (
            "InvalidAttribute",
            "<scxml NS><state id=\"«a b»\"/></scxml>",
        ),
        ("InvalidAttribute", "<scxml NS><state «id=\"\"»/></scxml>"),
        (
            "InvalidAttribute",
            "<scxml NS binding=\"«never»\"><state id=\"a\"/></scxml>",
        ),
        (
            "InvalidAttribute",
            "<scxml NS xmlns:g=\"http://gnomes.dev/scxml\"><state id=\"a\"><transition target=\"a\" g:quorum='«0»'/></state></scxml>",
        ),
        (
            "UnsafeIdentifier",
            "<scxml NS><state id=\" «2» \"/></scxml>",
        ),
        (
            "UnsafeIdentifier",
            "<scxml NS initial=\"a &#x32; «-b»\"><state id=\"a\"/></scxml>"
                .replace("&#x32;", "&#32;")
                .as_str(),
        ),
        (
            "UnsafeIdentifier",
            "<scxml NS><state id=\"a\"><transition event=\"e\" target=\"a «b:c»\"/></state></scxml>",
        ),
        (
            "UnsafeIdentifier",
            "<scxml NS><state id=\"a\"><onentry><cancel sendid=\"«2»\"/></onentry></state></scxml>",
        ),
        (
            "DuplicateId",
            "<scxml NS><datamodel><data id=\"d\"/><data id=\" «d»\"/></datamodel></scxml>",
        ),
        ("OrphanHistory", "<scxml NS>«<history id=\"h\"/>»</scxml>"),
        (
            "InitialNotAllowed",
            "<scxml NS><parallel id=\"p\" initial=\"«a»\"><state id=\"a\"/></parallel></scxml>",
        ),
        (
            "InitialNotAllowed",
            "<scxml NS><state id=\"p\" initial=\"«a»\"/></scxml>",
        ),
        (
            "InitialNotAllowed",
            "<scxml NS><state id=\"p\">«<initial>»<transition target=\"p\"/></initial></state></scxml>",
        ),
    ] {
        refused(kind, marked);
    }
    // An attribute of another namespace with the same local name is not it.
    refused(
        "InvalidAttribute",
        "<scxml NS xmlns:v=\"urn:v\" xmlns:g=\"http://gnomes.dev/scxml\"><state id=\"a\"><transition v:quorum=\"9\" g:quorum=\"«0»\" target=\"a\"/></state></scxml>",
    );
}

#[test]
fn a_limit_covers_the_part_that_passes_it() {
    let limits = |change: fn(InputLimits) -> InputLimits| {
        XmlOptions::untrusted(change(InputLimits::default()))
    };
    refused_with(
        &limits(|l| l.with_max_input_bytes(20)),
        "LimitExceeded",
        "«<scxml NS><final id=\"a\"/></scxml>»",
    );
    refused_with(
        &limits(|l| l.with_max_states(1)),
        "LimitExceeded",
        "<scxml NS><state id=\"a\"/>«<state id=\"b\"/>»</scxml>",
    );
    refused_with(
        &limits(|l| l.with_max_attribute_bytes(50)),
        "LimitExceeded",
        &format!("<scxml NS><state id=\"«{}»\"/></scxml>", "a".repeat(51)),
    );
    refused_with(
        &limits(|l| l.with_max_targets_per_transition(1)),
        "LimitExceeded",
        "<scxml NS><state id=\"a\"><transition target=\"«a b»\"/></state></scxml>",
    );
    refused_with(
        &limits(|l| l.with_max_depth(Depth::new(1).expect("a depth"))),
        "DepthLimitExceeded",
        "<scxml NS><state id=\"a\"><state id=\"b\">«<state id=\"c\"/>»</state></state></scxml>",
    );
    refused_with(
        &limits(|l| l),
        "ForbiddenDeclaration",
        "«<!DOCTYPE scxml>»<scxml NS/>",
    );
    refused_with(
        &limits(|l| l),
        "UnexpectedAttribute",
        "<scxml NS xmlns:g=\"http://gnomes.dev/scxml\"><state id=\"a\"><onentry «g:x»=\"1\"/></state></scxml>",
    );
    refused_with(
        &limits(|l| l),
        "UnsafeIdentifier",
        &format!(
            "<scxml NS xmlns:p=\"urn:p\"><state p:x=\"1\" id=\" «{}» \"/></scxml>",
            "a".repeat(257)
        ),
    );
}

#[test]
fn a_report_ends_a_typed_refusal_with_its_line_and_column() {
    let xml = format!("<scxml {NS}>\n  <state id=\"a\" colour=\"red\"/>\n</scxml>");
    let report = validate_report_for_input(&xml, &XmlOptions::default());
    let [error] = report.errors.as_slice() else {
        panic!("{:?}", report.errors)
    };
    assert!(error.ends_with(" (line 2, column 17)"), "{error}");
}
