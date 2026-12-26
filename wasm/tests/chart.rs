//! The class's native methods: what each constructor reads and refuses, and
//! what each method returns or refuses, by kind.

use std::time::{Duration, Instant};

use scxml::{ResolvedChart, ScxmlError, Statechart};
use scxml_wasm::kinds::error_kind;
use scxml_wasm::{Chart, Failure};

/// A small valid chart.
const SIMPLE_XML: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
    <state id="a"><transition event="go" target="b"/></state>
    <final id="b"/>
</scxml>"#;

/// The chart of `SIMPLE_XML` as chart JSON.
const SIMPLE_JSON: &str = r#"{"initial":["a"],"states":[
    {"id":"a","kind":"atomic","transitions":[{"event":"go","targets":["b"]}]},
    {"id":"b","kind":"final"}]}"#;

/// The chart of `SIMPLE_XML` as an XState machine.
#[cfg(feature = "xstate")]
const SIMPLE_XSTATE: &str =
    r#"{"id":"m","initial":"a","states":{"a":{"on":{"go":"b"}},"b":{"type":"final"}}}"#;

/// A draft: the state `orphan` is unreachable, and the event label holds
/// spaces.
const DRAFT_XML: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="draft">
    <state id="draft"><transition event="Submit for review" target="done"/></state>
    <state id="orphan"><transition event="Submit for review" target="done"/></state>
    <final id="done"/>
</scxml>"#;

/// The example charts, by file name.
const EXAMPLES: [(&str, &str); 6] = [
    (
        "document_lifecycle.scxml",
        include_str!("../../examples/document_lifecycle.scxml"),
    ),
    (
        "history_modes.scxml",
        include_str!("../../examples/history_modes.scxml"),
    ),
    (
        "new_product_approval.scxml",
        include_str!("../../examples/new_product_approval.scxml"),
    ),
    (
        "onboarding_approval.scxml",
        include_str!("../../examples/onboarding_approval.scxml"),
    ),
    (
        "parallel_checks.scxml",
        include_str!("../../examples/parallel_checks.scxml"),
    ),
    (
        "settlement.scxml",
        include_str!("../../examples/settlement.scxml"),
    ),
];

fn read_xml(xml: &str) -> Chart {
    Chart::from_xml(xml, None).unwrap_or_else(|e| panic!("fromXml refused: {e}"))
}

fn read_json(json: &str) -> Chart {
    Chart::from_json(json, None).unwrap_or_else(|e| panic!("fromJson refused: {e}"))
}

/// The refusal of a call that must refuse.
fn refusal<T>(what: &str, result: Result<T, Failure>) -> Failure {
    match result {
        Ok(_) => panic!("{what} accepted the input"),
        Err(failure) => failure,
    }
}

/// The kind of a call's refusal.
fn kind<T>(what: &str, result: Result<T, Failure>) -> &'static str {
    refusal(what, result).kind
}

/// A chart JSON text of `states`, entered at `initial`.
fn chart_json(initial: &str, states: &str) -> String {
    format!(r#"{{"initial":["{initial}"],"states":[{states}]}}"#)
}

fn atomic(id: &str) -> String {
    format!(r#"{{"id":"{id}","kind":"atomic"}}"#)
}

/// `levels` nested states as XML, `s0` outermost.
fn nested_xml(levels: usize) -> String {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0">"#,
    );
    for level in 0..levels {
        xml.push_str(&format!(r#"<state id="s{level}">"#));
    }
    for _ in 0..levels {
        xml.push_str("</state>");
    }
    xml.push_str("</scxml>");
    xml
}

/// `text` padded with spaces to `len` bytes.
fn padded(text: &str, len: usize) -> String {
    let mut out = String::with_capacity(len);
    out.push_str(text);
    out.push_str(&" ".repeat(len - text.len()));
    out
}

/// A payload as a JSON value.
fn json_value<T: serde::Serialize>(value: &T) -> serde_json::Value {
    serde_json::to_value(value).expect("the payload serializes")
}

// ── Constructors, limits, warnings and errors ────────────────────────────────

#[test]
fn the_constructors_refuse_a_document_over_the_byte_bound_by_kind() {
    let limit = 1_048_576;
    let over = padded(SIMPLE_XML, limit + 1);
    let failure = refusal("fromXml", Chart::from_xml(&over, None));
    assert_eq!(failure.kind, "LimitExceeded");
    assert_eq!(
        failure,
        Failure::from(ScxmlError::LimitExceeded {
            what: scxml::Limit::InputBytes,
            limit,
            actual: limit + 1
        })
    );
    assert!(Chart::from_xml(&padded(SIMPLE_XML, limit), None).is_ok());

    let small = Some(r#"{"maxInputBytes":100}"#);
    assert_eq!(
        kind("fromXml", Chart::from_xml(SIMPLE_XML, small)),
        "LimitExceeded"
    );
    let json_over = padded(SIMPLE_JSON, 1601);
    assert_eq!(
        kind("fromJson", Chart::from_json(&json_over, small)),
        "LimitExceeded"
    );
    #[cfg(feature = "xstate")]
    {
        let xstate_over = padded(SIMPLE_XSTATE, 1601);
        assert_eq!(
            kind("fromXstate", Chart::from_xstate(&xstate_over, small)),
            "LimitExceeded"
        );
    }
}

#[test]
fn a_json_document_is_bounded_at_sixteen_times_the_xml_bound() {
    let bound = 16 * 1_048_576;
    assert!(Chart::from_json(&padded(SIMPLE_JSON, bound), None).is_ok());
    let failure = refusal(
        "fromJson",
        Chart::from_json(&padded(SIMPLE_JSON, bound + 1), None),
    );
    assert_eq!(
        failure,
        Failure::from(ScxmlError::LimitExceeded {
            what: scxml::Limit::InputBytes,
            limit: bound,
            actual: bound + 1
        })
    );
    // Sixteen times the caller's XML bound, unless the caller names its own.
    let small = Some(r#"{"maxInputBytes":100}"#);
    assert!(Chart::from_json(&padded(SIMPLE_JSON, 1600), small).is_ok());
    assert_eq!(
        kind(
            "fromJson",
            Chart::from_json(&padded(SIMPLE_JSON, 1601), small)
        ),
        "LimitExceeded"
    );
    let own = Some(r#"{"maxInputBytes":100,"maxJsonBytes":2000}"#);
    assert!(Chart::from_json(&padded(SIMPLE_JSON, 2000), own).is_ok());
    assert_eq!(
        kind(
            "fromJson",
            Chart::from_json(&padded(SIMPLE_JSON, 2001), own)
        ),
        "LimitExceeded"
    );
}

#[test]
fn the_constructors_refuse_a_chart_over_the_count_limits_by_kind() {
    let two_states = Some(r#"{"maxStates":1}"#);
    assert_eq!(
        kind("fromXml", Chart::from_xml(SIMPLE_XML, two_states)),
        "LimitExceeded"
    );
    assert_eq!(
        kind("fromJson", Chart::from_json(SIMPLE_JSON, two_states)),
        "LimitExceeded"
    );
    let no_transition = Some(r#"{"maxTransitions":0}"#);
    assert_eq!(
        kind("fromXml", Chart::from_xml(SIMPLE_XML, no_transition)),
        "LimitExceeded"
    );
    assert_eq!(
        kind("fromJson", Chart::from_json(SIMPLE_JSON, no_transition)),
        "LimitExceeded"
    );
    // One state more than the default limit allows.
    let states: Vec<String> = (0..10_001).map(|i| atomic(&format!("s{i}"))).collect();
    let wide = chart_json("s0", &states.join(","));
    assert_eq!(
        kind("fromJson", Chart::from_json(&wide, None)),
        "LimitExceeded"
    );
    #[cfg(feature = "xstate")]
    assert_eq!(
        kind("fromXstate", Chart::from_xstate(SIMPLE_XSTATE, two_states)),
        "LimitExceeded"
    );
}

#[test]
fn the_constructors_refuse_unsafe_text_by_kind() {
    // A control character in a guard, an identifier position.
    let guard = r#"{"initial":["a"],"states":[
        {"id":"a","kind":"atomic","transitions":[{"event":"go","guard":"ok\u0001","targets":["b"]}]},
        {"id":"b","kind":"final"}]}"#;
    assert_eq!(
        kind("fromJson", Chart::from_json(guard, None)),
        "UnsafeIdentifier"
    );
    // A control character in a log label, free text.
    let label = r#"{"initial":["a"],"states":[
        {"id":"a","kind":"atomic","on_entry":[{"kind":{"type":"log","label":"x\u0001"}}]}]}"#;
    assert_eq!(
        kind("fromJson", Chart::from_json(label, None)),
        "UnsafeText"
    );
    #[cfg(feature = "xstate")]
    {
        let machine = r#"{"id":"m","initial":"a","states":{"a":{"on":{"go":{"target":"b","guard":"ok\u0001"}}},"b":{"type":"final"}}}"#;
        let failure = refusal("fromXstate", Chart::from_xstate(machine, None));
        assert!(
            matches!(
                failure.kind,
                "UnsafeIdentifier" | "XStateMismatch" | "InvalidValue"
            ),
            "{failure}"
        );
    }
}

#[test]
fn the_constructors_take_the_callers_limits() {
    let deep = nested_xml(4);
    assert!(Chart::from_xml(&deep, None).is_ok());
    let shallow = Some(r#"{"maxDepth":2}"#);
    assert_eq!(
        kind("fromXml", Chart::from_xml(&deep, shallow)),
        "DepthLimitExceeded"
    );
    let json = read_xml(&deep).to_json().expect("the chart writes");
    assert!(Chart::from_json(&json, None).is_ok());
    assert_eq!(
        kind("fromJson", Chart::from_json(&json, shallow)),
        "DepthLimitExceeded"
    );

    // Deeper than the default of 20, within a limit of 30.
    let deeper = nested_xml(26);
    assert_eq!(
        kind("fromXml", Chart::from_xml(&deeper, None)),
        "DepthLimitExceeded"
    );
    let wide = Some(r#"{"maxDepth":30}"#);
    let chart = Chart::from_xml(&deeper, wide).unwrap_or_else(|e| panic!("{e}"));
    assert!(chart.resolve().is_ok());

    let history = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
        <state id="p">
            <history id="h"><transition target="g"/></history>
            <history id="g"><transition target="a"/></history>
            <state id="a"><transition event="go" target="h"/></state>
        </state>
    </scxml>"#;
    let read = Chart::from_xml(history, None).unwrap_or_else(|e| panic!("{e}"));
    let json = read.to_json().unwrap_or_else(|e| panic!("{e}"));
    let few = Some(r#"{"maxHistorySteps":1}"#);
    for (entry, refused) in [
        ("fromXml", Chart::from_xml(history, few)),
        ("fromJson", Chart::from_json(&json, few)),
    ] {
        assert_eq!(kind(entry, refused), "LimitExceeded");
    }
    let errors = Chart::validate_xml(history, few).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].kind, "LimitExceeded");

    let tight = Some(r#"{"maxAttributeBytes":1}"#);
    assert_eq!(
        kind("fromXml", Chart::from_xml(SIMPLE_XML, tight)),
        "LimitExceeded"
    );
}

/// `levels` nested states as an XState machine, `s0` outermost.
#[cfg(feature = "xstate")]
fn nested_xstate(levels: usize) -> String {
    let mut json = String::from(r#"{"id":"m","initial":"s0","states":{"s0":{"#);
    for level in 1..levels {
        json.push_str(&format!(r#""initial":"s{level}","states":{{"s{level}":{{"#));
    }
    for _ in 1..levels {
        json.push_str("}}");
    }
    json.push_str("}}}");
    json
}

#[test]
fn every_constructor_reads_under_the_callers_depth_past_sixty_four() {
    // A state at depth 100, under a limit of 128 and of 99.
    let levels = 101;
    let wide = Some(r#"{"maxDepth":128}"#);
    let narrow = Some(r#"{"maxDepth":99}"#);
    let xml = nested_xml(levels);
    let chart = Chart::from_xml(&xml, wide).unwrap_or_else(|e| panic!("fromXml: {e}"));
    let json = chart.to_json().unwrap_or_else(|e| panic!("toJson: {e}"));
    let read = Chart::from_json(&json, wide).unwrap_or_else(|e| panic!("fromJson: {e}"));
    assert_eq!(read.statechart(), chart.statechart());
    for (what, refused) in [
        ("fromXml", Chart::from_xml(&xml, narrow).err()),
        ("fromJson", Chart::from_json(&json, narrow).err()),
    ] {
        let failure = refused.unwrap_or_else(|| panic!("{what} accepted depth 100 under 99"));
        assert_eq!(failure.kind, "DepthLimitExceeded", "{what}: {failure}");
        assert!(failure.message.contains("depth of 99"), "{what}: {failure}");
    }
    #[cfg(feature = "xstate")]
    {
        let machine = nested_xstate(levels);
        let read = Chart::from_xstate(&machine, wide).unwrap_or_else(|e| panic!("fromXstate: {e}"));
        assert_eq!(scxml::stats(read.statechart()).max_depth, levels - 1);
        let failure = refusal("fromXstate", Chart::from_xstate(&machine, narrow));
        assert_eq!(failure.kind, "DepthLimitExceeded", "{failure}");
        assert!(failure.message.contains("depth of 99"), "{failure}");
    }
}

/// States `l0` to `l{last}`, each inside the one before and naming it as
/// its initial state, and the last with a transition to itself.
fn chain_xml(last: usize) -> String {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="l0">"#,
    );
    for level in 0..last {
        let next = level + 1;
        xml.push_str(&format!(r#"<state id="l{level}" initial="l{next}">"#));
    }
    xml.push_str(&format!(
        r#"<state id="l{last}"><transition event="go" target="l{last}"/></state>"#
    ));
    for _ in 0..last {
        xml.push_str("</state>");
    }
    xml.push_str("</scxml>");
    xml
}

#[test]
fn a_chart_read_past_sixty_four_validates_and_writes_under_its_depth() {
    // A state at depth 100, read under a limit of 128.
    let wide = Some(r#"{"maxDepth":128}"#);
    let xml = chain_xml(100);
    let chart = Chart::from_xml(&xml, wide).unwrap_or_else(|e| panic!("fromXml: {e}"));
    let errors: Vec<String> = chart.validate().iter().map(ToString::to_string).collect();
    assert!(errors.is_empty(), "validate: {errors:?}");
    let written = chart.to_xml().unwrap_or_else(|e| panic!("toXml: {e}"));
    let read = Chart::from_xml(&written, wide).unwrap_or_else(|e| panic!("fromXml: {e}"));
    assert_eq!(read.statechart(), chart.statechart());
    let errors = Chart::validate_xml(&xml, wide).unwrap_or_else(|e| panic!("validateXml: {e}"));
    let errors: Vec<String> = errors.iter().map(ToString::to_string).collect();
    assert!(errors.is_empty(), "validateXml: {errors:?}");
    #[cfg(feature = "xstate")]
    {
        let machine = chart
            .to_xstate()
            .unwrap_or_else(|e| panic!("toXstate: {e}"));
        let read = Chart::from_xstate(&machine, wide).unwrap_or_else(|e| panic!("fromXstate: {e}"));
        assert_eq!(read.statechart(), chart.statechart());
    }
}

#[test]
fn a_depth_limit_past_the_ceiling_is_refused_by_name() {
    let failure = refusal(
        "fromXml",
        Chart::from_xml(SIMPLE_XML, Some(r#"{"maxDepth":129}"#)),
    );
    assert_eq!(failure.kind, "InvalidArgument");
    assert!(failure.message.contains("maxDepth"), "{failure}");
    assert!(Chart::from_xml(SIMPLE_XML, Some(r#"{"maxDepth":128}"#)).is_ok());

    let unknown = refusal(
        "fromJson",
        Chart::from_json(SIMPLE_JSON, Some(r#"{"maxDepht":3}"#)),
    );
    assert_eq!(unknown.kind, "InvalidArgument");
    assert!(unknown.message.contains("'maxDepht'"), "{unknown}");

    let negative = refusal(
        "fromXml",
        Chart::from_xml(SIMPLE_XML, Some(r#"{"maxStates":-1}"#)),
    );
    assert_eq!(negative.kind, "InvalidArgument");
    assert!(negative.message.contains("maxStates"), "{negative}");

    let not_an_object = refusal("fromXml", Chart::from_xml(SIMPLE_XML, Some("3")));
    assert_eq!(not_an_object.kind, "InvalidArgument");
    assert!(Chart::from_xml(SIMPLE_XML, Some("null")).is_ok());
}

#[test]
fn the_constructors_accept_a_draft_and_validate_lists_its_errors() {
    let draft = read_xml(DRAFT_XML);
    let errors = draft.validate();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].kind, "Unreachable");
    assert!(errors[0].message.contains("orphan"), "{errors:?}");

    let json = draft.to_json().expect("the draft writes");
    assert_eq!(read_json(&json).validate(), errors);
    assert_eq!(read_xml(SIMPLE_XML).validate(), Vec::new());
}

/// A draft whose first transition leads to no state, and whose history
/// states below take two steps through their defaults for every list that
/// names one. The constructors' resolve pass stops at the first fault and
/// counts no step, so they accept the draft under a bound of one step, and
/// validation of the whole chart meets the bound.
const HISTORY_DRAFT_XML: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="x">
    <state id="x"><transition event="go" target="nowhere"/></state>
    <state id="p">
        <history id="h"><transition target="g"/></history>
        <history id="g"><transition target="a"/></history>
        <state id="a"><transition event="go" target="h"/></state>
    </state>
</scxml>"#;

#[test]
fn validate_stops_at_the_callers_bound_on_history_steps() {
    let few = Some(r#"{"maxHistorySteps":1}"#);
    let xml = Chart::from_xml(HISTORY_DRAFT_XML, few).unwrap_or_else(|e| panic!("fromXml: {e}"));
    let json = xml.to_json().unwrap_or_else(|e| panic!("toJson: {e}"));
    let from_json = Chart::from_json(&json, few).unwrap_or_else(|e| panic!("fromJson: {e}"));
    for (entry, chart) in [("fromXml", &xml), ("fromJson", &from_json)] {
        let errors = chart.validate();
        let kinds: Vec<&str> = errors.iter().map(|e| e.kind).collect();
        assert_eq!(
            kinds,
            ["UnknownTarget", "LimitExceeded"],
            "{entry}: {errors:?}"
        );
        assert!(
            errors[1].message.contains("steps through history defaults"),
            "{entry}: {errors:?}"
        );
    }
    // The bound is the caller's: by default the same draft lists its
    // errors in full, as `validateXml` does.
    let errors = read_xml(HISTORY_DRAFT_XML).validate();
    assert!(
        errors.iter().all(|e| e.kind != "LimitExceeded"),
        "{errors:?}"
    );
    let listed = Chart::validate_xml(HISTORY_DRAFT_XML, few).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(
        listed.iter().map(|e| e.kind).collect::<Vec<_>>(),
        xml.validate().iter().map(|e| e.kind).collect::<Vec<_>>()
    );
}

#[test]
fn check_refuses_what_the_untrusted_entries_refuse() {
    let limits = scxml::sanitize::InputLimits::default();
    let documents = [
        SIMPLE_XML,
        DRAFT_XML,
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
            <state id="a"><transition event="go?" target="b"/></state>
            <final id="b"/>
        </scxml>"#,
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
            <state id="a"><transition event="go" target="b" cond="ready now"/></state>
            <final id="b"/>
        </scxml>"#,
    ];
    for xml in documents {
        let chart = read_xml(xml);
        let untrusted = scxml::sanitize::parse_untrusted(xml, &limits)
            .err()
            .map(Failure::from);
        assert_eq!(chart.check(), untrusted, "{xml}");
    }
    let refused = documents
        .iter()
        .filter(|xml| read_xml(xml).check().is_some())
        .count();
    assert_eq!(refused, 3);
}

#[test]
fn from_xml_lists_the_elements_it_skipped_under_their_state() {
    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:q="urn:example:other"
                       version="1.0" initial="s">
        <state id="s">
            <unknown/>
            <q:x/>
            <transition event="go" target="done"/>
        </state>
        <final id="done"/>
    </scxml>"#;
    let warnings = read_xml(xml).warnings();
    assert_eq!(warnings.len(), 2, "{warnings:?}");
    for warning in &warnings {
        assert_eq!(warning.kind, "SkippedElement");
        assert_eq!(warning.state.as_deref(), Some("s"));
    }
    assert!(read_xml(SIMPLE_XML).warnings().is_empty());
    assert!(read_json(SIMPLE_JSON).warnings().is_empty());
}

/// What a case reads, the class's answer and the library's.
type Refusal = (
    &'static str,
    Result<Chart, Failure>,
    Result<Statechart, ScxmlError>,
);

#[test]
fn a_refusal_carries_its_variant_name_as_its_kind() {
    let refusals: [Refusal; 3] = [
        (
            "a DOCTYPE",
            Chart::from_xml(
                r#"<!DOCTYPE scxml><scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0"/>"#,
                None,
            ),
            scxml::parse_xml_with(
                r#"<!DOCTYPE scxml><scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0"/>"#,
                &scxml::XmlOptions::untrusted(scxml::sanitize::InputLimits::default()),
            )
            .map(|parsed| parsed.chart),
        ),
        (
            "XML that is not well-formed",
            Chart::from_xml("<scxml", None),
            scxml::parse_xml("<scxml"),
        ),
        (
            "text that is not JSON",
            Chart::from_json("not json", None),
            scxml::parse_json("not json"),
        ),
    ];
    for (what, chart, library) in refusals {
        let failure = refusal(what, chart);
        let error = library
            .err()
            .unwrap_or_else(|| panic!("{what}: the library accepted"));
        assert_eq!(failure.kind, error_kind(&error), "{what}");
        assert_eq!(failure.message, error.to_string(), "{what}");
    }
    assert_eq!(
        kind(
            "a DOCTYPE",
            Chart::from_xml(r#"<!DOCTYPE scxml><scxml/>"#, None)
        ),
        "ForbiddenDeclaration"
    );
    assert_eq!(kind("not JSON", Chart::from_json("not json", None)), "Json");
}

#[cfg(feature = "xstate")]
#[test]
fn from_xstate_lists_the_keys_it_dropped() {
    let machine = r#"{"id":"m","initial":"a","description":"kept nowhere","states":{"a":{"on":{"go":"b"}},"b":{"type":"final"}}}"#;
    let chart = Chart::from_xstate(machine, None).unwrap_or_else(|e| panic!("{e}"));
    let warnings = chart.warnings();
    assert_eq!(warnings.len(), 1, "{warnings:?}");
    assert_eq!(warnings[0].kind, "DroppedKey");
    assert!(warnings[0].message.contains("description"), "{warnings:?}");
    let plain = Chart::from_xstate(SIMPLE_XSTATE, None).unwrap_or_else(|e| panic!("{e}"));
    assert!(plain.warnings().is_empty());
}

// ── Export, resolve and validity of a document ───────────────────────────────

#[test]
fn to_json_writes_chart_json_that_from_json_reads_back() {
    for (name, xml) in EXAMPLES {
        let chart = read_xml(xml);
        let json = chart.to_json().unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(read_json(&json).statechart(), chart.statechart(), "{name}");
    }
}

#[test]
fn to_xml_forwards_the_writers_refusals_by_kind() {
    use scxml::model::{Action, DataItem, DataModel, DataValue, State};

    // Initial actions beside an empty initial list.
    let mut parent = State::compound("p", "a", vec![State::atomic("a")]);
    parent.initial.clear();
    parent.initial_actions.push(Action::raise("go"));
    let chart = Statechart::new("p", vec![parent]);
    let text = serde_json::to_string(&chart).expect("the chart serializes");
    let read = read_json(&text);
    let failure = refusal("toXml", read.to_xml());
    assert_eq!(failure.kind, "InitialActionsWithoutTarget");
    assert_eq!(
        Some(failure),
        scxml::export::xml::to_xml(&chart).err().map(Failure::from)
    );

    // Inline content that is not element content.
    let chart = Statechart::new("a", vec![State::final_state("a")]).with_datamodel(DataModel {
        items: vec![DataItem {
            id: "d".into(),
            value: Some(DataValue::Content("<p:e/>".into())),
        }],
    });
    let text = serde_json::to_string(&chart).expect("the chart serializes");
    let failure = refusal("toXml", read_json(&text).to_xml());
    assert_eq!(failure.kind, "UnsafeText");
    match scxml::export::xml::to_xml(&chart) {
        Err(
            error @ ScxmlError::UnsafeText {
                fault: scxml::TextFault::NotElementContent,
                ..
            },
        ) => assert_eq!(failure, Failure::from(error)),
        other => panic!("the writer did not refuse the content: {other:?}"),
    }
}

#[cfg(feature = "xstate")]
#[test]
fn a_name_from_xstate_with_white_space_at_its_ends_is_refused_by_the_writers() {
    // The XState reader keeps a name as written, and the chart JSON and XML
    // readers read it without the white space around it, so the writers
    // refuse what would not read back as itself.
    let machine_id =
        r#"{"id":" m ","initial":"a","states":{"a":{"on":{"go":"b"}},"b":{"type":"final"}}}"#;
    let action_type = r#"{"id":"m","initial":"a","states":{"a":{"entry":[{"type":" notify "}],"on":{"go":"b"}},"b":{"type":"final"}}}"#;
    for machine in [machine_id, action_type] {
        let chart = Chart::from_xstate(machine, None).unwrap_or_else(|e| panic!("{e}"));
        for (what, written) in [("toXml", chart.to_xml()), ("toJson", chart.to_json())] {
            let failure = refusal(what, written);
            assert_eq!(failure.kind, "UnsafeText", "{what}: {failure}");
            let fault = scxml::TextFault::WhiteSpaceAtEnd.to_string();
            assert!(failure.message.contains(&fault), "{what}: {failure}");
        }
        match scxml::export::xml::to_xml(chart.statechart()) {
            Err(
                error @ ScxmlError::UnsafeText {
                    fault: scxml::TextFault::WhiteSpaceAtEnd,
                    ..
                },
            ) => assert_eq!(refusal("toXml", chart.to_xml()), Failure::from(error)),
            other => panic!("the writer did not refuse the name: {other:?}"),
        }
    }
}

#[test]
fn to_dot_with_a_fold_list_equals_to_dot_with() {
    use scxml::export::dot::{DotOptions, to_dot, to_dot_with};

    for (name, xml) in EXAMPLES {
        let chart = read_xml(xml);
        assert_eq!(chart.to_dot(None), Ok(to_dot(chart.statechart())), "{name}");
        let compound: Vec<String> = scxml::flatten(chart.statechart())
            .0
            .into_iter()
            .filter(|s| {
                matches!(
                    s.kind,
                    scxml::StateKind::Compound | scxml::StateKind::Parallel
                )
            })
            .map(|s| s.id.to_string())
            .collect();
        let options = serde_json::json!({ "fold": compound }).to_string();
        assert_eq!(
            chart.to_dot(Some(&options)),
            Ok(to_dot_with(
                chart.statechart(),
                &DotOptions::folding(compound.clone())
            )),
            "{name}"
        );
    }
    let chart = read_xml(SIMPLE_XML);
    assert_eq!(chart.to_dot(Some("null")), Ok(to_dot(chart.statechart())));
    assert_eq!(
        chart.to_dot(Some(r#"{"fold":[]}"#)),
        Ok(to_dot(chart.statechart()))
    );
    assert_eq!(
        kind("toDot", chart.to_dot(Some(r#"{"folded":["a"]}"#))),
        "InvalidArgument"
    );
    assert_eq!(
        kind("toDot", chart.to_dot(Some(r#"{"fold":"a"}"#))),
        "InvalidArgument"
    );
}

#[test]
fn resolve_returns_the_envelope_that_from_json_reads() {
    for (name, xml) in EXAMPLES {
        let chart = read_xml(xml);
        let envelope = chart.resolve().unwrap_or_else(|e| panic!("{name}: {e}"));
        let read = ResolvedChart::from_json(&envelope).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(Ok(read), scxml::resolve(chart.statechart()), "{name}");
        let value: serde_json::Value = serde_json::from_str(&envelope).expect("JSON");
        assert_eq!(value["format"], "scxml-ir", "{name}");
    }
}

/// Two top-level states with one id.
fn repeated_ids() -> String {
    chart_json("a", &[atomic("a"), atomic("a")].join(","))
}

/// One state more than `resolve` builds, read under limits that admit it.
fn over_the_budget() -> (String, &'static str) {
    let states: Vec<String> = (0..100_001).map(|i| atomic(&format!("s{i:06}"))).collect();
    (
        chart_json("s000000", &states.join(",")),
        r#"{"maxStates":200000,"maxInputBytes":1048576}"#,
    )
}

#[test]
fn resolve_returns_the_refusal_of_resolve_by_kind() {
    let chart = read_json(&repeated_ids());
    let failure = refusal("resolve", chart.resolve());
    assert_eq!(failure.kind, "DuplicateStateId");
    assert_eq!(
        Some(failure),
        scxml::resolve(chart.statechart()).err().map(Failure::from)
    );

    let (json, limits) = over_the_budget();
    let chart = Chart::from_json(&json, Some(limits)).unwrap_or_else(|e| panic!("{e}"));
    let failure = refusal("resolve", chart.resolve());
    assert_eq!(failure.kind, "LimitExceeded");
    assert_eq!(kind("fingerprint", chart.fingerprint()), "LimitExceeded");
}

#[test]
fn fingerprint_is_the_hex_of_the_resolved_charts_fingerprint() {
    for (name, xml) in EXAMPLES {
        let chart = read_xml(xml);
        let ir = scxml::resolve(chart.statechart()).unwrap_or_else(|e| panic!("{name}: {e}"));
        let hex = chart
            .fingerprint()
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(hex, ir.fingerprint().to_hex(), "{name}");
        assert_eq!(hex.len(), 64);
        assert_eq!(
            hex.parse::<scxml::Fingerprint>(),
            Ok(ir.fingerprint()),
            "{name}"
        );
    }
}

#[test]
fn flatten_returns_states_and_transitions() {
    for (name, xml) in EXAMPLES {
        let chart = read_xml(xml);
        let (states, transitions) = scxml::flatten(chart.statechart());
        let flat = chart.flatten();
        assert_eq!(
            serde_json::to_value(&flat).expect("JSON"),
            serde_json::json!({ "states": states, "transitions": transitions }),
            "{name}"
        );
        assert!(!flat.states.is_empty(), "{name}");
    }
}

#[test]
fn diff_lists_the_differences_of_two_charts() {
    let a = read_xml(SIMPLE_XML);
    let b = read_xml(&SIMPLE_XML.replace(r#"event="go""#, r#"event="leave""#));
    let entries = a.diff(&b);
    let expected: Vec<serde_json::Value> = scxml::diff::diff(a.statechart(), b.statechart())
        .iter()
        .map(|d| {
            serde_json::to_value(scxml_wasm::payloads::DifferencePayload::from(d)).expect("JSON")
        })
        .collect();
    assert_eq!(entries.len(), 1, "{entries:?}");
    assert_eq!(entries[0].kind, "Changed");
    assert!(
        entries[0].old.as_deref().is_some_and(|v| v.contains("go")),
        "{entries:?}"
    );
    assert!(
        entries[0]
            .new
            .as_deref()
            .is_some_and(|v| v.contains("leave")),
        "{entries:?}"
    );
    assert_eq!(
        serde_json::to_value(&entries).expect("JSON"),
        serde_json::Value::Array(expected)
    );
    assert!(a.diff(&read_json(SIMPLE_JSON)).is_empty());
}

#[test]
fn validate_xml_returns_every_error_of_a_document() {
    let two = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
        <state id="a"><transition event="go" target="b"/></state>
        <final id="b"/>
        <state id="x"><transition event="go" target="b"/></state>
        <state id="y"><transition event="go" target="b"/></state>
    </scxml>"#;
    let errors = Chart::validate_xml(two, None).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(errors.len(), 2, "{errors:?}");
    assert!(errors.iter().all(|e| e.kind == "Unreachable"), "{errors:?}");
    assert_eq!(Chart::validate_xml(SIMPLE_XML, None), Ok(Vec::new()));

    // One level past the default depth limit of 20.
    let errors = Chart::validate_xml(&nested_xml(22), None).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].kind, "DepthLimitExceeded");

    // 100,000 nested states: more bytes than the default bound.
    let errors = Chart::validate_xml(&nested_xml(100_000), None).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0].kind, "LimitExceeded");
    assert!(errors[0].message.contains("input"), "{errors:?}");

    assert_eq!(
        kind(
            "validateXml",
            Chart::validate_xml(SIMPLE_XML, Some(r#"{"limit":1}"#))
        ),
        "InvalidArgument"
    );
}

/// Run `body` on another thread and return its result and the time it took,
/// failing when it takes more than 60 seconds.
fn within_a_minute<T: Send + 'static>(what: &str, body: impl FnOnce() -> T + Send + 'static) -> T {
    let (send, receive) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let started = Instant::now();
        let value = body();
        let _ = send.send((value, started.elapsed()));
    });
    let (value, elapsed) = receive
        .recv_timeout(Duration::from_secs(60))
        .unwrap_or_else(|_| panic!("{what} did not return within 60 s"));
    println!("{what} returned in {} ms", elapsed.as_millis());
    value
}

#[test]
fn the_methods_return_on_the_hostile_charts() {
    let repeated = within_a_minute("the repeated-id chart", || {
        let chart = read_json(&repeated_ids());
        let kinds = [
            chart.resolve().err().map(|f| f.kind),
            chart.fingerprint().err().map(|f| f.kind),
        ];
        let _ = chart.to_dot(None);
        let _ = chart.to_mermaid();
        let _ = chart.flatten();
        let _ = chart.validate();
        let _ = chart.check();
        let _ = chart.diff(&chart);
        kinds
    });
    assert_eq!(
        repeated,
        [Some("DuplicateStateId"), Some("DuplicateStateId")]
    );

    let budget = within_a_minute("the over-budget chart", || {
        let (json, limits) = over_the_budget();
        let chart = Chart::from_json(&json, Some(limits)).unwrap_or_else(|e| panic!("{e}"));
        [
            chart.resolve().err().map(|f| f.kind),
            chart.fingerprint().err().map(|f| f.kind),
        ]
    });
    assert_eq!(budget, [Some("LimitExceeded"), Some("LimitExceeded")]);
}

#[cfg(feature = "xstate")]
#[test]
fn from_xstate_and_to_xstate_forward_the_bridges_refusals_by_kind() {
    // An event key with white space in it.
    let machine =
        r#"{"id":"m","initial":"a","states":{"a":{"on":{"go now":"b"}},"b":{"type":"final"}}}"#;
    let failure = refusal("fromXstate", Chart::from_xstate(machine, None));
    let error = scxml::xstate::parse_xstate_with_warnings(machine)
        .expect_err("the bridge refuses the machine");
    assert_eq!(failure, Failure::from(error));
    assert_eq!(failure.kind, "XStateMismatch");

    // An extension attribute, which XState cannot hold.
    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml"
                       version="1.0" initial="a">
        <state id="a"><transition event="go" target="b" gnomes:reserved="kept"/></state>
        <final id="b"/>
    </scxml>"#;
    let chart = read_xml(xml);
    let failure = refusal("toXstate", chart.to_xstate());
    let error = scxml::to_xstate(chart.statechart()).expect_err("the bridge refuses the chart");
    assert_eq!(failure, Failure::from(error));
    assert!(read_xml(SIMPLE_XML).to_xstate().is_ok());
}

// ── Simulation ───────────────────────────────────────────────────────────────

const ALL_MET: Option<&str> = Some("true");

/// The configuration of a step as the JSON text the next call takes.
fn text(step: &scxml_wasm::simulate::StepPayload) -> String {
    json_value(&step.configuration).to_string()
}

fn start(chart: &Chart) -> scxml_wasm::simulate::StepPayload {
    let step = chart
        .start(None, ALL_MET)
        .unwrap_or_else(|e| panic!("start: {e}"));
    assert_eq!(step.error, None);
    step
}

fn step(
    chart: &Chart,
    from: &scxml_wasm::simulate::StepPayload,
    event: &str,
) -> scxml_wasm::simulate::StepPayload {
    chart
        .step(&text(from), event, None, ALL_MET)
        .unwrap_or_else(|e| panic!("step {event}: {e}"))
}

#[test]
fn the_first_configuration_substitutes_a_history_state() {
    let chart = read_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
            <state id="p" initial="h">
                <history id="h"><transition target="b"/></history>
                <state id="a"/>
                <state id="b"/>
            </state>
        </scxml>"#,
    );
    let first = start(&chart);
    assert_eq!(first.configuration.active, ["p", "b"]);
    assert_eq!(first.leaves, ["b"]);
}

#[test]
fn two_events_in_two_calls_both_take_effect() {
    let chart = read_xml(include_str!("../../examples/parallel_checks.scxml"));
    let first = start(&chart);
    let high = step(&chart, &first, "risk_high");
    assert_eq!(high.outcome, "taken");
    assert!(
        high.leaves.iter().any(|held| held == "fraud_manual_review"),
        "{:?}",
        high.leaves
    );
    let clear = step(&chart, &high, "analyst_clear");
    assert_eq!(clear.outcome, "taken");
    assert!(
        clear.leaves.iter().any(|held| held == "fraud_passed"),
        "{:?}",
        clear.leaves
    );
    assert!(
        clear.leaves.iter().any(|held| held == "sanctions_pending"),
        "{:?}",
        clear.leaves
    );
}

#[test]
fn a_deep_history_resumes_the_recorded_state() {
    let chart = read_xml(include_str!("../../examples/history_modes.scxml"));
    let mut at = start(&chart);
    for event in ["assign", "evidence_complete", "interrupt"] {
        at = step(&chart, &at, event);
        assert_eq!(at.outcome, "taken", "{event}");
    }
    assert_eq!(at.leaves, ["paused"]);
    let resumed = step(&chart, &at, "resume_deep");
    assert_eq!(resumed.leaves, ["analysis"]);
    let shallow = step(&chart, &at, "resume_shallow");
    assert_eq!(shallow.leaves, ["gathering"]);
}

#[test]
fn a_step_does_not_return_entry_actions_again() {
    let chart = read_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
            <state id="a">
                <onentry><log label="entered"/></onentry>
                <transition event="tick"><log label="ticked"/></transition>
            </state>
        </scxml>"#,
    );
    let first = start(&chart);
    assert_eq!(first.actions.len(), 1);
    let entry = first.actions[0].id;
    let ticked = step(&chart, &first, "tick");
    assert_eq!(ticked.outcome, "taken");
    assert_eq!(ticked.actions.len(), 1, "{:?}", ticked.actions);
    assert_ne!(ticked.actions[0].id, entry);
    let again = step(&chart, &ticked, "tick");
    assert_eq!(again.actions, ticked.actions);
}

#[test]
fn a_raised_event_is_taken_once() {
    let chart = read_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
            <state id="a"><transition event="go" target="b"><raise event="next"/></transition></state>
            <state id="b"><transition event="next" target="c"/></state>
            <state id="c"><transition event="next" target="d"/></state>
            <final id="d"/>
        </scxml>"#,
    );
    let went = step(&chart, &start(&chart), "go");
    assert_eq!(went.leaves, ["c"]);
    assert_eq!(went.transitions.len(), 2);
}

/// A chart whose transition `approve` (position 0) requires a quorum of 2,
/// and whose transition `reject` (position 1) has none.
const QUORUM_XML: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml"
       version="1.0" initial="review">
    <state id="review">
        <transition event="approve" target="approved" gnomes:quorum="2"/>
        <transition event="reject" target="rejected"/>
    </state>
    <final id="approved"/>
    <final id="rejected"/>
</scxml>"#;

#[test]
fn a_quorum_row_follows_the_quorum_answer() {
    let chart = read_xml(QUORUM_XML);
    let first = start(&chart);
    let met = chart
        .events(&text(&first), None, Some("true"))
        .expect("events");
    assert_eq!(met.rows[0].verdict, "holds");
    let unmet = chart
        .events(&text(&first), None, Some("false"))
        .expect("events");
    assert_eq!(unmet.rows[0].verdict, "blocked");
    assert_eq!(
        unmet.rows[0].blocked,
        Some(scxml_wasm::simulate::BlockedPayload::Quorum { required: 2 })
    );
    assert_eq!(unmet.rows[1].verdict, "holds");
    let taken = chart
        .step(&text(&first), "approve", None, Some("true"))
        .expect("step");
    assert_eq!(taken.leaves, ["approved"]);
    let refused = chart
        .step(&text(&first), "approve", None, Some("false"))
        .expect("step");
    assert_eq!(refused.outcome, "no_transition");
    assert_eq!(refused.leaves, ["review"]);
}

#[test]
fn a_quorum_map_counts_a_missing_transition_as_not_met() {
    let chart = read_xml(QUORUM_XML);
    let first = start(&chart);
    let named = chart
        .events(&text(&first), None, Some(r#"{"0":true}"#))
        .expect("events");
    assert_eq!(named.rows[0].verdict, "holds");
    let other = chart
        .events(&text(&first), None, Some(r#"{"1":true}"#))
        .expect("events");
    assert_eq!(other.rows[0].verdict, "blocked");
    let empty = chart
        .step(&text(&first), "approve", None, Some("{}"))
        .expect("step");
    assert_eq!(empty.outcome, "no_transition");
    assert_eq!(
        kind(
            "events",
            chart.events(&text(&first), None, Some(r#"{"x":true}"#))
        ),
        "InvalidArgument"
    );
}

#[test]
fn start_step_and_events_without_the_quorum_argument_name_it() {
    let chart = read_xml(SIMPLE_XML);
    let at = text(&start(&chart));
    for failure in [
        refusal("start", chart.start(None, None)),
        refusal("step", chart.step(&at, "go", None, None)),
        refusal("events", chart.events(&at, None, None)),
        refusal("fire", chart.fire(&at, 0, None, None)),
        refusal("start", chart.start(None, Some("null"))),
    ] {
        assert_eq!(failure.kind, "MissingArgument");
        assert!(failure.message.contains("quorum"), "{failure}");
    }
}

#[test]
fn events_lists_the_descriptors_of_the_active_states_with_what_blocks_each() {
    use scxml::EventDescriptor;

    let chart = read_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
            <state id="a">
                <transition event="stop other.event" target="b"/>
                <transition event="error.*" target="b" cond="unsigned"/>
                <transition event="error" target="b"/>
                <transition event="*" target="b"/>
            </state>
            <final id="b"/>
        </scxml>"#,
    );
    let first = start(&chart);
    let events = chart
        .events(&text(&first), Some(r#"{"unsigned":false}"#), ALL_MET)
        .expect("events");
    assert_eq!(events.error, None);
    let rows: Vec<(Vec<EventDescriptor>, &str)> = events
        .rows
        .iter()
        .map(|r| (r.descriptors.clone(), r.verdict))
        .collect();
    let prefix = |p: &str| EventDescriptor::Prefix(p.into());
    assert_eq!(
        rows,
        [
            (vec![prefix("other.event"), prefix("stop")], "holds"),
            (vec![prefix("error")], "blocked"),
            (vec![prefix("error")], "holds"),
            (vec![EventDescriptor::Any], "holds"),
        ]
    );
    assert_eq!(
        events.rows[1].blocked,
        Some(scxml_wasm::simulate::BlockedPayload::Guard {
            guard: "unsigned".into()
        })
    );
    for row in &events.rows {
        assert_eq!(row.state, "a");
        assert_eq!(row.source, "a");
        assert_eq!(row.targets, ["b"]);
    }
}

#[test]
fn step_refuses_a_configuration_the_chart_cannot_hold() {
    let chart = read_xml(SIMPLE_XML);
    let two = r#"{"active":["a","b"],"history":{}}"#;
    let refused = chart.step(two, "go", None, ALL_MET).expect("step");
    assert_eq!(refused.outcome, "refused");
    let error = refused.error.expect("a refusal");
    assert_eq!(error.kind, "Configuration");
    assert_eq!(refused.configuration.active, ["a", "b"]);
    let events = chart.events(two, None, ALL_MET).expect("events");
    assert_eq!(events.error.map(|e| e.kind), Some("Configuration"));
    assert!(events.rows.is_empty());
    let unknown = chart
        .step(
            r#"{"active":["nowhere"],"history":{}}"#,
            "go",
            None,
            ALL_MET,
        )
        .expect("step");
    assert_eq!(unknown.error.map(|e| e.kind), Some("Configuration"));
}

#[test]
fn a_configuration_round_trips_through_its_json() {
    let chart = read_xml(include_str!("../../examples/history_modes.scxml"));
    let mut at = start(&chart);
    for event in ["assign", "interrupt"] {
        at = step(&chart, &at, event);
    }
    let written = text(&at);
    let read: scxml::interpret::Configuration =
        serde_json::from_str(&written).expect("the configuration reads");
    assert_eq!(read, at.configuration);
    assert!(!read.history.is_empty());
    let resumed = chart
        .step(&written, "resume_deep", None, ALL_MET)
        .expect("step");
    assert_eq!(resumed.leaves, ["gathering"]);
    let extra = r#"{"active":["paused"],"history":{},"leaves":[]}"#;
    let failure = refusal("step", chart.step(extra, "close", None, ALL_MET));
    assert_eq!(failure.kind, "InvalidArgument");
    assert!(failure.message.contains("configuration"), "{failure}");
}

/// A state with an eventless transition delayed by 30 minutes (position 0),
/// and a transition `answer` (position 1).
const DELAYED_XML: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="waiting">
    <state id="waiting">
        <transition target="expired" delay="PT30M"/>
        <transition event="answer" target="answered"/>
    </state>
    <final id="expired"/>
    <final id="answered"/>
</scxml>"#;

#[test]
fn fire_takes_a_delayed_transition() {
    let chart = read_xml(DELAYED_XML);
    let first = start(&chart);
    let other = step(&chart, &first, "other");
    assert_eq!(other.outcome, "no_transition");
    assert_eq!(other.leaves, ["waiting"]);
    let fired = chart.fire(&text(&first), 0, None, ALL_MET).expect("fire");
    assert_eq!(fired.outcome, "taken");
    assert_eq!(fired.leaves, ["expired"]);
    assert_eq!(fired.transitions, [0]);
    let unknown = chart.fire(&text(&first), 9, None, ALL_MET).expect("fire");
    assert_eq!(unknown.error.map(|e| e.kind), Some("UnknownTransition"));
}

#[test]
fn start_and_step_return_the_timers_of_a_delayed_row() {
    use scxml_wasm::simulate::TimerPayload;

    let chart = read_xml(DELAYED_XML);
    let first = start(&chart);
    let [
        TimerPayload::Start {
            state,
            transition,
            delay,
        },
    ] = first.timers.as_slice()
    else {
        panic!("one start: {:?}", first.timers);
    };
    assert_eq!(state, "waiting");
    assert_eq!(delay.fixed(), Ok(Duration::from_secs(1_800)));
    let answered = step(&chart, &first, "answer");
    assert_eq!(
        answered.timers,
        [TimerPayload::Cancel {
            state: "waiting".into()
        }]
    );
    let fired = chart
        .fire(&text(&first), *transition, None, ALL_MET)
        .expect("fire");
    assert_eq!(fired.leaves, ["expired"]);
    assert_eq!(
        fired.timers,
        [TimerPayload::Cancel {
            state: "waiting".into()
        }]
    );
}

#[test]
fn an_event_row_carries_the_delay_of_its_transition() {
    let chart = read_xml(include_str!("../../examples/parallel_checks.scxml"));
    let first = start(&chart);
    let events = chart.events(&text(&first), None, ALL_MET).expect("events");
    let rows = json_value(&events)["rows"].clone();
    let rows = rows.as_array().expect("rows");
    assert!(!rows.is_empty());
    let mut delayed = 0;
    for row in rows {
        let delay = row
            .get("delay")
            .unwrap_or_else(|| panic!("no delay: {row}"));
        if row["descriptors"] == serde_json::json!([{ "prefix": "timeout" }]) {
            delayed += 1;
            assert_eq!(delay["minutes"], 30, "{row}");
        } else {
            assert!(delay.is_null(), "{row}");
        }
    }
    assert_eq!(delayed, 2, "one row per active leaf: {rows:?}");

    let chart = read_xml(DELAYED_XML);
    let events = chart
        .events(&text(&start(&chart)), None, ALL_MET)
        .expect("events");
    let rows = json_value(&events)["rows"].clone();
    assert_eq!(rows[0]["delay"]["minutes"], 30, "{rows}");
    assert!(rows[1]["delay"].is_null(), "{rows}");
}

#[test]
fn a_parallel_states_transition_is_listed_once_per_active_leaf() {
    let chart = read_xml(include_str!("../../examples/parallel_checks.scxml"));
    let first = start(&chart);
    let events = chart.events(&text(&first), None, ALL_MET).expect("events");
    let tried: Vec<(&str, &str)> = events
        .rows
        .iter()
        .filter(|row| row.source == "screening")
        .map(|row| (row.state.as_str(), row.source.as_str()))
        .collect();
    assert_eq!(
        tried,
        [
            ("sanctions_pending", "screening"),
            ("sanctions_pending", "screening"),
            ("sanctions_pending", "screening"),
            ("fraud_pending", "screening"),
            ("fraud_pending", "screening"),
            ("fraud_pending", "screening"),
        ]
    );
}

#[test]
fn a_step_that_needs_content_is_refused_by_kind() {
    let chart = read_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
            <state id="a"><transition event="go" target="b"/></state>
            <state id="b">
                <onentry><if cond="ready"><raise event="next"/></if></onentry>
                <transition event="next" target="c"/>
            </state>
            <final id="c"/>
        </scxml>"#,
    );
    let first = start(&chart);
    let refused = chart
        .step(&text(&first), "go", None, ALL_MET)
        .expect("step");
    assert_eq!(refused.outcome, "refused");
    assert_eq!(refused.error.as_ref().map(|e| e.kind), Some("NeedsContent"));
    assert_eq!(refused.configuration, first.configuration);
    assert!(refused.actions.is_empty());
}

// ── The graph export ─────────────────────────────────────────────────────────

#[test]
fn to_graph_returns_the_structured_graph_export() {
    for (name, xml) in EXAMPLES {
        let chart = read_xml(xml);
        let ir = scxml::resolve(chart.statechart()).unwrap_or_else(|e| panic!("{name}: {e}"));
        let expected =
            scxml::export::graph::state_graph(&ir).unwrap_or_else(|e| panic!("{name}: {e}"));
        let graph = chart.to_graph().unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(json_value(&graph), json_value(&expected), "{name}");
    }
    let repeated = read_json(&repeated_ids());
    assert_eq!(kind("toGraph", repeated.to_graph()), "DuplicateStateId");
}

// ── Declarations ─────────────────────────────────────────────────────────────

/// A member of a declared interface: its key, whether it is optional, and
/// its type as written.
struct Member {
    key: String,
    optional: bool,
    ty: String,
}

/// The interfaces `payloads.d.ts` declares, by name, each member on a line
/// of its own.
fn interfaces() -> std::collections::BTreeMap<String, Vec<Member>> {
    let mut out = std::collections::BTreeMap::new();
    let mut current: Option<(String, Vec<Member>)> = None;
    for line in scxml_wasm::DECLARATIONS.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("export interface ") {
            let name = rest.split([' ', '{']).next().unwrap_or_default().to_owned();
            current = Some((name, Vec::new()));
            continue;
        }
        let Some((name, members)) = current.as_mut() else {
            continue;
        };
        if line == "}" {
            out.insert(std::mem::take(name), std::mem::take(members));
            current = None;
            continue;
        }
        if line.starts_with("/*") || line.starts_with('*') || line.starts_with("//") {
            continue;
        }
        let Some((key, ty)) = line.split_once(':') else {
            continue;
        };
        let (key, optional) = match key.strip_suffix('?') {
            Some(key) => (key, true),
            None => (key, false),
        };
        members.push(Member {
            key: key.trim().to_owned(),
            optional,
            ty: ty.trim().trim_end_matches(';').trim().to_owned(),
        });
    }
    out
}

/// Fail unless `value` has every required key of the interface `name`, and
/// no key it does not declare, and so on for each member whose type is a
/// declared interface, a list of one, or one or null.
fn assert_matches_interface(value: &serde_json::Value, name: &str, at: &str) {
    let all = interfaces();
    check_interface(&all, value, name, at);
}

fn check_interface(
    all: &std::collections::BTreeMap<String, Vec<Member>>,
    value: &serde_json::Value,
    name: &str,
    at: &str,
) {
    let members = all
        .get(name)
        .unwrap_or_else(|| panic!("{at}: no interface {name} is declared"));
    let object = value
        .as_object()
        .unwrap_or_else(|| panic!("{at}: {name} is not an object: {value}"));
    for member in members {
        match object.get(&member.key) {
            None => assert!(member.optional, "{at}: {name}.{} is missing", member.key),
            Some(field) => {
                let at = format!("{at}.{}", member.key);
                let ty = member.ty.trim_end_matches(" | null");
                if let Some(inner) = ty.strip_suffix("[]") {
                    if all.contains_key(inner) {
                        for (i, item) in field.as_array().into_iter().flatten().enumerate() {
                            check_interface(all, item, inner, &format!("{at}[{i}]"));
                        }
                    }
                } else if all.contains_key(ty) && !field.is_null() {
                    check_interface(all, field, ty, &at);
                }
            }
        }
    }
    for key in object.keys() {
        assert!(
            members.iter().any(|m| &m.key == key),
            "{at}: {name} does not declare the key {key}"
        );
    }
}

#[test]
fn every_payload_matches_its_declared_interface() {
    let guards = Some("{}");
    let quorum = Some("true");
    for (name, xml) in EXAMPLES {
        let chart = read_xml(xml);
        let text = chart.to_json().unwrap_or_else(|e| panic!("{name}: {e}"));
        let chart_json: serde_json::Value = serde_json::from_str(&text).expect("JSON");
        assert_matches_interface(&chart_json, "ChartJson", name);
        assert_matches_interface(&json_value(&chart.flatten()), "FlatChart", name);
        let envelope = chart.resolve().unwrap_or_else(|e| panic!("{name}: {e}"));
        let envelope: serde_json::Value = serde_json::from_str(&envelope).expect("JSON");
        assert_matches_interface(&envelope, "IrEnvelope", name);
        let graph = chart.to_graph().unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_matches_interface(&json_value(&graph), "StateGraph", name);
        let start = chart
            .start(guards, quorum)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_matches_interface(&json_value(&start), "Step", name);
        let configuration = json_value(&start.configuration).to_string();
        let events = chart
            .events(&configuration, guards, quorum)
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_matches_interface(&json_value(&events), "Events", name);
        for row in &events.rows {
            let step = chart
                .fire(&configuration, row.transition, guards, quorum)
                .unwrap_or_else(|e| panic!("{name}: {e}"));
            assert_matches_interface(&json_value(&step), "Step", name);
        }
        for refusal in chart.validate() {
            assert_matches_interface(&json_value(&refusal), "Refusal", name);
        }
    }
    let draft = read_xml(DRAFT_XML);
    for refusal in draft.validate() {
        assert_matches_interface(&json_value(&refusal), "Refusal", "the draft");
    }
    let other = read_xml(&DRAFT_XML.replace("orphan", "stray"));
    let differences = draft.diff(&other);
    assert!(!differences.is_empty());
    for difference in &differences {
        assert_matches_interface(&json_value(difference), "Difference", "the diff");
    }
    let skipped = read_xml(&SIMPLE_XML.replace("<final", "<unknown/><final"));
    let warnings = skipped.warnings();
    assert_eq!(warnings.len(), 1);
    assert_matches_interface(&json_value(&warnings[0]), "ChartWarning", "the warning");
    let refused = read_xml(SIMPLE_XML)
        .step(
            r#"{"active":["a","b"],"history":{}}"#,
            "go",
            None,
            Some("true"),
        )
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(refused.outcome, "refused");
    assert_matches_interface(&json_value(&refused), "Step", "a refused step");
    assert_matches_interface(
        &serde_json::json!({ "maxInputBytes": 1, "maxDepth": 2 }),
        "Limits",
        "limits",
    );
    for key in scxml_wasm::limits::LIMIT_KEYS {
        let one: serde_json::Map<String, serde_json::Value> =
            [(key.to_owned(), serde_json::Value::from(1))]
                .into_iter()
                .collect();
        assert_matches_interface(&serde_json::Value::Object(one), "Limits", key);
    }
}

#[test]
fn the_chart_payload_declares_initial_as_a_list() {
    let all = interfaces();
    let initial = all["ChartJson"]
        .iter()
        .find(|m| m.key == "initial")
        .expect("ChartJson declares initial");
    assert!(!initial.optional);
    assert_eq!(initial.ty, "string[]");
    let text = read_xml(SIMPLE_XML).to_json().expect("the chart writes");
    let value: serde_json::Value = serde_json::from_str(&text).expect("JSON");
    assert_eq!(value["initial"], serde_json::json!(["a"]));
}

#[test]
fn the_graph_interfaces_follow_the_layout_1_schema() {
    let schema: serde_json::Value =
        serde_json::from_str(scxml::export::graph::STATE_GRAPH_SCHEMA).expect("the schema reads");
    let all = interfaces();
    for (interface, definition) in [
        ("StateGraph", "graph"),
        ("GraphNode", "node"),
        ("GraphEdge", "edge"),
        ("Duration", "duration"),
    ] {
        let definition = &schema["$defs"][definition];
        let mut declared: Vec<&str> = all[interface].iter().map(|m| m.key.as_str()).collect();
        let mut properties: Vec<&str> = definition["properties"]
            .as_object()
            .expect("properties")
            .keys()
            .map(String::as_str)
            .collect();
        declared.sort_unstable();
        properties.sort_unstable();
        assert_eq!(declared, properties, "{interface}");
        let required: Vec<&str> = definition["required"]
            .as_array()
            .expect("required")
            .iter()
            .filter_map(|v| v.as_str())
            .collect();
        for member in &all[interface] {
            assert_eq!(
                !member.optional,
                required.contains(&member.key.as_str()),
                "{interface}.{}",
                member.key
            );
        }
    }
}

// ── Extension data ───────────────────────────────────────────────────────────

#[test]
fn extension_attributes_read_and_write_back() {
    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml"
                       version="1.0" initial="a">
        <state id="a"><transition event="go" target="b" gnomes:reserved="kept"/></state>
        <final id="b"/>
    </scxml>"#;
    let chart = read_xml(xml);
    let transition = &chart.statechart().states[0].transitions[0];
    assert_eq!(transition.extensions.len(), 1);
    assert_eq!(transition.extensions[0].name, "reserved");
    assert_eq!(transition.extensions[0].value, "kept");

    let written = chart.to_xml().expect("the chart writes");
    assert_eq!(
        read_xml(&written).statechart(),
        chart.statechart(),
        "{written}"
    );

    let json = chart.to_json().expect("the chart writes");
    let value: serde_json::Value = serde_json::from_str(&json).expect("JSON");
    assert_eq!(
        value["states"][0]["transitions"][0]["extensions"],
        serde_json::json!([{ "name": "reserved", "value": "kept" }])
    );
    assert_matches_interface(&value, "ChartJson", "a chart with extension data");
    assert_eq!(read_json(&json).statechart(), chart.statechart());

    let plain = read_xml(&xml.replace(r#" gnomes:reserved="kept""#, ""));
    let differences = plain.diff(&chart);
    assert_eq!(differences.len(), 1, "{differences:?}");
    assert!(
        differences[0].path.contains("extensions[0]"),
        "{differences:?}"
    );
}
