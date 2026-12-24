//! The XML parser and the untrusted XML entry fail closed: they refuse what
//! the model cannot represent, keep what it can, and never overflow the stack
//! or panic on hostile input.
//!
//! The comment on a case says what the parser of the previous release
//! returned for it.

use std::panic::{AssertUnwindSafe, catch_unwind};

use proptest::prelude::*;
use scxml::Depth;
use scxml::export::xml::to_xml;
use scxml::parse::sanitize::{InputLimits, check, check_draft, parse_untrusted};
use scxml::parse::xml::{XmlOptions, parse_xml_with};
use scxml::{
    ActionKind, Binding, Field, HistoryKind, Limit, ScxmlError, State, StateKind, Statechart,
    TextFault, Transition, TransitionType, parse_xml, validate,
};

const NS: &str = "http://www.w3.org/2005/07/scxml";
const EXT_NS: &str = "http://gnomes.dev/scxml";

#[path = "ids/generated.rs"]
mod generated_ids;
#[path = "ids/ncname.rs"]
mod ncname_ids;

/// The stack of the threads that parse deeply nested documents. The parser
/// of the previous release recursed once per accepted state level, so this
/// had to hold 65 levels of a debug build: 256 KiB did not. This one keeps
/// its own stack. The refused documents nest 45,000 to 100,000 levels.
const SMALL_STACK: usize = 1024 * 1024;

fn on_small_stack<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(work)
        .expect("the thread starts")
        .join()
        .expect("the thread ends without a panic")
}

fn untrusted(xml: &str) -> Result<Statechart, ScxmlError> {
    parse_untrusted(xml, &InputLimits::default())
}

/// Run `parse_untrusted`, failing the test with a clear message on a panic.
fn untrusted_no_panic(xml: &str) -> Result<Statechart, ScxmlError> {
    match catch_unwind(AssertUnwindSafe(|| untrusted(xml))) {
        Ok(result) => result,
        Err(_) => panic!("parse_untrusted panicked"),
    }
}

fn error_text(result: Result<Statechart, ScxmlError>) -> String {
    match result {
        Ok(_) => panic!("expected an error"),
        Err(e) => e.to_string(),
    }
}

/// A chart whose deepest state, a `<final>`, is at `depth` (a top-level
/// state is at depth 0).
fn chain(depth: usize) -> String {
    let mut xml = format!(r#"<scxml xmlns="{NS}" version="1.0" initial="s0">"#);
    for i in 0..depth {
        xml.push_str(&format!(r#"<state id="s{i}">"#));
    }
    xml.push_str(&format!(r#"<final id="s{depth}"/>"#));
    for _ in 0..depth {
        xml.push_str("</state>");
    }
    xml.push_str("</scxml>");
    xml
}

/// A one-state chart whose state `a` holds `body` and moves to final `b`.
fn in_state(body: &str) -> String {
    format!(
        r#"<scxml xmlns="{NS}" xmlns:gnomes="{EXT_NS}" version="1.0" initial="a">
  <state id="a">{body}<transition event="go" target="b"/></state>
  <final id="b"/>
</scxml>"#
    )
}

fn in_onentry(body: &str) -> String {
    in_state(&format!("<onentry>{body}</onentry>"))
}

fn state<'a>(chart: &'a Statechart, id: &str) -> &'a State {
    chart.find_state(id).expect("the state exists")
}

// ── Depth and counts ───────────────────────────────────────────────────

#[test]
fn nesting_at_the_limit_parses_on_the_small_stack() {
    // Passed in the previous release; the control for the two tests below.
    let deepest = scxml::DEFAULT_MAX_DEPTH;
    let xml = chain(deepest);
    let parsed = on_small_stack(move || {
        parse_xml(&xml).map(|c| c.find_state(&format!("s{deepest}")).is_some())
    });
    assert_eq!(parsed, Ok(true));

    let limit = InputLimits::default().max_depth().get();
    let xml = chain(limit);
    let parsed = on_small_stack(move || {
        untrusted(&xml).map(|c| c.find_state(&format!("s{limit}")).is_some())
    });
    assert_eq!(parsed, Ok(true));
}

#[test]
fn unclosed_deep_nesting_is_refused_on_a_small_stack() {
    // Previously: the thread overflowed its stack and the process aborted, for both calls.
    let open = |n: usize| {
        format!(
            r#"<scxml xmlns="{NS}" initial="a">{}"#,
            r#"<state id="a">"#.repeat(n)
        )
    };

    let xml = open(100_000);
    let result = on_small_stack(move || parse_xml(&xml).map(|_| ()));
    assert!(
        matches!(&result, Err(ScxmlError::DepthLimitExceeded { limit, .. }) if *limit == scxml::DEFAULT_MAX_DEPTH),
        "{result:?}"
    );

    let xml = open(70_000);
    assert!(xml.len() < InputLimits::default().max_input_bytes());
    let result = on_small_stack(move || untrusted(&xml).map(|_| ()));
    assert!(
        matches!(
            &result,
            Err(ScxmlError::DepthLimitExceeded { limit: 20, .. })
        ),
        "{result:?}"
    );
}

#[test]
fn closed_deep_nesting_is_refused_on_a_small_stack() {
    // Previously: the thread overflowed its stack and the process aborted, for both calls.
    let closed = |n: usize| {
        format!(
            r#"<scxml xmlns="{NS}" initial="a">{}{}</scxml>"#,
            r#"<state id="a">"#.repeat(n),
            "</state>".repeat(n)
        )
    };

    let xml = closed(100_000);
    let result = on_small_stack(move || parse_xml(&xml).map(|_| ()));
    assert!(
        matches!(&result, Err(ScxmlError::DepthLimitExceeded { limit, .. }) if *limit == scxml::DEFAULT_MAX_DEPTH),
        "{result:?}"
    );

    let xml = closed(45_000);
    assert!(xml.len() < InputLimits::default().max_input_bytes());
    let result = on_small_stack(move || untrusted(&xml).map(|_| ()));
    assert!(
        matches!(
            &result,
            Err(ScxmlError::DepthLimitExceeded { limit: 20, .. })
        ),
        "{result:?}"
    );
}

#[test]
fn nesting_at_the_limit_parses_and_one_deeper_is_refused() {
    // Previously: one deeper was refused as Xml("nesting too deep: ..").
    for limit in 1..=40 {
        let limits = InputLimits::default().with_max_depth(Depth::new(limit).unwrap());
        assert!(
            parse_untrusted(&chain(limit), &limits).is_ok(),
            "depth {limit} under limit {limit}"
        );
        let result = parse_untrusted(&chain(limit + 1), &limits);
        assert!(
            matches!(&result, Err(ScxmlError::DepthLimitExceeded { limit: l, .. }) if *l == limit),
            "depth {} under limit {limit}: {result:?}",
            limit + 1
        );
    }
}

#[test]
fn state_count_is_enforced_while_reading() {
    // Previously: the end-of-file error, since counts were checked after the parse.
    let limits = InputLimits::default().with_max_states(10);
    let mut xml = format!(r#"<scxml xmlns="{NS}" initial="s0">"#);
    for i in 0..11 {
        xml.push_str(&format!(r#"<final id="s{i}"/>"#));
    }
    xml.push_str(r#"<state id="unclosed">"#);
    assert_eq!(
        parse_untrusted(&xml, &limits),
        Err(ScxmlError::LimitExceeded {
            what: Limit::States,
            limit: 10,
            actual: 11
        })
    );
}

#[test]
fn count_limit_is_reported_before_validity() {
    // Previously: UnknownTarget, since validation ran before the counts.
    let limits = InputLimits::default().with_max_states(2);
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="a">
  <state id="a"><transition event="go" target="nowhere"/></state>
  <final id="b"/>
  <final id="c"/>
</scxml>"#
    );
    let result = parse_untrusted(&xml, &limits);
    assert!(
        matches!(
            result,
            Err(ScxmlError::LimitExceeded {
                what: Limit::States,
                ..
            })
        ),
        "{result:?}"
    );
}

/// The example charts, read from the package's own files.
fn example_charts() -> Vec<String> {
    [
        "document_lifecycle.scxml",
        "history_modes.scxml",
        "new_product_approval.scxml",
        "onboarding_approval.scxml",
        "parallel_checks.scxml",
        "settlement.scxml",
    ]
    .iter()
    .map(|name| {
        std::fs::read_to_string(format!("examples/{name}")).expect("the example is in the package")
    })
    .collect()
}

#[test]
fn parse_xml_and_parse_untrusted_are_parse_xml_with() {
    let mut documents = example_charts();
    documents.extend((0..=25).map(chain));
    documents.extend([
        in_state(""),
        in_onentry(r#"<raise event="x"/><log label="l"/>"#),
        in_onentry(r#"<gnomes:action name="n"><gnomes:param name="p" value="v"/></gnomes:action>"#),
        quorum_doc("2"),
        quorum_doc("0"),
        with_declarations(129),
        with_initial("", r#"<initial><transition target="b"/></initial>"#),
        data_chart(r#"<datamodel><data id="x"/></datamodel>"#, ""),
        row_bound_chart(false),
        row_bound_chart(true),
        entry_bound_chart(false),
        raise_inside_ifs(32),
        raise_inside_ifs(33),
        format!(r#"<!DOCTYPE scxml><scxml xmlns="{NS}"><state id="a"/></scxml>"#),
        "<scxml".to_string(),
    ]);
    let limits = [
        InputLimits::default(),
        InputLimits::default()
            .with_max_states(3)
            .with_max_depth(Depth::new(5).expect("a depth")),
    ];
    for xml in &documents {
        assert_eq!(
            parse_xml(xml),
            parse_xml_with(xml, &XmlOptions::default()).map(|parsed| parsed.chart),
            "{xml}"
        );
        for limits in &limits {
            let read = parse_xml_with(xml, &XmlOptions::untrusted(limits.clone()))
                .and_then(|parsed| check(&parsed.chart, limits).map(|()| parsed.chart));
            assert_eq!(parse_untrusted(xml, limits), read, "{xml}");
        }
    }
}

#[test]
fn an_over_deep_document_is_refused_by_depth_and_an_over_large_one_by_limit() {
    let limits = InputLimits::default();
    let deep = limits.max_depth().get() + 1;
    let result = parse_untrusted(&chain(deep), &limits);
    assert!(
        matches!(&result, Err(ScxmlError::DepthLimitExceeded { limit, .. }) if *limit == deep - 1),
        "{result:?}"
    );

    let xml = chain(1);
    let limit = xml.len() - 1;
    assert_eq!(
        parse_untrusted(&xml, &limits.clone().with_max_input_bytes(limit)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit,
            actual: limit + 1
        })
    );
    assert!(parse_untrusted(&xml, &limits.with_max_input_bytes(xml.len())).is_ok());
}

#[test]
fn counts_are_refused_by_limit_with_the_count_met() {
    // Three states, two transitions, two actions.
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="a">
  <state id="a"><onentry><log label="x"/></onentry><transition event="go" target="b"/></state>
  <state id="b"><onentry><log label="y"/></onentry><transition event="go" target="c"/></state>
  <final id="c"/>
</scxml>"#
    );
    let defaults = InputLimits::default();
    assert!(parse_untrusted(&xml, &defaults).is_ok());
    for (limits, what, limit) in [
        (defaults.clone().with_max_states(2), Limit::States, 2),
        (
            defaults.clone().with_max_transitions(1),
            Limit::Transitions,
            1,
        ),
        (defaults.clone().with_max_actions(1), Limit::Actions, 1),
    ] {
        assert_eq!(
            parse_untrusted(&xml, &limits),
            Err(ScxmlError::LimitExceeded {
                what,
                limit,
                actual: limit + 1
            }),
            "{what}"
        );
    }
}

#[test]
fn targets_over_their_bounds_are_refused_by_name() {
    let defaults = InputLimits::default();
    let two_targets = format!(
        r#"<scxml xmlns="{NS}" initial="p">
  <parallel id="p">
    <state id="r1"><state id="a"><transition event="go" target="a b"/><transition event="end" target="f"/></state></state>
    <state id="r2"><state id="b"><transition event="end" target="f"/></state></state>
  </parallel>
  <final id="f"/>
</scxml>"#
    );
    assert!(parse_untrusted(&two_targets, &defaults).is_ok());
    assert_eq!(
        parse_untrusted(
            &two_targets,
            &defaults.clone().with_max_targets_per_transition(1)
        ),
        Err(ScxmlError::LimitExceeded {
            what: Limit::TransitionTargets,
            limit: 1,
            actual: 2
        })
    );
    // The chart's initial id and the two targets: three in all.
    assert_eq!(
        parse_untrusted(&two_targets, &defaults.clone().with_max_targets(2)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::Targets,
            limit: 2,
            actual: 3
        })
    );
    let initial_list = format!(
        r#"<scxml xmlns="{NS}" initial="p"><state id="p" initial="a b"><state id="a"/><state id="b"/></state></scxml>"#
    );
    assert_eq!(
        parse_untrusted(
            &initial_list,
            &defaults.clone().with_max_targets_per_transition(1)
        ),
        Err(ScxmlError::LimitExceeded {
            what: Limit::TransitionTargets,
            limit: 1,
            actual: 2
        })
    );
}

#[test]
fn an_attribute_over_its_bound_is_refused_before_it_is_normalised() {
    let value = "v".repeat(64);
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="a"><state id="a"><onentry><log label="{value}"/></onentry><transition event="go" target="f"/></state><final id="f"/></scxml>"#
    );
    let defaults = InputLimits::default();
    assert!(parse_untrusted(&xml, &defaults.clone().with_max_attribute_bytes(64)).is_ok());
    assert_eq!(
        parse_untrusted(&xml, &defaults.clone().with_max_attribute_bytes(63)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::AttributeBytes,
            limit: 63,
            actual: 64
        })
    );
    // Measured as written: five references normalise to five characters.
    let referenced = xml.replace(&value, &format!("{}{}", "&amp;".repeat(5), "v".repeat(59)));
    assert_eq!(
        parse_untrusted(&referenced, &defaults.with_max_attribute_bytes(64)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::AttributeBytes,
            limit: 64,
            actual: 84
        })
    );
}

// ── Long identifiers ───────────────────────────────────────────────────

/// An id of `len` bytes: 'a' up to byte `offset - 1`, then copies of `ch`
/// (so one of them straddles `offset`), then 'a' to the length.
fn straddling_id(len: usize, ch: char, offset: usize) -> String {
    let mut id = "a".repeat(offset - 1);
    let width = ch.len_utf8();
    while id.len() + width <= len {
        id.push(ch);
    }
    while id.len() < len {
        id.push('a');
    }
    id
}

#[test]
fn long_identifier_with_multibyte_characters_is_refused_without_panic() {
    // Previously: a panic, byte index 32 is not a char boundary.
    let id = format!("a{}", "\u{e9}".repeat(128));
    assert_eq!(id.len(), 257);
    let xml = format!(r#"<scxml xmlns="{NS}" initial="{id}"><final id="{id}"/></scxml>"#);
    assert!(untrusted_no_panic(&xml).is_err());
}

#[test]
fn long_identifiers_are_refused_in_every_position_and_width() {
    // Previously: a panic wherever the length check sliced the id inside a character.
    let positions: &[(&str, String)] = &[
        (
            "chart initial",
            format!(r#"<scxml xmlns="{NS}" initial="@"><final id="@"/></scxml>"#),
        ),
        (
            "chart name",
            format!(r#"<scxml xmlns="{NS}" initial="a" name="@"><final id="a"/></scxml>"#),
        ),
        (
            "state id",
            format!(
                r#"<scxml xmlns="{NS}" initial="a"><state id="a"><transition event="go" target="@"/></state><final id="@"/></scxml>"#
            ),
        ),
        (
            "state initial",
            format!(
                r#"<scxml xmlns="{NS}" initial="p"><state id="p" initial="@"><final id="b"/><final id="@"/></state></scxml>"#
            ),
        ),
        (
            "event",
            in_state("").replace(r#"event="go""#, r#"event="@""#),
        ),
        (
            "cond",
            in_state("").replace(r#"event="go""#, r#"event="go" cond="@""#),
        ),
        (
            "target",
            in_state("").replace(r#"target="b""#, r#"target="@""#),
        ),
        ("raise event", in_onentry(r#"<raise event="@"/>"#)),
        ("send event", in_onentry(r#"<send event="@"/>"#)),
        (
            "assign location",
            in_onentry(r#"<assign location="@" expr="1"/>"#),
        ),
        ("cancel sendid", in_onentry(r#"<cancel sendid="@"/>"#)),
        (
            "foreach item",
            in_onentry(r#"<foreach array="xs" item="@"/>"#),
        ),
        (
            "foreach index",
            in_onentry(r#"<foreach array="xs" item="i" index="@"/>"#),
        ),
        ("invoke id", in_state(r#"<invoke id="@"/>"#)),
        ("custom action name", in_onentry("<@/>")),
        (
            "data id",
            format!(
                r#"<scxml xmlns="{NS}" initial="a"><datamodel><data id="@"/></datamodel><final id="a"/></scxml>"#
            ),
        ),
    ];
    let mut failures = Vec::new();
    for (position, template) in positions {
        for len in [257, 4097] {
            for ch in ['\u{e9}', '\u{3042}', '\u{10000}'] {
                for offset in 30..=34 {
                    let id = straddling_id(len, ch, offset);
                    assert_eq!(id.len(), len);
                    let xml = template.replace('@', &id);
                    match catch_unwind(AssertUnwindSafe(|| untrusted(&xml))) {
                        Ok(Err(_)) => {}
                        Ok(Ok(_)) => failures.push(format!(
                            "{position} {len} U+{:X} {offset}: accepted",
                            ch as u32
                        )),
                        Err(_) => failures.push(format!(
                            "{position} {len} U+{:X} {offset}: panicked",
                            ch as u32
                        )),
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn custom_action_name_of_86_three_byte_characters_is_refused() {
    // Previously: parse_untrusted panicked on the start form; parse_xml dropped
    // the empty form, so it parsed through parse_untrusted.
    let name = "\u{3042}".repeat(86);
    assert_eq!(name.len(), 258);
    for form in [format!("<{name}></{name}>"), format!("<{name}/>")] {
        let xml = in_onentry(&form);
        let chart = parse_xml(&xml).expect("parse_xml reads the custom action");
        assert!(
            matches!(&state(&chart, "a").on_entry[..], [a] if matches!(&a.kind, ActionKind::Custom { name: n, .. } if *n == name)),
            "{form}"
        );
        assert!(untrusted_no_panic(&xml).is_err(), "{form}");
    }
}

/// A document with attribute slots; `slotted(i, v)` puts `v` in slot `i`
/// and the default value in every other slot.
const PIECES: &[&str] = &[
    r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version=""#,
    r#"" initial=""#,
    r#"" name=""#,
    r#"" binding=""#,
    r#""><datamodel><data id=""#,
    r#"" expr=""#,
    r#""/></datamodel><state id=""#,
    r#"" initial=""#,
    r#""><onentry><log label=""#,
    r#"" expr=""#,
    r#""/><send event=""#,
    r#"" target=""#,
    r#"" delay=""#,
    r#""/><gnomes:action name=""#,
    r#""><gnomes:param name=""#,
    r#"" value=""#,
    r#""/></gnomes:action></onentry><history id="h" type=""#,
    r#""/><state id="b"><transition event=""#,
    r#"" cond=""#,
    r#"" target=""#,
    r#"" type=""#,
    r#"" gnomes:quorum=""#,
    r#"" delay=""#,
    r#""/></state></state></scxml>"#,
];
const DEFAULTS: &[&str] = &[
    "1.0", "s", "chart", "early", "d", "1", "s", "b", "label", "x", "e", "t", "PT1S", "notify",
    "to", "ops", "shallow", "go", "ok", "b", "external", "2", "PT1M",
];

fn slotted(slot: usize, value: &str) -> String {
    let mut xml = String::new();
    for (i, piece) in PIECES.iter().enumerate() {
        xml.push_str(piece);
        if let Some(default) = DEFAULTS.get(i) {
            xml.push_str(if i == slot { value } else { default });
        }
    }
    xml
}

fn xml_escape(value: &str) -> String {
    value
        .replace('&', "&amp;")
        .replace('<', "&lt;")
        .replace('"', "&quot;")
}

proptest! {
    #[test]
    fn parse_untrusted_never_panics_on_arbitrary_attribute_values(value in any::<String>()) {
        // Previously: a panic on a long identifier with a multi-byte character at byte 32.
        prop_assert_eq!(PIECES.len(), DEFAULTS.len() + 1);
        for slot in 0..DEFAULTS.len() {
            for written in [value.clone(), xml_escape(&value)] {
                let xml = slotted(slot, &written);
                let returned = catch_unwind(AssertUnwindSafe(|| untrusted(&xml).map(|_| ())));
                prop_assert!(returned.is_ok(), "slot {slot} panicked");
            }
        }
    }
}

// ── Strict attributes ──────────────────────────────────────────────────

#[test]
fn duplicate_attribute_is_refused() {
    // Previously: parsed.
    let xml = in_state(r#"<transition event="e" target="a" target="b"/>"#);
    let err = error_text(parse_xml(&xml));
    assert!(err.contains("<transition>"), "{err}");
}

#[test]
fn unquoted_attribute_value_is_refused() {
    // Previously: parsed with the guard absent.
    let xml = in_state(r#"<transition event="e" cond=x target="b"/>"#);
    assert!(parse_xml(&xml).is_err());
}

fn quorum_doc(value: &str) -> String {
    format!(
        r#"<scxml xmlns="{NS}" xmlns:gnomes="{EXT_NS}" initial="a">
  <state id="a"><transition event="go" target="b" gnomes:quorum="{value}"/></state>
  <final id="b"/>
</scxml>"#
    )
}

#[test]
fn quorum_must_be_canonical_decimal() {
    // (as written, as the error shows it after attribute normalisation)
    let dropped_before = [
        ("3 ", "3 "),                   // no quorum
        ("3&#32;", "3 "),               // no quorum
        ("two", "two"),                 // no quorum
        ("-1", "-1"),                   // no quorum
        ("", ""),                       // no quorum
        ("4294967296", "4294967296"),   // no quorum
        ("99999999999", "99999999999"), // no quorum
    ];
    let read_as_a_number_before = [
        ("03", "03"), // Some(3)
        ("+3", "+3"), // Some(3)
        ("0", "0"),   // Some(0)
    ];
    for (written, shown) in dropped_before.iter().chain(&read_as_a_number_before) {
        assert_eq!(
            parse_xml(&quorum_doc(written)),
            Err(ScxmlError::InvalidAttribute {
                element: "transition",
                attribute: "gnomes:quorum",
                value: (*shown).into(),
            }),
            "{written:?}"
        );
    }
    for (written, quorum) in [("1", 1), ("3", 3), ("4294967295", u32::MAX)] {
        let chart = parse_xml(&quorum_doc(written)).expect(written);
        assert_eq!(state(&chart, "a").transitions[0].quorum, Some(quorum));
    }
}

#[test]
fn unknown_transition_type_is_refused() {
    // Previously: an external transition.
    let xml = in_state(r#"<transition event="e" target="b" type="intenal"/>"#);
    assert_eq!(
        parse_xml(&xml),
        Err(ScxmlError::InvalidAttribute {
            element: "transition",
            attribute: "type",
            value: "intenal".into(),
        })
    );
}

#[test]
fn unknown_history_type_is_refused() {
    // Previously: a shallow history.
    for history in [
        r#"<history id="h" type="depe"/>"#,
        r#"<history id="h" type="depe"><transition target="x"/></history>"#,
    ] {
        let xml = format!(
            r#"<scxml xmlns="{NS}" initial="p"><state id="p">{history}<state id="x"/></state></scxml>"#
        );
        assert_eq!(
            parse_xml(&xml),
            Err(ScxmlError::InvalidAttribute {
                element: "history",
                attribute: "type",
                value: "depe".into(),
            }),
            "{history}"
        );
    }
}

#[test]
fn unknown_binding_is_refused() {
    // Previously: early binding.
    let xml = format!(r#"<scxml xmlns="{NS}" initial="a" binding="lat"><final id="a"/></scxml>"#);
    assert_eq!(
        parse_xml(&xml),
        Err(ScxmlError::InvalidAttribute {
            element: "scxml",
            attribute: "binding",
            value: "lat".into(),
        })
    );
}

#[test]
fn two_transitions_on_one_edge_keep_their_own_quorum() {
    // Passed before; a consumer reads one quorum per row.
    let xml = format!(
        r#"<scxml xmlns="{NS}" xmlns:gnomes="{EXT_NS}" initial="a">
  <state id="a">
    <transition event="approve" target="b" gnomes:quorum="2"/>
    <transition event="approve" target="b" gnomes:quorum="3"/>
  </state>
  <final id="b"/>
</scxml>"#
    );
    let chart = parse_xml(&xml).unwrap();
    let quorums: Vec<_> = state(&chart, "a")
        .transitions
        .iter()
        .map(|t| t.quorum)
        .collect();
    assert_eq!(quorums, [Some(2), Some(3)]);
}

proptest! {
    #[test]
    fn values_written_by_to_xml_parse_back(
        quorum in proptest::option::of(1u32..=u32::MAX),
        internal in any::<bool>(),
        deep in any::<bool>(),
        late in any::<bool>(),
    ) {
        let mut go = Transition::new("go", "b");
        go.quorum = quorum;
        if internal {
            go.transition_type = TransitionType::Internal;
        }
        let history = State::history("h", if deep { HistoryKind::Deep } else { HistoryKind::Shallow });
        let a = { let mut s = State::atomic("a"); s.transitions = vec![go]; s };
        let parent = State::compound("p", "a", vec![history, a, State::atomic("b")]);
        let mut chart = Statechart::new("p", vec![parent]);
        chart.binding = if late { Binding::Late } else { Binding::Early };

        let parsed = parse_xml(&to_xml(&chart).unwrap()).expect("own output parses");
        prop_assert_eq!(parsed, chart);
    }
}

// ── Names ──────────────────────────────────────────────────────────────

fn hidden_transition(quote: char, ext_ns: &str, quorum: &str) -> String {
    format!(
        r#"<scxml xmlns="{NS}" xmlns:gnomes="{ext_ns}" version="1.0" initial="draft">
  <state id="draft">
    <x{quote}><!-- {quote} />
    <transition event="approve" target="approved" gnomes:quorum="{quorum}"/>
    -->
  </state>
  <final id="approved"/>
</scxml>"#
    )
}

#[test]
fn quote_in_an_element_name_is_refused() {
    // Previously: both calls returned a chart in which draft has the transition.
    for quote in ['"', '\''] {
        let xml = hidden_transition(quote, EXT_NS, "3");
        let name = format!("x{quote}><!--");
        let shown: String = name.chars().flat_map(char::escape_debug).collect();
        for err in [error_text(parse_xml(&xml)), error_text(untrusted(&xml))] {
            assert!(err.contains("is not an XML name"), "{err}");
            assert!(err.contains(&shown), "{err}");
        }
    }
}

#[test]
fn quote_in_an_element_name_with_the_other_faults_is_refused() {
    // Previously: parsed with no quorum.
    let xml = hidden_transition('"', "urn:gnomes", "3 ");
    assert!(parse_xml(&xml).is_err());
    assert!(untrusted(&xml).is_err());
}

#[test]
fn quote_in_an_element_name_cannot_hide_deep_nesting() {
    // Previously: the reader emitted 70,001 state start events and the stack overflowed.
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="draft"><state id="draft"><x'><!-- ' />{}--></state></scxml>"#,
        r#"<state id="a">"#.repeat(70_000)
    );
    assert!(xml.len() < InputLimits::default().max_input_bytes());
    let copy = xml.clone();
    assert!(on_small_stack(move || parse_xml(&copy).is_err()));
    assert!(on_small_stack(move || untrusted(&xml).is_err()));
}

#[test]
fn quote_in_an_attribute_name_is_refused() {
    let xml = format!(r#"<scxml xmlns="{NS}" initial="s"><state id="s" a"b="1"/></scxml>"#);
    assert!(parse_xml(&xml).is_err());
}

#[test]
fn element_name_over_256_bytes_is_refused_in_the_untrusted_path() {
    // Previously: the empty form was dropped in <onentry> and skipped in a
    // state, so parse_untrusted accepted both.
    for name in ["e".repeat(300), "\u{3042}".repeat(86)] {
        let too_long = Err(ScxmlError::LimitExceeded {
            what: Limit::NameBytes,
            limit: 256,
            actual: name.len(),
        });
        let in_a_state = in_state(&format!("<{name}/>"));
        assert_eq!(untrusted_no_panic(&in_a_state), too_long);
        assert!(parse_xml(&in_a_state).is_ok());

        let as_an_action = in_onentry(&format!("<{name}/>"));
        assert_eq!(untrusted_no_panic(&as_an_action), too_long);
        let chart = parse_xml(&as_an_action).unwrap();
        assert!(matches!(
            &state(&chart, "a").on_entry[..],
            [a] if matches!(&a.kind, ActionKind::Custom { name: n, .. } if *n == name)
        ));
    }
}

#[test]
fn attribute_name_over_256_bytes_is_refused_in_the_untrusted_path() {
    // Previously: the attribute was ignored and the document accepted.
    for name in [
        "a".repeat(300),
        "\u{e9}".repeat(129),
        "\u{3042}".repeat(86),
        "\u{10000}".repeat(65),
    ] {
        assert!(name.len() > 256);
        let xml = format!(
            r#"<scxml xmlns="{NS}" initial="a"><state id="a" {name}="1"><transition event="go" target="b"/></state><final id="b"/></scxml>"#
        );
        assert_eq!(
            untrusted_no_panic(&xml),
            Err(ScxmlError::LimitExceeded {
                what: Limit::NameBytes,
                limit: 256,
                actual: name.len(),
            })
        );
    }
}

// ── Namespaces ─────────────────────────────────────────────────────────

#[test]
fn document_without_namespace_declaration_parses() {
    let body = r#" initial="a"><state id="a"><transition event="go" target="b"/></state><final id="b"/></scxml>"#;
    let with = parse_xml(&format!(r#"<scxml xmlns="{NS}"{body}"#)).unwrap();
    let without = parse_xml(&format!("<scxml{body}")).unwrap();
    assert_eq!(with, without);
}

#[test]
fn prefixed_scxml_namespace_parses() {
    // Previously: "no <scxml> root element found".
    let xml = format!(r#"<sc:scxml xmlns:sc="{NS}" initial="a"><sc:state id="a"/></sc:scxml>"#);
    let chart = parse_xml(&xml).unwrap();
    assert_eq!(chart.states.len(), 1);
    assert_eq!(chart.states[0].id, "a");
}

#[test]
fn default_namespace_other_than_scxml_is_refused() {
    // Previously: parsed.
    let xml = r#"<scxml xmlns="http://example.com/other" initial="a"><state id="a"/></scxml>"#;
    assert_eq!(
        parse_xml(xml),
        Err(ScxmlError::UnexpectedElement {
            element: "scxml".into(),
            namespace: Some("http://example.com/other".into()),
            parent: None,
            state: None,
        })
    );
}

#[test]
fn scxml_must_be_the_document_element() {
    // Previously: parsed.
    let xml =
        format!(r#"<wrapper><scxml xmlns="{NS}" initial="a"><state id="a"/></scxml></wrapper>"#);
    assert_eq!(
        parse_xml(&xml),
        Err(ScxmlError::UnexpectedElement {
            element: "wrapper".into(),
            namespace: None,
            parent: None,
            state: None,
        })
    );
}

#[test]
fn quorum_is_matched_by_namespace_not_prefix() {
    // Previously: None.
    let xml = format!(
        r#"<scxml xmlns="{NS}" xmlns:q="{EXT_NS}" initial="a"><state id="a"><transition event="go" target="b" q:quorum="3"/></state><final id="b"/></scxml>"#
    );
    let chart = parse_xml(&xml).unwrap();
    assert_eq!(state(&chart, "a").transitions[0].quorum, Some(3));
}

#[test]
fn an_undeclared_extension_prefix_is_refused() {
    // Previously: both read, the prefix honoured without a declaration.
    for (xml, written) in [
        (
            format!(
                r#"<scxml xmlns="{NS}" initial="a"><state id="a"><transition event="go" target="b" gnomes:quorum="2"/></state><final id="b"/></scxml>"#
            ),
            "undeclared namespace prefix 'gnomes' on attribute gnomes:quorum of <transition>",
        ),
        (
            format!(
                r#"<scxml xmlns="{NS}" initial="a"><state id="a"><onentry><gnomes:action name="n"/></onentry><transition event="go" target="b"/></state><final id="b"/></scxml>"#
            ),
            "undeclared namespace prefix 'gnomes' on <gnomes:action>",
        ),
    ] {
        for read in [parse_xml(&xml), untrusted(&xml)] {
            assert!(
                matches!(&read, Err(ScxmlError::Xml(text)) if text.starts_with(written)),
                "{read:?}"
            );
        }
    }
}

#[test]
fn the_extension_prefix_may_name_another_namespace() {
    // Previously: refused, the prefix reserved for the extension.
    let xml = quorum_doc("3").replace(EXT_NS, "urn:gnomes");
    for read in [parse_xml(&xml), untrusted(&xml)] {
        let chart = read.expect("the prefix is an ordinary one");
        assert_eq!(state(&chart, "a").transitions[0].quorum, None);
    }
    assert_eq!(
        parse_xml_with(&xml, &XmlOptions::default())
            .unwrap()
            .warnings,
        [scxml::Warning::SkippedAttribute {
            element: "transition".into(),
            attribute: "gnomes:quorum".into(),
            state: Some("a".into()),
        }]
    );
}

#[test]
fn other_undeclared_prefix_is_refused() {
    // Previously: the attribute was ignored, the element dropped.
    for xml in [
        in_state(r#"<transition event="e" target="b" foo:bar="1"/>"#),
        in_onentry("<foo:thing/>"),
    ] {
        let err = error_text(parse_xml(&xml));
        assert!(err.contains("'foo'"), "{err}");
    }
}

fn custom_names(actions: &[scxml::Action]) -> Vec<String> {
    actions
        .iter()
        .map(|a| match &a.kind {
            ActionKind::Custom { name, .. } => name.to_string(),
            other => panic!("expected a custom action, got {other:?}"),
        })
        .collect()
}

#[test]
fn unknown_scxml_element_in_executable_content_is_a_custom_action_in_both_forms() {
    // Previously: the empty form was dropped.
    let chart = parse_xml(&in_onentry("<notify/><notify></notify>")).unwrap();
    assert_eq!(
        custom_names(&state(&chart, "a").on_entry),
        ["notify", "notify"]
    );
}

#[test]
fn foreign_element_in_executable_content_keeps_its_qualified_name() {
    // Previously: dropped (empty form).
    let chart = parse_xml(&in_onentry(r#"<my:notify xmlns:my="urn:my"/>"#)).unwrap();
    assert_eq!(custom_names(&state(&chart, "a").on_entry), ["my:notify"]);
}

#[test]
fn content_after_the_document_element() {
    // Previously: all accepted.
    let base = format!(r#"<scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>"#);
    for tail in [
        "<!-- trailing -->",
        "<?trailing pi?>",
        "\n",
        "\n<!-- a -->\n<?b c?>\n",
    ] {
        assert!(parse_xml(&format!("{base}{tail}")).is_ok(), "{tail:?}");
    }
    for tail in ["trailing text", r#"<state id="z"/>"#] {
        assert!(parse_xml(&format!("{base}{tail}")).is_err(), "{tail:?}");
    }
}

#[test]
fn two_quorum_attributes_through_two_prefixes_are_refused() {
    let xml = format!(
        r#"<scxml xmlns="{NS}" xmlns:gnomes="{EXT_NS}" xmlns:q="{EXT_NS}" initial="a"><state id="a"><transition event="go" target="b" gnomes:quorum="2" q:quorum="3"/></state><final id="b"/></scxml>"#
    );
    assert!(parse_xml(&xml).is_err());
}

#[test]
fn a_misspelt_extension_attribute_is_kept_and_a_quorum_on_a_state_refused() {
    // Previously: the misspelt attribute was refused in the untrusted path as
    // UnexpectedAttribute and skipped by parse_xml. It is now kept, as any
    // extension attribute of a transition the reader does not interpret: the
    // library cannot know a consumer's names, and a consumer refuses the
    // ones it does not know. The crate's own `quorum` on a state stays
    // refused in the untrusted path and skipped by parse_xml.
    let misspelt = in_state("").replace(r#"target="b""#, r#"target="b" gnomes:quorom="2""#);
    let kept = [scxml::model::statechart::Extension {
        name: "quorom".into(),
        value: "2".into(),
    }];
    for chart in [untrusted(&misspelt).unwrap(), parse_xml(&misspelt).unwrap()] {
        let go = &state(&chart, "a").transitions[0];
        assert_eq!(go.quorum, None);
        assert_eq!(go.extensions, kept);
    }
    let on_a_state =
        in_state("").replace(r#"<state id="a">"#, r#"<state id="a" gnomes:quorum="2">"#);
    assert_eq!(
        untrusted(&on_a_state),
        Err(ScxmlError::UnexpectedAttribute {
            element: "state".into(),
            attribute: "gnomes:quorum".into(),
            state: Some("a".into()),
        })
    );
    let chart = parse_xml(&on_a_state).unwrap();
    assert!(state(&chart, "a").extensions.is_empty());
    assert_eq!(state(&chart, "a").transitions[0].quorum, None);
}

fn with_declarations(count: usize) -> String {
    let declarations: String = (1..=count)
        .map(|i| format!(r#" xmlns:p{i}="urn:p{i}""#))
        .collect();
    in_state("").replace(
        r#"<state id="a">"#,
        &format!(r#"<state id="a"{declarations}>"#),
    )
}

#[test]
fn more_than_128_namespace_declarations_are_refused() {
    // Previously: the 129 parsed.
    let many = with_declarations(129);
    let too_many = Err(ScxmlError::LimitExceeded {
        what: Limit::NamespaceBindings,
        limit: 128,
        actual: 129,
    });
    assert_eq!(parse_xml(&many), too_many);
    assert_eq!(untrusted_no_panic(&many), too_many);
    let few = with_declarations(20);
    assert!(parse_xml(&few).is_ok());
    assert!(untrusted_no_panic(&few).is_ok());
}

#[test]
fn unknown_element_nested_past_the_reader_limit_is_refused() {
    // Previously: the element was skipped and the document parsed.
    let xml = in_state(&format!(
        "{}{}",
        "<x>".repeat(70_000),
        "</x>".repeat(70_000)
    ));
    assert!(xml.len() < InputLimits::default().max_input_bytes());
    let too_deep = Err(ScxmlError::LimitExceeded {
        what: Limit::ElementNesting,
        limit: 65_535,
        actual: 65_536,
    });
    let copy = xml.clone();
    assert_eq!(
        on_small_stack(move || parse_xml(&copy).map(|_| ())),
        too_deep
    );
    assert_eq!(
        on_small_stack(move || untrusted(&xml).map(|_| ())),
        too_deep
    );
}

// ── <initial> ──────────────────────────────────────────────────────────

fn with_initial(parent_attrs: &str, initial: &str) -> String {
    format!(
        r#"<scxml xmlns="{NS}" initial="p">
  <state id="p"{parent_attrs}>
    {initial}
    <state id="a"><transition event="done" target="end"/></state>
    <state id="b"><transition event="back" target="a"/></state>
  </state>
  <final id="end"/>
</scxml>"#
    )
}

#[test]
fn initial_element_names_the_default_child() {
    // Previously: initial None, so entry went to the first child.
    let xml = with_initial("", r#"<initial><transition target="b"/></initial>"#);
    let chart = parse_xml(&xml).unwrap();
    assert_eq!(state(&chart, "p").initial, ["b"]);
    let checked = untrusted(&xml).unwrap();
    assert_eq!(state(&checked, "p").initial, ["b"]);
    let again = parse_xml(&to_xml(&chart).unwrap()).unwrap();
    assert_eq!(state(&again, "p").initial, ["b"]);
}

#[test]
fn initial_element_and_attribute_together_are_refused() {
    assert_eq!(
        parse_xml(&with_initial(
            r#" initial="a""#,
            r#"<initial><transition target="b"/></initial>"#,
        )),
        Err(ScxmlError::UnexpectedAttribute {
            element: "state".into(),
            attribute: "initial".into(),
            state: Some("p".into()),
        })
    );
}

#[test]
fn initial_transition_with_event_or_cond_is_refused() {
    for (transition, attribute) in [
        (r#"<transition event="e" target="b"/>"#, "event"),
        (r#"<transition cond="ok" target="b"/>"#, "cond"),
    ] {
        assert_eq!(
            parse_xml(&with_initial(
                "",
                &format!("<initial>{transition}</initial>"),
            )),
            Err(ScxmlError::UnexpectedAttribute {
                element: "transition".into(),
                attribute: attribute.into(),
                state: Some("p".into()),
            })
        );
    }
}

#[test]
fn initial_transition_content_is_read() {
    // Previously: refused, and before that skipped with the element.
    let xml = with_initial(
        "",
        r#"<initial><transition target="b"><log label="x"/></transition></initial>"#,
    );
    let chart = parse_xml(&xml).unwrap();
    let p = state(&chart, "p");
    assert_eq!(p.initial, ["b"]);
    assert!(
        matches!(&p.initial_actions[..], [a] if matches!(&a.kind, ActionKind::Log { label: Some(l), .. } if l == "x")),
        "{:?}",
        p.initial_actions
    );
    assert!(untrusted(&xml).is_ok());
    assert_eq!(
        parse_untrusted(&xml, &InputLimits::default().with_max_actions(0)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::Actions,
            limit: 0,
            actual: 1,
        })
    );
}

#[test]
fn initial_element_without_transition_is_refused() {
    for initial in ["<initial/>", "<initial></initial>"] {
        assert_eq!(
            parse_xml(&with_initial("", initial)),
            Err(ScxmlError::MissingElement {
                element: "transition",
                parent: "initial",
                state: Some("p".into()),
            })
        );
    }
}

/// A chart whose state `p` holds a parallel state `q` of two regions, with
/// `attrs` on `p` and `initial` as its first child.
fn regions(attrs: &str, initial: &str) -> String {
    format!(
        r#"<scxml xmlns="{NS}" initial="p"><state id="p"{attrs}>{initial}<parallel id="q"><state id="r1"><state id="a1"/><state id="a2"/></state><state id="r2"><state id="b1"/><state id="b2"/></state></parallel></state></scxml>"#
    )
}

#[test]
fn initial_lists_keep_every_id() {
    // Previously: an initial of several ids was refused, by attribute and by element.
    let chart_level = format!(
        r#"<scxml xmlns="{NS}" initial="a2 b2"><parallel id="q"><state id="r1"><state id="a1"/><state id="a2"/></state><state id="r2"><state id="b1"/><state id="b2"/></state></parallel></scxml>"#
    );
    assert_eq!(parse_xml(&chart_level).unwrap().initial, ["a2", "b2"]);
    for xml in [
        regions(r#" initial=" a2  b2 ""#, ""),
        regions("", r#"<initial><transition target="a2&#9;b2"/></initial>"#),
    ] {
        let chart = parse_xml(&xml).unwrap();
        assert_eq!(state(&chart, "p").initial, ["a2", "b2"], "{xml}");
    }
    // The second child and a deep descendant.
    for (target, expected) in [("b", ["b"]), ("deep", ["deep"])] {
        let xml = format!(
            r#"<scxml xmlns="{NS}" initial="p"><state id="p"><initial><transition target="{target}"/></initial><state id="a"><state id="deep"/></state><state id="b"/></state></scxml>"#
        );
        assert_eq!(state(&parse_xml(&xml).unwrap(), "p").initial, expected);
    }
}

#[test]
fn malformed_initial_forms_are_typed() {
    let unexpected = |element: &str, namespace: Option<&str>, parent: &str| {
        Err(ScxmlError::UnexpectedElement {
            element: element.into(),
            namespace: namespace.map(Into::into),
            parent: Some(parent.into()),
            state: Some("p".into()),
        })
    };
    let initial = |content: &str| with_initial("", &format!("<initial>{content}</initial>"));
    let cases = [
        (
            with_initial(
                "",
                r#"<initial><transition target="a"/></initial><initial><transition target="b"/></initial>"#,
            ),
            unexpected("initial", Some(NS), "state"),
        ),
        (
            initial(r#"<transition target="a"/><transition target="b"/>"#),
            unexpected("transition", Some(NS), "initial"),
        ),
        (
            initial(r#"<raise event="e"/>"#),
            unexpected("raise", Some(NS), "initial"),
        ),
        (
            initial(r#"<f:x xmlns:f="urn:f"/>"#),
            unexpected("f:x", Some("urn:f"), "initial"),
        ),
        (
            initial("<transition/>"),
            Err(ScxmlError::MissingAttribute {
                element: "transition",
                attribute: "target",
            }),
        ),
        (
            initial(r#"<transition target=" "/>"#),
            Err(ScxmlError::MissingAttribute {
                element: "transition",
                attribute: "target",
            }),
        ),
    ];
    for (xml, expected) in cases {
        assert_eq!(parse_xml(&xml), expected, "{xml}");
    }
}

#[test]
fn an_initial_on_a_state_that_takes_none_is_refused_at_the_read() {
    // Previously: the attribute on <parallel> and <final> and on a state
    // without children was read and left to validation, and <initial> in
    // <parallel> was refused as text.
    let not_allowed = |id: &str| Err(ScxmlError::InitialNotAllowed(id.into()));
    let documents = [
        (
            format!(
                r#"<scxml xmlns="{NS}" initial="q"><parallel id="q" initial="r1"><state id="r1"/><state id="r2"/></parallel></scxml>"#
            ),
            "q",
        ),
        (
            format!(r#"<scxml xmlns="{NS}" initial="f"><final id="f" initial="x"/></scxml>"#),
            "f",
        ),
        (
            format!(r#"<scxml xmlns="{NS}" initial="s"><state id="s" initial="x"/></scxml>"#),
            "s",
        ),
        (
            format!(
                r#"<scxml xmlns="{NS}" initial="s"><state id="s"><initial><transition target="x"/></initial></state></scxml>"#
            ),
            "s",
        ),
        (
            format!(
                r#"<scxml xmlns="{NS}" initial="q"><parallel id="q"><initial><transition target="r1"/></initial><state id="r1"/><state id="r2"/></parallel></scxml>"#
            ),
            "q",
        ),
    ];
    for (xml, id) in documents {
        assert_eq!(parse_xml(&xml), not_allowed(id), "{xml}");
        assert_eq!(untrusted(&xml), not_allowed(id), "{xml}");
    }
}

#[test]
fn a_document_without_a_chart_initial_reads_an_empty_list() {
    // Previously: the reader filled in the first top-level state.
    let xml = format!(
        r#"<scxml xmlns="{NS}"><state id="first"><transition event="go" target="second"/></state><final id="second"/></scxml>"#
    );
    let chart = parse_xml(&xml).unwrap();
    assert!(chart.initial.is_empty(), "{:?}", chart.initial);
    assert_eq!(validate(&chart), Ok(()));
    assert!(untrusted(&xml).is_ok());
    // A document with no state is left to validation.
    let empty = parse_xml(&format!(r#"<scxml xmlns="{NS}"/>"#)).unwrap();
    assert_eq!(
        validate(&empty),
        Err(ScxmlError::InvalidInitial(String::new()))
    );
}

/// The `initial` values written with whitespace around one id: before it,
/// after it, and on a line of its own.
const PADDED_INITIALS: [&str; 3] = [" a", "a ", "\n      a\n    "];

#[test]
fn initial_attribute_with_surrounding_whitespace_names_one_id() {
    // Previously: the value was kept with its whitespace, so validate
    // returned InvalidInitial for the chart and CompoundNoInitial for the state.
    for padded in PADDED_INITIALS {
        let chart_level = format!(
            r#"<scxml xmlns="{NS}" initial="{padded}"><state id="a"><transition event="go" target="b"/></state><final id="b"/></scxml>"#
        );
        let chart = parse_xml(&chart_level).unwrap();
        assert_eq!(chart.initial, ["a"], "{padded:?}");
        assert_eq!(validate(&chart), Ok(()), "{padded:?}");

        let state_level = format!(
            r#"<scxml xmlns="{NS}" initial="p"><state id="p" initial="{padded}"><state id="a"><transition event="go" target="b"/></state><state id="b"><transition event="done" target="end"/></state></state><final id="end"/></scxml>"#
        );
        let chart = parse_xml(&state_level).unwrap();
        assert_eq!(state(&chart, "p").initial, ["a"], "{padded:?}");
        assert_eq!(validate(&chart), Ok(()), "{padded:?}");
        assert!(untrusted(&state_level).is_ok(), "{padded:?}");
    }
}

#[test]
fn initial_attribute_without_an_id_is_refused() {
    // Previously: parsed, and left to validation as an id of spaces or of nothing.
    for empty in ["", "   ", "\n"] {
        // The value as XML reads it: a line feed normalises to a space.
        let value = empty.replace('\n', " ");
        let chart_level =
            format!(r#"<scxml xmlns="{NS}" initial="{empty}"><final id="a"/></scxml>"#);
        assert_eq!(
            parse_xml(&chart_level),
            Err(ScxmlError::InvalidAttribute {
                element: "scxml",
                attribute: "initial",
                value: value.clone(),
            }),
            "{empty:?}"
        );
        assert_eq!(
            parse_xml(&with_initial(&format!(r#" initial="{empty}""#), "")),
            Err(ScxmlError::InvalidAttribute {
                element: "state",
                attribute: "initial",
                value,
            }),
            "{empty:?}"
        );
    }
}

#[test]
fn padded_state_id_is_read_without_its_whitespace() {
    // Previously: the id kept its spaces, so no target or initial could name it.
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="a">
  <state id="
    a
  "><transition event="go" target="b"/></state>
  <final id=" b "/>
</scxml>"#
    );
    let chart = parse_xml(&xml).unwrap();
    let ids: Vec<&str> = chart.states.iter().map(|s| s.id.as_str()).collect();
    assert_eq!(ids, ["a", "b"]);
    assert_eq!(validate(&chart), Ok(()));
    assert!(untrusted(&xml).is_ok());
}

#[test]
fn state_id_that_is_empty_or_holds_whitespace_is_refused() {
    // Previously: parsed; an id holding a space could never be targeted.
    for (element, id) in [("state", "a b"), ("final", "  "), ("state", "")] {
        let xml = format!(
            r#"<scxml xmlns="{NS}" initial="x"><state id="x"><transition event="go" target="x"/></state><{element} id="{id}"/></scxml>"#
        );
        assert_eq!(
            parse_xml(&xml),
            Err(ScxmlError::InvalidAttribute {
                element,
                attribute: "id",
                value: id.into(),
            }),
            "{id:?}"
        );
    }
    let history = format!(
        r#"<scxml xmlns="{NS}" initial="p"><state id="p"><history id="h 1"/><state id="a"/></state></scxml>"#
    );
    assert_eq!(
        parse_xml(&history),
        Err(ScxmlError::InvalidAttribute {
            element: "history",
            attribute: "id",
            value: "h 1".into(),
        })
    );
    let data = format!(
        r#"<scxml xmlns="{NS}" initial="a"><datamodel><data id="d 1"/></datamodel><final id="a"/></scxml>"#
    );
    assert_eq!(
        parse_xml(&data),
        Err(ScxmlError::InvalidAttribute {
            element: "data",
            attribute: "id",
            value: "d 1".into(),
        })
    );
}

#[test]
fn initial_element_may_name_a_deeper_descendant() {
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="p">
  <state id="p">
    <initial><transition target="c"/></initial>
    <state id="a"><state id="c"/></state>
  </state>
</scxml>"#
    );
    let chart = parse_xml(&xml).unwrap();
    assert_eq!(state(&chart, "p").initial, ["c"]);
}

// ── Script text ────────────────────────────────────────────────────────

fn script_content(xml: &str) -> String {
    let chart = parse_xml(xml).unwrap();
    match &state(&chart, "a").on_entry[..] {
        [action] => match &action.kind {
            ActionKind::Script { content } => content.to_string(),
            other => panic!("expected a script, got {other:?}"),
        },
        other => panic!("expected one action, got {other:?}"),
    }
}

#[test]
fn script_text_keeps_entity_references() {
    // Previously: the operators were gone and the pieces joined.
    let xml = in_onentry("<script>if (a &lt; b &amp;&amp; c) run()</script>");
    assert_eq!(script_content(&xml), "if (a < b && c) run()");
}

#[test]
fn script_text_keeps_character_references_cdata_and_inner_whitespace() {
    let xml = in_onentry(
        "<script>\n  x &#60; y;   <![CDATA[if (a < b) { go(); }]]>  &#x3E; z\n</script>",
    );
    assert_eq!(script_content(&xml), "x < y;   if (a < b) { go(); }  > z");
}

#[test]
fn unknown_entity_in_script_is_refused() {
    let xml = in_onentry("<script>a&nbsp;b</script>");
    assert!(parse_xml(&xml).is_err());
}

// ── Data models ────────────────────────────────────────────────────────

const DATA_BLOCKS: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" initial="s">
  <datamodel><data id="x" expr="1"/></datamodel>
  <datamodel><data id="y" expr="2"/></datamodel>
  <state id="s"><datamodel><data id="z" expr="1"/></datamodel></state>
</scxml>"#;

fn data_ids(chart: &Statechart) -> Vec<&str> {
    chart
        .datamodel
        .items
        .iter()
        .map(|d| d.id.as_str())
        .collect()
}

#[test]
fn datamodel_blocks_are_collected_in_document_order() {
    // Previously: [y], then [x, y, z] in the chart's list.
    let chart = parse_xml(DATA_BLOCKS).unwrap();
    assert_eq!(data_ids(&chart), ["x", "y"]);
    let s: Vec<&str> = state(&chart, "s")
        .datamodel
        .items
        .iter()
        .map(|d| d.id.as_str())
        .collect();
    assert_eq!(s, ["z"]);
}

#[test]
fn a_state_keeps_its_own_data_model() {
    // Previously: the item joined the chart's data model.
    let xml = data_chart("", r#"<datamodel><data id="z"/></datamodel>"#);
    let chart = parse_xml(&xml).unwrap();
    assert!(chart.datamodel.items.is_empty());
    assert_eq!(
        state(&chart, "s").datamodel.items,
        [scxml::DataItem::new("z")]
    );
    assert!(untrusted(&xml).is_ok());
}

#[test]
fn inline_data_content_is_kept() {
    // Previously: the content was skipped and the value None.
    let content = |data: &str| {
        let chart = parse_xml(&data_chart(&format!("<datamodel>{data}</datamodel>"), "")).unwrap();
        chart.datamodel.items[0].value.clone()
    };
    assert_eq!(
        content(r#"<data id="x">{"a":1}</data>"#),
        Some(scxml::DataValue::Content(r#"{"a":1}"#.into()))
    );
    // As written: markup kept, references not replaced.
    assert_eq!(
        content(r#"<data id="x"><v n="1"/>a&amp;b</data>"#),
        Some(scxml::DataValue::Content(r#"<v n="1"/>a&amp;b"#.into()))
    );
    assert_eq!(content("<data id=\"x\">\n  </data>"), None);
    // One of expr, src and content.
    for (data, attribute) in [
        (r#"<data id="x" expr="1">2</data>"#, "expr"),
        (r#"<data id="x" src="f.json">2</data>"#, "src"),
        (r#"<data id="x" expr="1" src="f.json"/>"#, "src"),
    ] {
        let xml = data_chart(&format!("<datamodel>{data}</datamodel>"), "");
        assert_eq!(
            parse_xml(&xml),
            Err(ScxmlError::UnexpectedAttribute {
                element: "data".into(),
                attribute: attribute.into(),
                state: None,
            }),
            "{data}"
        );
    }
}

/// A chart whose data list holds `blocks` (chart-level `<datamodel>` blocks
/// first, then `state` for the `<datamodel>` inside state `s`).
fn data_chart(blocks: &str, state: &str) -> String {
    format!(
        r#"<scxml xmlns="{NS}" initial="s">{blocks}<state id="s">{state}<transition event="go" target="f"/></state><final id="f"/></scxml>"#
    )
}

#[test]
fn data_id_declared_twice_is_refused_at_the_parse() {
    // Previously: parse_xml kept both items, and only validate refused the chart.
    // A data id is declared once in the document: equal ids in one block,
    // in two top-level blocks, or in the chart's block and a state's are
    // refused.
    let cases = [
        data_chart(
            r#"<datamodel><data id="x"/><data id="x" expr="2"/></datamodel>"#,
            "",
        ),
        data_chart(
            r#"<datamodel><data id="x"/></datamodel><datamodel><data id=" x "/></datamodel>"#,
            "",
        ),
        data_chart(
            r#"<datamodel><data id="x"/></datamodel>"#,
            r#"<datamodel><data id="x"/></datamodel>"#,
        ),
    ];
    for (xml, state) in cases.iter().zip([None, None, Some("s".to_string())]) {
        let repeated = Err(ScxmlError::DuplicateId {
            kind: scxml::IdKind::Data,
            state,
            transition: None,
            id: "x".into(),
        });
        assert_eq!(parse_xml(xml), repeated, "{xml}");
        assert_eq!(untrusted(xml), repeated, "{xml}");
    }
    // The id in the message is cut, as every quoted input is.
    let written = "d".repeat(500);
    let xml = data_chart(
        &format!(r#"<datamodel><data id="{written}"/><data id="{written}"/></datamodel>"#),
        "",
    );
    let err = error_text(parse_xml(&xml));
    assert!(err.starts_with("duplicate data id"), "{err}");
    assert!(err.chars().count() < 200, "{err}");
    // And escaped: a C1 control, which XML 1.0 allows and no id holds, is
    // refused in the id before the repeat, its message showing it escaped.
    // The reader refuses a reference to a C0 control such as ESC.
    let written = format!("d&#133;{}", "d".repeat(500));
    let xml = data_chart(
        &format!(r#"<datamodel><data id="{written}"/><data id="{written}"/></datamodel>"#),
        "",
    );
    let err = error_text(parse_xml(&xml));
    assert!(err.starts_with("data item id"), "{err}");
    assert!(
        !err.contains('\u{85}') && err.chars().count() < 200,
        "{err}"
    );
    // Distinct ids still parse.
    let distinct = data_chart(r#"<datamodel><data id="x"/><data id="y"/></datamodel>"#, "");
    assert_eq!(validate(&parse_xml(&distinct).unwrap()), Ok(()));
}

#[test]
fn collected_data_survives_the_xml_round_trip() {
    // The chart's own data; a state's data is the writer's to keep.
    let chart = parse_xml(DATA_BLOCKS).unwrap();
    let again = parse_xml(&to_xml(&chart).unwrap()).unwrap();
    assert_eq!(data_ids(&again), ["x", "y"]);
}

// ── Send, invoke, done data and the vocabulary ────────────────────────

/// The one action of state `a`'s entry in `in_onentry(body)`.
fn entry_action(body: &str) -> ActionKind {
    let chart = parse_xml(&in_onentry(body)).unwrap_or_else(|e| panic!("{body}: {e}"));
    state(&chart, "a").on_entry[0].kind.clone()
}

#[test]
fn a_send_is_read_attribute_for_attribute() {
    // Previously: id, type, delayexpr, namelist and the param were not read.
    use scxml::{Content, Param, ParamValue, SendMessage, ValueOrExpr};
    assert_eq!(
        entry_action(
            r#"<send event="e" id="t1" type="x" delayexpr="d" namelist="a b"><param name="p" expr="1"/></send>"#
        ),
        ActionKind::Send {
            message: SendMessage::Event {
                event: ValueOrExpr::Value("e".into()),
                namelist: vec!["a".into(), "b".into()],
                params: vec![Param {
                    name: "p".into(),
                    value: ParamValue::Expr("1".into()),
                }],
            },
            target: None,
            send_type: Some(ValueOrExpr::Value("x".into())),
            id: Some(ValueOrExpr::Value("t1".into())),
            delay: Some(ValueOrExpr::Expr("d".into())),
        }
    );
    assert_eq!(
        entry_action(
            r#"<send idlocation="l" targetexpr="t" typeexpr="y" delay="PT1S"><content expr="c"/></send>"#
        ),
        ActionKind::Send {
            message: SendMessage::Content(Content::Expr("c".into())),
            target: Some(ValueOrExpr::Expr("t".into())),
            send_type: Some(ValueOrExpr::Expr("y".into())),
            id: Some(ValueOrExpr::Expr("l".into())),
            delay: Some(ValueOrExpr::Value("PT1S".into())),
        }
    );
    assert_eq!(
        entry_action(r#"<send eventexpr="ev"><param name="p" location="q"/></send>"#),
        ActionKind::Send {
            message: SendMessage::Event {
                event: ValueOrExpr::Expr("ev".into()),
                namelist: Vec::new(),
                params: vec![Param {
                    name: "p".into(),
                    value: ParamValue::Location("q".into()),
                }],
            },
            target: None,
            send_type: None,
            id: None,
            delay: None,
        }
    );
    assert_eq!(
        parse_xml(&in_onentry("<send/>")),
        Err(ScxmlError::MissingAttribute {
            element: "send",
            attribute: "event",
        })
    );
}

#[test]
fn an_invoke_is_read_with_its_params_and_finalize() {
    // Previously: its children were skipped, autoforward, srcexpr and idlocation not read.
    use scxml::{Invoke, InvokeData, InvokeSource, Param, ParamValue, ValueOrExpr};
    let xml = in_state(
        r#"<invoke autoforward="true" srcexpr="s" idlocation="l"><param name="p" location="q"/><finalize><log label="f"/></finalize></invoke>"#,
    );
    let chart = parse_xml(&xml).unwrap();
    let invoke: &Invoke = &state(&chart, "a").invokes[0];
    assert!(invoke.autoforward);
    assert_eq!(
        invoke.source,
        Some(InvokeSource::Src(ValueOrExpr::Expr("s".into())))
    );
    assert_eq!(invoke.id, Some(ValueOrExpr::Expr("l".into())));
    assert_eq!(
        invoke.data,
        InvokeData::Params(vec![Param {
            name: "p".into(),
            value: ParamValue::Location("q".into()),
        }])
    );
    assert!(matches!(
        &invoke.finalize[..],
        [a] if matches!(&a.kind, ActionKind::Log { label: Some(l), .. } if l == "f")
    ));
    let namelist = parse_xml(&in_state(
        r#"<invoke type="t" namelist="x y"><content>body</content></invoke>"#,
    ))
    .unwrap();
    let invoke = &state(&namelist, "a").invokes[0];
    assert_eq!(
        invoke.data,
        InvokeData::Namelist(vec!["x".into(), "y".into()])
    );
    assert_eq!(
        invoke.source,
        Some(InvokeSource::Content(scxml::Content::Inline("body".into())))
    );
    assert_eq!(
        parse_xml(&in_state(r#"<invoke autoforward="yes"/>"#)),
        Err(ScxmlError::InvalidAttribute {
            element: "invoke",
            attribute: "autoforward",
            value: "yes".into(),
        })
    );
}

#[test]
fn assign_content_done_data_and_the_chart_script_are_read() {
    // Previously: the assign content and the done data were skipped, and
    // the chart's script refused as text.
    use scxml::{Content, DoneData, Param, ParamValue};
    assert_eq!(
        entry_action(r#"<assign location="x"><v>1</v></assign>"#),
        ActionKind::Assign {
            location: "x".into(),
            value: Content::Inline("<v>1</v>".into()),
        }
    );
    let done = format!(
        r#"<scxml xmlns="{NS}" initial="f"><final id="f"><donedata><param name="p" expr="1"/><param name="q" expr="2"/></donedata></final></scxml>"#
    );
    let chart = parse_xml(&done).unwrap();
    assert_eq!(
        state(&chart, "f").donedata,
        DoneData::Params(vec![
            Param {
                name: "p".into(),
                value: ParamValue::Expr("1".into()),
            },
            Param {
                name: "q".into(),
                value: ParamValue::Expr("2".into()),
            },
        ])
    );
    let content = done.replace(
        r#"<param name="p" expr="1"/><param name="q" expr="2"/>"#,
        r#"<content expr="r"/>"#,
    );
    assert_eq!(
        state(&parse_xml(&content).unwrap(), "f").donedata,
        DoneData::Content(Content::Expr("r".into()))
    );
    let empty = done.replace(
        r#"<donedata><param name="p" expr="1"/><param name="q" expr="2"/></donedata>"#,
        "<donedata/>",
    );
    assert_eq!(
        parse_xml(&empty),
        Err(ScxmlError::MissingElement {
            element: "param",
            parent: "donedata",
            state: Some("f".into()),
        })
    );
    let script = format!(
        r#"<scxml xmlns="{NS}" initial="a" datamodel="ecmascript"><script> load(); </script><final id="a"/></scxml>"#
    );
    let chart = parse_xml(&script).unwrap();
    assert_eq!(chart.script.as_deref(), Some("load();"));
    assert_eq!(chart.datamodel_language.as_deref(), Some("ecmascript"));
    let twice = script.replace("<final", "<script>again();</script><final");
    assert_eq!(
        parse_xml(&twice),
        Err(ScxmlError::UnexpectedElement {
            element: "script".into(),
            namespace: Some(NS.into()),
            parent: Some("scxml".into()),
            state: None,
        })
    );
    for (xml, state) in [
        (
            format!(r#"<scxml xmlns="{NS}" initial="a"><script src="x"/><final id="a"/></scxml>"#),
            None,
        ),
        (in_onentry(r#"<script src="x"/>"#), Some("a".to_string())),
    ] {
        assert_eq!(
            parse_xml(&xml),
            Err(ScxmlError::UnexpectedAttribute {
                element: "script".into(),
                attribute: "src".into(),
                state,
            }),
            "{xml}"
        );
    }
}

#[test]
fn a_foreach_or_cancel_without_its_required_attribute_is_refused() {
    // Sections 4.6.2 and 6.3.1. Previously: each was read as an empty text.
    for (content, element, attribute) in [
        (r#"<foreach item="x"/>"#, "foreach", "array"),
        (r#"<foreach array="xs"/>"#, "foreach", "item"),
        (r#"<foreach array="xs"><log/></foreach>"#, "foreach", "item"),
        ("<cancel/>", "cancel", "sendid"),
    ] {
        assert_eq!(
            parse_xml(&in_onentry(content)),
            Err(ScxmlError::MissingAttribute { element, attribute }),
            "{content}"
        );
    }
    // Written and empty is the caller's to judge, and `index` is optional.
    for content in [
        r#"<foreach array="" item=""/>"#,
        r#"<foreach array="xs" item="x"/>"#,
        r#"<cancel sendid=""/>"#,
        r#"<cancel sendidexpr="last"/>"#,
    ] {
        assert!(parse_xml(&in_onentry(content)).is_ok(), "{content}");
    }
}

#[test]
fn both_of_a_pair_are_refused() {
    // Previously: the second was read or skipped.
    let attribute = |element: &str, attribute: &str| {
        Err(ScxmlError::UnexpectedAttribute {
            element: element.into(),
            attribute: attribute.into(),
            state: Some("a".into()),
        })
    };
    let element = |element: &str, parent: &str| {
        Err(ScxmlError::UnexpectedElement {
            element: element.into(),
            namespace: Some(NS.into()),
            parent: Some(parent.into()),
            state: Some("a".into()),
        })
    };
    let cases = [
        (
            in_onentry(r#"<send event="e" eventexpr="f"/>"#),
            attribute("send", "eventexpr"),
        ),
        (
            in_onentry(r#"<send eventexpr="f" event="e"/>"#),
            attribute("send", "event"),
        ),
        (
            in_onentry(r#"<send event="e" target="t" targetexpr="u"/>"#),
            attribute("send", "targetexpr"),
        ),
        (
            in_onentry(r#"<send event="e" type="t" typeexpr="u"/>"#),
            attribute("send", "typeexpr"),
        ),
        (
            in_onentry(r#"<send event="e" id="i" idlocation="l"/>"#),
            attribute("send", "idlocation"),
        ),
        (
            in_onentry(r#"<send event="e" delay="PT1S" delayexpr="d"/>"#),
            attribute("send", "delayexpr"),
        ),
        (
            in_onentry(r#"<send event="e"><content expr="c"/></send>"#),
            element("content", "send"),
        ),
        (
            in_onentry(r#"<send namelist="n"><content expr="c"/></send>"#),
            element("content", "send"),
        ),
        (
            in_onentry(r#"<send><param name="p" expr="1"/><content expr="c"/></send>"#),
            element("content", "send"),
        ),
        (
            in_onentry(r#"<send><content expr="c"/><param name="p" expr="1"/></send>"#),
            element("param", "send"),
        ),
        (
            in_onentry(r#"<send><content expr="c">text</content></send>"#),
            attribute("content", "expr"),
        ),
        (
            in_onentry(r#"<send event="e"><param name="p" expr="1" location="l"/></send>"#),
            attribute("param", "location"),
        ),
        (
            in_onentry(r#"<cancel sendid="s" sendidexpr="t"/>"#),
            attribute("cancel", "sendidexpr"),
        ),
        (
            in_onentry(r#"<assign location="x" expr="1">2</assign>"#),
            attribute("assign", "expr"),
        ),
        (
            in_state(r#"<invoke src="s" srcexpr="t"/>"#),
            attribute("invoke", "srcexpr"),
        ),
        (
            in_state(r#"<invoke type="s" typeexpr="t"/>"#),
            attribute("invoke", "typeexpr"),
        ),
        (
            in_state(r#"<invoke id="s" idlocation="t"/>"#),
            attribute("invoke", "idlocation"),
        ),
        (
            in_state(r#"<invoke src="s"><content expr="c"/></invoke>"#),
            element("content", "invoke"),
        ),
        (
            in_state(r#"<invoke namelist="n"><param name="p" expr="1"/></invoke>"#),
            element("param", "invoke"),
        ),
        (
            in_state(r#"<invoke><finalize/><finalize/></invoke>"#),
            element("finalize", "invoke"),
        ),
        (
            in_state(
                r#"<donedata><content expr="c"/></donedata><donedata><content expr="d"/></donedata>"#,
            ),
            element("donedata", "state"),
        ),
    ];
    for (xml, expected) in cases {
        assert_eq!(parse_xml(&xml), expected, "{xml}");
    }
}

#[test]
fn an_attribute_the_vocabulary_does_not_define_is_refused() {
    // Previously: all three read, the unknown attribute kept unread.
    let colour = in_state("").replace(r#"<state id="a">"#, r#"<state id="a" colour="red">"#);
    let refused = Err(ScxmlError::UnexpectedAttribute {
        element: "state".into(),
        attribute: "colour".into(),
        state: Some("a".into()),
    });
    assert_eq!(parse_xml(&colour), refused);
    assert_eq!(untrusted(&colour), refused);
    let foreign = in_state("").replace(
        r#"<state id="a">"#,
        r#"<state id="a" xmlns:q="urn:q" q:colour="red">"#,
    );
    assert!(untrusted(&foreign).is_ok());
    assert_eq!(
        parse_xml_with(&foreign, &XmlOptions::default())
            .unwrap()
            .warnings,
        [scxml::Warning::SkippedAttribute {
            element: "state".into(),
            attribute: "q:colour".into(),
            state: Some("a".into()),
        }]
    );
    let custom = in_onentry(r#"<notify to="ops"/>"#);
    assert!(parse_xml(&custom).is_ok());
    assert!(untrusted(&custom).is_ok());
    // On an action, the refusal names the state it stands in.
    assert_eq!(
        parse_xml(&in_onentry(r#"<log label="l" level="3"/>"#)),
        Err(ScxmlError::UnexpectedAttribute {
            element: "log".into(),
            attribute: "level".into(),
            state: Some("a".into()),
        })
    );
    // Every example reads.
    for xml in example_charts() {
        parse_xml(&xml).unwrap_or_else(|e| panic!("{e}"));
    }
}

#[test]
fn skipped_content_is_warned_by_name() {
    use scxml::Warning;
    let read = |xml: &str, options: &XmlOptions| {
        parse_xml_with(xml, options)
            .unwrap_or_else(|e| panic!("{xml}: {e}"))
            .warnings
    };
    let defaults = XmlOptions::default();
    // One warning per skipped element, none for what it holds.
    let skipped =
        in_state(r#"<unknown><inner q:a="1" xmlns:q="urn:q"/></unknown><q:x xmlns:q="urn:q"/>"#);
    assert_eq!(
        read(&skipped, &defaults),
        [
            Warning::SkippedElement {
                element: "unknown".into(),
                state: Some("a".into()),
            },
            Warning::SkippedElement {
                element: "q:x".into(),
                state: Some("a".into()),
            },
        ]
    );
    assert!(read(&in_state(""), &defaults).is_empty());
    // Attributes: a foreign one is warned; an extension attribute of the
    // chart is kept, and not warned; xml:space is read for script text and
    // not warned. Previously: the extension attribute was warned without
    // limits and refused with them.
    let attributes = in_state(
        r#"<onentry xml:space="preserve"><log label="l" xmlns:q="urn:q" q:level="3"/></onentry>"#,
    )
    .replace(
        r#"initial="a">"#,
        r#"initial="a" gnomes:definition-version="v7">"#,
    );
    let foreign = Warning::SkippedAttribute {
        element: "log".into(),
        attribute: "q:level".into(),
        state: Some("a".into()),
    };
    assert_eq!(read(&attributes, &defaults), std::slice::from_ref(&foreign));
    let untrusted_options = XmlOptions::untrusted(InputLimits::default());
    assert_eq!(read(&attributes, &untrusted_options), [foreign]);
    let kept = parse_xml_with(&attributes, &untrusted_options).unwrap();
    assert_eq!(
        kept.chart.extensions,
        [scxml::model::statechart::Extension {
            name: "definition-version".into(),
            value: "v7".into(),
        }]
    );
}

#[test]
fn an_event_holding_a_line_separator_is_one_token() {
    // A line separator is no XML white space, so the event is one token,
    // refused for the character, not split into two.
    let xml = in_state(r#"<transition event="a&#x2028;b" target="b"/>"#);
    let chart = parse_xml(&xml).unwrap();
    assert_eq!(
        state(&chart, "a").transitions[0].event.as_deref(),
        Some("a\u{2028}b")
    );
    let refused = untrusted(&xml);
    assert!(
        matches!(
            &refused,
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::TransitionEvent,
                fault: TextFault::Character('\u{2028}'),
                ..
            })
        ),
        "{refused:?}"
    );
}

// ── Source spans ───────────────────────────────────────────────────────

/// The line and column (from 1, the column in characters) of byte `offset`
/// of `text`, counted from the start.
fn counted(text: &str, offset: usize) -> (usize, usize) {
    let before = &text[..offset];
    let line = 1 + before.matches('\n').count();
    let column = 1 + before.rsplit('\n').next().unwrap_or("").chars().count();
    (line, column)
}

#[test]
fn spans_slice_the_source_at_each_start_tag() {
    let xml = std::fs::read_to_string("examples/settlement.scxml").unwrap();
    let parsed = parse_xml_with(&xml, &XmlOptions::default()).unwrap();
    let spans = &parsed.spans;
    let failed = spans.state_id("failed").expect("the state has a position");
    let state = spans.state(failed).unwrap();
    let at = &xml[state.offset..];
    assert!(
        at.starts_with(r#"<state id="failed""#) || at.starts_with(r#"<final id="failed""#),
        "{}",
        &at[..40.min(at.len())]
    );
    assert_eq!(counted(&xml, state.offset), (state.line, state.column));
    let chart = spans.chart().unwrap();
    assert!(xml[chart.offset..].starts_with("<scxml"));
    assert_eq!(counted(&xml, chart.offset), (chart.line, chart.column));
    // Every transition and action slices the source at its own start tag.
    for visit in parsed.chart.walk() {
        let scxml::model::Visit::Enter {
            state: node, index, ..
        } = visit
        else {
            continue;
        };
        let id = scxml::StateId::new(u32::try_from(index).unwrap());
        let span = spans.state(id).unwrap();
        assert!(xml[span.offset..].starts_with('<'), "{}", node.id);
        for i in 0..node.transitions.len() {
            let span = match spans.transition_of(id, i) {
                Some(row) => spans.transition(row),
                None => spans.history_default(id),
            }
            .unwrap();
            assert!(xml[span.offset..].starts_with("<transition"), "{}", node.id);
            assert!(xml[span.range()].ends_with('>'), "{}", node.id);
            assert_eq!(xml[span.range()].matches('>').count(), 1, "{}", node.id);
            assert_eq!(counted(&xml, span.offset), (span.line, span.column));
            assert_eq!(
                counted(&xml, span.end.offset),
                (span.end.line, span.end.column)
            );
        }
    }
}

#[test]
fn whitespace_moves_only_the_spans() {
    let xml = std::fs::read_to_string("examples/settlement.scxml").unwrap();
    let wider = xml.replace("\n", "\n\n  ");
    let a = parse_xml_with(&xml, &XmlOptions::default()).unwrap();
    let b = parse_xml_with(&wider, &XmlOptions::default()).unwrap();
    assert_eq!(a.chart, b.chart);
    assert_eq!(
        scxml::resolve(&a.chart).unwrap().fingerprint(),
        scxml::resolve(&b.chart).unwrap().fingerprint()
    );
    assert_ne!(a.spans, b.spans);
}

#[test]
fn the_span_table_counts_transitions_as_the_ir_does() {
    for xml in example_charts() {
        let parsed = parse_xml_with(&xml, &XmlOptions::default()).unwrap();
        let resolved = scxml::resolve(&parsed.chart).unwrap();
        for (index, state) in resolved.states.iter().enumerate() {
            let id = scxml::StateId::new(u32::try_from(index).unwrap());
            for (i, row) in state.transitions.iter().enumerate() {
                assert_eq!(
                    parsed.spans.transition_of(id, i),
                    Some(*row),
                    "{}",
                    state.id
                );
            }
            assert_eq!(
                parsed.spans.transition_of(id, state.transitions.len()),
                None,
                "{}",
                state.id
            );
        }
        assert_eq!(
            parsed.spans.transition(scxml::TransitionId::new(
                u32::try_from(resolved.transitions.len()).unwrap()
            )),
            None
        );
    }
    // A history state's transition is its default, not a row.
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="p"><state id="p"><history id="h"><transition target="a"/></history><state id="a"><transition event="go" target="b"/></state><state id="b"/></state></scxml>"#
    );
    let parsed = parse_xml_with(&xml, &XmlOptions::default()).unwrap();
    let h = parsed.spans.state_id("h").unwrap();
    assert_eq!(parsed.spans.transition_of(h, 0), None);
    let default = parsed.spans.history_default(h).unwrap();
    assert!(xml[default.offset..].starts_with(r#"<transition target="a""#));
    let a = parsed.spans.state_id("a").unwrap();
    assert_eq!(
        parsed.spans.transition_of(a, 0),
        Some(scxml::TransitionId::new(0))
    );
}

#[test]
fn span_of_names_the_line_of_an_unknown_target() {
    let xml = format!(
        "<scxml xmlns=\"{NS}\" initial=\"a\">\n  <state id=\"a\">\n\n\n\n\n    <transition event=\"go\" target=\"nowhere\"/>\n  </state>\n</scxml>"
    );
    let parsed = parse_xml_with(&xml, &XmlOptions::default()).unwrap();
    let error = validate(&parsed.chart).unwrap_err();
    assert_eq!(
        error,
        ScxmlError::UnknownTarget {
            state: "a".into(),
            transition: 0,
            target: "nowhere".into(),
        }
    );
    assert_eq!(scxml::validate_all(&parsed.chart)[0], error);
    let span = parsed.spans.span_of(&error).unwrap();
    assert_eq!((span.line, span.column), (7, 36));
    assert_eq!(&xml[span.range()], "nowhere");
    assert_eq!(parsed.spans.span_of(&ScxmlError::Xml("x".into())), None);
}

// ── Whitespace ─────────────────────────────────────────────────────────

#[test]
fn target_list_splits_on_xml_whitespace_only() {
    // Previously: two targets, a and b. The no-break space is no XML white
    // space, so the target is one token, `a`, U+00A0, `b`, which is no NCName.
    let xml = in_state("").replace(r#"target="b""#, "target=\"a\u{a0}b\"");
    let refused = Err(ScxmlError::UnsafeIdentifier {
        context: Field::TransitionTarget,
        state: Some("a".into()),
        transition: Some(0),
        id: "a\u{a0}b".into(),
        fault: TextFault::Character('\u{a0}'),
    });
    assert_eq!(parse_xml(&xml), refused);
    assert_eq!(untrusted(&xml), refused);
}

fn log_expr(xml: &str) -> String {
    let chart = parse_xml(xml).unwrap();
    match &state(&chart, "a").on_entry[0].kind {
        ActionKind::Log {
            expr: Some(expr), ..
        } => expr.to_string(),
        other => panic!("expected a log with an expr, got {other:?}"),
    }
}

#[test]
fn attribute_whitespace_is_normalised_with_or_without_an_ampersand() {
    // Previously: the raw value without an ampersand, the normalised one with it.
    let plain = log_expr(&in_onentry("<log expr=\"x\n\ty\"/>"));
    let with_ampersand = log_expr(&in_onentry("<log expr=\"x\n\ty&amp;\"/>"));
    assert_eq!(plain, "x  y");
    assert_eq!(with_ampersand, "x  y&");
    let references = log_expr(&in_onentry(r#"<log expr="x&#10;&#9;y"/>"#));
    assert_eq!(references, "x\n\ty");
}

// ── Custom actions ─────────────────────────────────────────────────────

#[test]
fn extension_action_form_is_read_with_params() {
    // Previously: a custom action named gnomes:action without params.
    let start = in_onentry(
        r#"<gnomes:action name="send mail"><gnomes:param name="to" value="ops"/><gnomes:param name="cc" value=""/></gnomes:action>"#,
    );
    let chart = parse_xml(&start).unwrap();
    match &state(&chart, "a").on_entry[..] {
        [action] => assert_eq!(
            action.kind,
            ActionKind::Custom {
                name: "send mail".into(),
                params: vec![("to".into(), "ops".into()), ("cc".into(), "".into())],
            }
        ),
        other => panic!("expected one action, got {other:?}"),
    }

    let empty = in_onentry(r#"<gnomes:action name="send mail"/>"#);
    let chart = parse_xml(&empty).unwrap();
    match &state(&chart, "a").on_entry[..] {
        [action] => assert_eq!(
            action.kind,
            ActionKind::Custom {
                name: "send mail".into(),
                params: Vec::new(),
            }
        ),
        other => panic!("expected one action, got {other:?}"),
    }
}

#[test]
fn empty_unknown_element_is_a_custom_action() {
    // Previously: none.
    let chart = parse_xml(&in_onentry("<notify/>")).unwrap();
    assert_eq!(custom_names(&state(&chart, "a").on_entry), ["notify"]);
}

// ── The untrusted path ─────────────────────────────────────────────────

#[test]
fn doctype_is_refused_in_any_letter_case() {
    // Previously: the first two parsed.
    let body = format!(r#"<scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>"#);
    for doctype in [
        "<!doctype x>",
        "<!DocType x>",
        r#"<!DOCTYPE x [<!ENTITY e "boom">]>"#,
    ] {
        assert_eq!(
            untrusted(&format!("{doctype}\n{body}")),
            Err(ScxmlError::ForbiddenDeclaration),
            "{doctype}"
        );
    }
}

#[test]
fn the_doctype_rule_is_the_option() {
    let body = format!(r#"<scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>"#);
    let before = format!("<!DOCTYPE scxml>{body}");
    let after = format!("{body}<!DOCTYPE scxml>");
    let accept = XmlOptions::default();
    let refuse = XmlOptions::default().with_doctype(scxml::parse::xml::Doctype::Refuse);

    assert!(parse_xml_with(&before, &accept).is_ok());
    assert_eq!(
        parse_xml_with(&before, &refuse),
        Err(ScxmlError::ForbiddenDeclaration)
    );
    let misplaced = parse_xml_with(&after, &accept);
    assert!(
        matches!(&misplaced, Err(ScxmlError::Xml(text)) if text.starts_with("a DOCTYPE declaration may only precede the document element")),
        "{misplaced:?}"
    );
    assert_eq!(
        parse_xml_with(&after, &refuse),
        Err(ScxmlError::ForbiddenDeclaration)
    );
    // The untrusted options refuse it; limits alone leave the rule as set.
    let limits = InputLimits::default();
    assert_eq!(
        parse_xml_with(&before, &XmlOptions::untrusted(limits.clone())),
        Err(ScxmlError::ForbiddenDeclaration)
    );
    assert!(parse_xml_with(&before, &accept.with_limits(limits)).is_ok());
}

#[test]
fn comment_mentioning_doctype_is_accepted() {
    // Previously: refused.
    let xml = format!(
        r#"<!-- an example: <!DOCTYPE scxml> -->
<scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>"#
    );
    assert!(untrusted(&xml).is_ok());
}

#[test]
fn plain_parse_still_accepts_a_doctype() {
    let xml = format!(r#"<!DOCTYPE scxml><scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>"#);
    assert!(parse_xml(&xml).is_ok());
}

#[test]
fn error_display_is_escaped_and_bounded() {
    // Previously: the whole id was echoed raw.
    let id = format!("a\n\u{1b}{}", "b".repeat(9_997));
    assert_eq!(id.chars().count(), 10_000);
    let check = |text: String| {
        assert!(!text.contains('\n'), "{text}");
        assert!(!text.contains('\u{1b}'), "{text}");
        assert!(text.chars().count() < 200, "{text}");
    };
    check(
        ScxmlError::DuplicateStateId {
            id: id.clone(),
            index: 0,
        }
        .to_string(),
    );
    check(
        ScxmlError::UnknownTarget {
            state: id.clone(),
            transition: 0,
            target: id.clone(),
        }
        .to_string(),
    );

    // An id with a NEL and a DEL on the final state of a region of a
    // parallel state, so that it is reachable and valid and the identifier
    // check is the one that refuses it. XML 1.0 allows both; the reader refuses a reference to a
    // C0 control such as ESC or BEL.
    let escaped = format!("a&#133;&#127;{}", "b".repeat(9_997));
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="p"><parallel id="p"><state id="r1"><final id="f"/></state><state id="r2"><final id="{escaped}"/></state></parallel></scxml>"#
    );
    let refused = untrusted(&xml);
    assert!(
        matches!(
            &refused,
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::StateId,
                fault: TextFault::Character('\u{85}'),
                ..
            })
        ),
        "{refused:?}"
    );
    let err = error_text(refused);
    assert!(!err.contains(['\u{7F}', '\u{85}']), "{err}");
    check(err);

    // With a newline as well, the parser refuses the id as a value the
    // attribute does not allow, and the refusal of an initial attribute
    // holding it names it too; both messages show it bounded.
    let written = format!("a&#10;&#133;{}", "b".repeat(9_997));
    let in_id = xml.replace(&escaped, &written);
    let refused = untrusted(&in_id);
    assert!(
        matches!(
            &refused,
            Err(ScxmlError::InvalidAttribute {
                element: "final",
                attribute: "id",
                ..
            })
        ),
        "{refused:?}"
    );
    check(error_text(refused));
    let in_initial = format!(r#"<scxml xmlns="{NS}" initial="{written}"><final id="f"/></scxml>"#);
    check(error_text(untrusted(&in_initial)));
}

#[test]
fn version_and_custom_params_are_checked() {
    // Previously: both passed.
    let version =
        format!(r#"<scxml xmlns="{NS}" version="1.0&lt;" initial="a"><final id="a"/></scxml>"#);
    assert!(untrusted(&version).is_err());
    let param = in_onentry(
        r#"<gnomes:action name="notify"><gnomes:param name="to" value="a&#127;b"/></gnomes:action>"#,
    );
    assert!(parse_xml(&param).is_ok());
    assert_eq!(
        untrusted(&param).map(|_| ()),
        Err(ScxmlError::UnsafeText {
            context: Field::CustomActionParamValue,
            state: Some("a".into()),
            transition: None,
            text: "a\u{7f}b".into(),
            fault: TextFault::Character('\u{7f}'),
        })
    );
}

// ── What resolve would build ───────────────────────────────────────────

#[test]
fn inherited_rows_are_counted_against_the_transition_limit() {
    // Previously: accepted, after which resolve built about 2e8 rows.
    let mut xml = format!(r#"<scxml xmlns="{NS}" initial="p"><parallel id="p">"#);
    for i in 0..20_000 {
        xml.push_str(&format!(r#"<transition event="e{i}"/>"#));
    }
    for i in 0..9_999 {
        xml.push_str(&format!(r#"<state id="c{i}"/>"#));
    }
    xml.push_str("</parallel></scxml>");
    assert!(xml.len() < InputLimits::default().max_input_bytes());
    let result = untrusted(&xml);
    assert!(
        matches!(&result, Err(ScxmlError::LimitExceeded { what: Limit::EffectiveTransitions, limit, actual }) if *limit == InputLimits::default().max_transitions() && actual > limit),
        "{result:?}"
    );
}

fn row_bound_chart(extra: bool) -> String {
    let extra = if extra {
        r#"<transition event="g3" target="a"/>"#
    } else {
        ""
    };
    format!(
        r#"<scxml xmlns="{NS}" initial="p">
  <state id="p" initial="a">
    <transition event="e1" target="a" type="internal"/>
    <transition event="e2" target="b"/>
    <state id="a">
      <transition event="f1" target="b"/>
      <transition event="f2" target="b"/>
    </state>
    <state id="b">
      <transition event="g1" target="a"/>
      <transition event="g2" target="a"/>
      {extra}
    </state>
  </state>
</scxml>"#
    )
}

#[test]
fn chart_at_the_row_bound_passes() {
    // p has 2 rows, a and b have 2 own and 2 inherited each: 10 in all.
    // The rows' entry sets list 7 states (e1 is internal, so it does not
    // enter p again); p's default entry and the initial entry, which the
    // limit does not count, list 3.
    let limits = InputLimits::default().with_max_transitions(10);
    assert!(parse_untrusted(&row_bound_chart(false), &limits).is_ok());
    let result = parse_untrusted(&row_bound_chart(true), &limits);
    assert!(
        matches!(&result, Err(ScxmlError::LimitExceeded { what: Limit::EffectiveTransitions, limit, actual }) if *limit == limits.max_transitions() && actual > limit),
        "{result:?}"
    );
}

#[test]
fn inherited_actions_are_counted_against_the_action_limit() {
    // Previously: accepted, after which resolve made about 4.5e8 action copies.
    let mut xml =
        format!(r#"<scxml xmlns="{NS}" initial="p"><state id="p"><transition event="tick">"#);
    xml.push_str(&"<log/>".repeat(90_000));
    xml.push_str("</transition>");
    for i in 0..5_000 {
        let next = (i + 1) % 5_000;
        xml.push_str(&format!(
            r#"<state id="c{i}"><transition event="next" target="c{next}"/></state>"#
        ));
    }
    xml.push_str("</state></scxml>");
    assert!(xml.len() < InputLimits::default().max_input_bytes());
    let result = untrusted(&xml);
    assert!(
        matches!(&result, Err(ScxmlError::LimitExceeded { what: Limit::InheritedActions, limit, actual }) if *limit == InputLimits::default().max_actions() && actual > limit),
        "{result:?}"
    );
}

#[test]
fn inherited_targets_are_counted_against_the_transition_limit() {
    // Previously: accepted.
    let targets: Vec<String> = (0..9_999).map(|i| format!("c{i}")).collect();
    let mut xml = format!(
        r#"<scxml xmlns="{NS}" initial="p"><parallel id="p"><transition event="reset" target="{}"/>"#,
        targets.join(" ")
    );
    for target in &targets {
        xml.push_str(&format!(r#"<state id="{target}"/>"#));
    }
    xml.push_str("</parallel></scxml>");
    assert!(xml.len() < InputLimits::default().max_input_bytes());
    let result = untrusted(&xml);
    assert!(
        matches!(&result, Err(ScxmlError::LimitExceeded { what: Limit::InheritedTargets, limit, actual }) if *limit == InputLimits::default().max_transitions() && actual > limit),
        "{result:?}"
    );
}

#[test]
fn entry_sets_are_counted_against_the_transition_limit() {
    // Previously: accepted. Each transition into `p` enters `p` and its
    // 9,990 regions, so eleven of them list 109,901 states; resolve stored
    // that many ids, and a chart of this shape with more transitions stores
    // its transitions times its states.
    let mut xml = format!(r#"<scxml xmlns="{NS}" initial="s"><state id="s">"#);
    for i in 0..11 {
        xml.push_str(&format!(r#"<transition event="e{i}" target="p"/>"#));
    }
    xml.push_str(r#"</state><parallel id="p">"#);
    for i in 0..9_990 {
        xml.push_str(&format!(r#"<state id="c{i}"/>"#));
    }
    xml.push_str("</parallel></scxml>");
    assert!(xml.len() < InputLimits::default().max_input_bytes());
    let result = untrusted(&xml);
    assert_eq!(
        result.map(drop),
        Err(ScxmlError::LimitExceeded {
            what: Limit::EntryIds,
            limit: 100_000,
            actual: 109_901,
        })
    );
}

#[test]
fn the_default_entries_have_a_bound_of_their_own() {
    // Previously: refused. 476 chains of 21 levels (9,996 states, depths 0
    // to 20, within every default limit) list 210 states each in their
    // default entries, 99,960 in all, and the initial entry lists 21: one
    // transition into the leaf of another chain, which lists 21 more, took
    // the count past a limit of 100,000 that names transitions.
    let limits = InputLimits::default();
    let depth = limits.max_depth().get();
    let chains: Vec<State> = (0..476)
        .map(|chain| {
            let mut node = if chain == 0 {
                let mut leaf = State::atomic(format!("c0_{depth}"));
                leaf.transitions
                    .push(Transition::new("go", format!("c1_{depth}")));
                leaf
            } else {
                State::final_state(format!("c{chain}_{depth}"))
            };
            for level in (0..depth).rev() {
                let child = node.id.clone();
                node = State::compound(format!("c{chain}_{level}"), child, vec![node]);
            }
            node
        })
        .collect();
    let chart = Statechart::new("c0_0", chains);
    assert_eq!(chart.iter_all_states().count(), 9_996);
    assert_eq!(check_draft(&chart, &limits), Ok(()));
}

fn entry_bound_chart(extra: bool) -> String {
    let extra = if extra {
        r#"<transition event="go3" target="p"/>"#
    } else {
        ""
    };
    format!(
        r#"<scxml xmlns="{NS}" initial="a">
  <state id="a">
    <transition event="go1" target="p"/>
    <transition event="go2" target="p"/>
    {extra}
  </state>
  <parallel id="p">
    <state id="r1"><final id="f1"/></state>
    <state id="r2"><final id="f2"/></state>
  </parallel>
</scxml>"#
    )
}

#[test]
fn chart_at_the_entry_bound_passes() {
    // Each transition enters p, r1, f1, r2 and f2: two list 10 states, three
    // list 15. The default entries of p, r1 and r2 (6 states) and the
    // initial entry (1) are not counted against the limit.
    let limits = InputLimits::default().with_max_transitions(10);
    assert!(parse_untrusted(&entry_bound_chart(false), &limits).is_ok());
    assert_eq!(
        parse_untrusted(&entry_bound_chart(true), &limits).map(drop),
        Err(ScxmlError::LimitExceeded {
            what: Limit::EntryIds,
            limit: 10,
            actual: 15,
        })
    );
}

/// A parallel state of 2,000 regions, each a state holding a final state,
/// with `histories` deep history children first, each of whose defaults
/// targets every final state.
fn wide_history_chart(histories: usize) -> String {
    let finals: Vec<String> = (0..2_000).map(|i| format!("f{i}")).collect();
    let finals = finals.join(" ");
    let mut xml = format!(r#"<scxml xmlns="{NS}" initial="p"><parallel id="p">"#);
    for i in 0..histories {
        xml.push_str(&format!(
            r#"<history id="h{i}" type="deep"><transition target="{finals}"/></history>"#
        ));
    }
    for i in 0..2_000 {
        xml.push_str(&format!(r#"<state id="r{i}"><final id="f{i}"/></state>"#));
    }
    xml.push_str("</parallel></scxml>");
    xml
}

#[test]
fn history_defaults_are_counted_against_the_transition_limit() {
    // A history default that targets every final state enters every region
    // and its final state, 4,000 states below `p`. The chart has no
    // transition. Twenty-five such defaults list 100,000
    // states, the limit; thirty list 120,000. The default entries (6,000
    // states) and the initial entry (4,001) keep the build within its
    // budget, so the count is exact.
    let limits = InputLimits::default();
    let at_the_limit = wide_history_chart(25);
    assert!(at_the_limit.len() < limits.max_input_bytes());
    assert!(parse_untrusted(&at_the_limit, &limits).is_ok());
    assert_eq!(
        parse_untrusted(&wide_history_chart(30), &limits).map(drop),
        Err(ScxmlError::LimitExceeded {
            what: Limit::EntryIds,
            limit: 100_000,
            actual: 120_000,
        })
    );
}

#[test]
fn a_build_stopped_past_its_budget_is_refused_at_the_limit_plus_one() {
    // Ten states and three levels: the build's budget is 10 plus 10 times
    // 4, 50 states. Each of the ten transitions enters p, its four regions
    // and their final states, 9 states, so the sixth passes the budget and
    // the build stops. The refusal names the limit plus one, not the
    // budget's count, since the count of the entry sets never ended.
    let limits = InputLimits::default()
        .with_max_transitions(10)
        .with_max_states(10)
        .with_max_depth(Depth::new(3).expect("a depth"));
    let mut xml = format!(r#"<scxml xmlns="{NS}" initial="s"><state id="s">"#);
    for i in 0..10 {
        xml.push_str(&format!(r#"<transition event="e{i}" target="p"/>"#));
    }
    xml.push_str(r#"</state><parallel id="p">"#);
    for i in 0..4 {
        xml.push_str(&format!(r#"<state id="r{i}"><final id="f{i}"/></state>"#));
    }
    xml.push_str("</parallel></scxml>");
    assert_eq!(
        parse_untrusted(&xml, &limits).map(drop),
        Err(ScxmlError::LimitExceeded {
            what: Limit::EntryIds,
            limit: 10,
            actual: 11,
        })
    );
}

#[test]
fn a_chart_whose_entry_sets_resolve_does_not_build_is_refused_by_resolve() {
    // Previously: accepted. `resolve` refuses the event `.` before it builds
    // an entry set, so the count of the three entry sets (15 states past a
    // bound of 10) never runs; `validate` refuses the event as `resolve`
    // does (it accepted it before), so the chart is refused either way.
    let limits = InputLimits::default().with_max_transitions(10);
    let xml = entry_bound_chart(true).replace(r#"event="go3""#, r#"event=".""#);
    let refusal = ScxmlError::EmptyEventDescriptor {
        state: "a".into(),
        transition: 2,
        event: ".".into(),
    };
    assert_eq!(parse_untrusted(&xml, &limits), Err(refusal.clone()));
    let chart = parse_xml(&xml).expect("the trusted reading");
    assert_eq!(check(&chart, &limits), Err(refusal.clone()));
    assert_eq!(scxml::resolve(&chart).map(drop), Err(refusal.clone()));
    assert_eq!(validate(&chart), Err(refusal));
    // A draft is not resolved: one that `resolve` refuses builds no entry
    // set, so its entered states are counted once `check` reads it.
    assert_eq!(scxml::sanitize::check_draft(&chart, &limits), Ok(()));
}

// ── Kept content and positions ─────────────────────────────────────────

#[test]
fn self_closing_parallel_is_kept() {
    // Previously: p was absent.
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="s"><state id="s"><parallel id="p"/></state></scxml>"#
    );
    let chart = parse_xml(&xml).unwrap();
    assert_eq!(state(&chart, "p").kind, StateKind::Parallel);
    assert_eq!(
        validate(&chart),
        Err(ScxmlError::ParallelWithoutRegion("p".into()))
    );
}

#[test]
fn parse_error_names_the_line() {
    // Previously: no line.
    let xml = format!(
        "<scxml xmlns=\"{NS}\"\n  initial=\"a\">\n  <state id=\"a\">\n\n    <onentry/>\n\n    <transition event=\"go\" target=b/>\n  </state>\n  <final id=\"b\"/>\n</scxml>"
    );
    assert_eq!(
        xml.lines().nth(6).map(|l| l.contains("target=b")),
        Some(true)
    );
    let err = error_text(parse_xml(&xml));
    assert!(err.contains("at line 7,"), "{err}");
}

// ── Unread extension attributes, the depth cap, the empty-form action bound and multibyte length ──

#[test]
fn extension_attribute_inside_skipped_content_is_refused_in_the_untrusted_path() {
    // Previously: the quorum on a transition inside skipped content was
    // dropped unseen, whatever its value.
    let xml = in_state(r#"<extra><transition target="b" gnomes:quorum="x"/></extra>"#);
    assert_eq!(
        untrusted(&xml),
        Err(ScxmlError::UnexpectedAttribute {
            element: "transition".into(),
            attribute: "gnomes:quorum".into(),
            state: Some("a".into()),
        })
    );
    assert!(parse_xml(&xml).is_ok());
}

#[test]
fn extension_attribute_on_an_unread_element_is_refused_in_the_untrusted_path() {
    // Previously: a quorum transition standing directly in <scxml> or inside
    // <datamodel> was passed over and its attribute dropped unseen. Such a
    // <transition> is now refused on both entries, as an SCXML element where
    // the reader does not read one; an unknown element there is skipped, and
    // its extension attribute refused in the untrusted path.
    let body = r#"<state id="a"><transition event="go" target="b"/></state><final id="b"/>"#;
    let transition = r#"<transition target="a" gnomes:quorum="x"/>"#;
    let unknown = r#"<stray target="a" gnomes:quorum="x"/>"#;
    let place = |stray: &str| {
        [
            format!(
                r#"<scxml xmlns="{NS}" xmlns:gnomes="{EXT_NS}" initial="a">{stray}{body}</scxml>"#
            ),
            format!(
                r#"<scxml xmlns="{NS}" xmlns:gnomes="{EXT_NS}" initial="a"><datamodel>{stray}</datamodel>{body}</scxml>"#
            ),
        ]
    };
    for xml in place(unknown) {
        assert_eq!(
            untrusted(&xml),
            Err(ScxmlError::UnexpectedAttribute {
                element: "stray".into(),
                attribute: "gnomes:quorum".into(),
                state: None,
            })
        );
        assert!(parse_xml(&xml).is_ok());
    }
    for (xml, parent) in place(transition).iter().zip(["scxml", "datamodel"]) {
        let misplaced = Err(ScxmlError::UnexpectedElement {
            element: "transition".into(),
            namespace: Some(NS.into()),
            parent: Some(parent.into()),
            state: None,
        });
        assert_eq!(untrusted(xml), misplaced);
        assert_eq!(parse_xml(xml), misplaced);
    }
}

#[test]
fn extension_attribute_on_a_custom_action_is_refused_in_the_untrusted_path() {
    // Previously: <transition> inside <onentry> became a custom action named
    // transition and its quorum was dropped. Such a <transition> is now
    // refused on both entries; an unknown element there becomes a custom
    // action, and its extension attribute is refused in the untrusted path.
    let xml = in_onentry(r#"<stray target="b" gnomes:quorum="2"/>"#);
    assert_eq!(
        untrusted(&xml),
        Err(ScxmlError::UnexpectedAttribute {
            element: "stray".into(),
            attribute: "gnomes:quorum".into(),
            state: Some("a".into()),
        })
    );
    let chart = parse_xml(&xml).unwrap();
    assert_eq!(custom_names(&state(&chart, "a").on_entry), ["stray"]);
    let xml = in_onentry(r#"<transition target="b" gnomes:quorum="2"/>"#);
    let misplaced = Err(ScxmlError::UnexpectedElement {
        element: "transition".into(),
        namespace: Some(NS.into()),
        parent: Some("onentry".into()),
        state: Some("a".into()),
    });
    assert_eq!(untrusted(&xml), misplaced);
    assert_eq!(parse_xml(&xml), misplaced);
}

#[test]
fn initial_transition_with_quorum_type_or_delay_is_refused() {
    // Previously: all three were dropped without a check.
    for (transition, attribute) in [
        (
            r#"<transition target="b" gnomes:quorum="5"/>"#,
            "gnomes:quorum",
        ),
        (
            r#"<transition target="b" gnomes:quorum="two"/>"#,
            "gnomes:quorum",
        ),
        (r#"<transition target="b" delay="PT1M"/>"#, "delay"),
    ] {
        let xml = with_initial(
            "",
            &format!(r#"<initial xmlns:gnomes="{EXT_NS}">{transition}</initial>"#),
        );
        let refused = Err(ScxmlError::UnexpectedAttribute {
            element: "transition".into(),
            attribute: attribute.into(),
            state: Some("p".into()),
        });
        assert_eq!(parse_xml(&xml), refused, "{transition}");
        assert_eq!(untrusted(&xml), refused, "{transition}");
    }
    let unknown_type = with_initial(
        "",
        r#"<initial><transition target="b" type="intenal"/></initial>"#,
    );
    assert_eq!(
        parse_xml(&unknown_type),
        Err(ScxmlError::InvalidAttribute {
            element: "transition",
            attribute: "type",
            value: "intenal".into(),
        })
    );
    let external = with_initial(
        "",
        r#"<initial><transition target="b" type="external"/></initial>"#,
    );
    assert_eq!(state(&parse_xml(&external).unwrap(), "p").initial, ["b"]);
}

/// The limits of the untrusted entries with the deepest limit a `Depth`
/// holds.
fn at_the_ceiling() -> InputLimits {
    InputLimits::default().with_max_depth(Depth::new(Depth::CEILING).unwrap())
}

/// A chart built in code whose deepest state, a final state, is at `depth`.
fn model_chain(depth: usize) -> Statechart {
    let mut node = State::final_state(format!("s{depth}"));
    for level in (0..depth).rev() {
        let child = node.id.clone();
        node = State::compound(format!("s{level}"), child, vec![node]);
    }
    Statechart::new("s0", vec![node])
}

#[test]
fn the_callers_depth_is_the_bound_up_to_the_ceiling() {
    // Previously: the untrusted entries took the smaller of the caller's
    // depth and 64, so a document of 66 levels was refused at 64 under a
    // limit of 128.
    let limits = at_the_ceiling();
    let deepest = parse_untrusted(&chain(Depth::CEILING), &limits)
        .map(|chart| chart.find_state(&format!("s{}", Depth::CEILING)).is_some());
    assert_eq!(deepest, Ok(true));
    assert_eq!(
        parse_untrusted(&chain(Depth::CEILING + 1), &limits).map(|_| ()),
        Err(ScxmlError::DepthLimitExceeded {
            state: format!("s{}", Depth::CEILING + 1),
            limit: Depth::CEILING,
        })
    );
    // A chart built in code meets the same bound in `check`, whose
    // validation runs at the caller's depth, not at the default of 64.
    assert_eq!(check(&model_chain(Depth::CEILING), &limits), Ok(()));
    assert_eq!(
        check(&model_chain(Depth::CEILING + 1), &limits),
        Err(ScxmlError::DepthLimitExceeded {
            state: format!("s{}", Depth::CEILING + 1),
            limit: Depth::CEILING,
        })
    );
    // `validate` keeps the default depth.
    assert_eq!(
        validate(&model_chain(scxml::DEFAULT_MAX_DEPTH + 1)),
        Err(ScxmlError::DepthLimitExceeded {
            state: format!("s{}", scxml::DEFAULT_MAX_DEPTH + 1),
            limit: scxml::DEFAULT_MAX_DEPTH,
        })
    );
    // No larger limit can be given.
    assert_eq!(Depth::new(Depth::CEILING + 1), None);
}

/// [`chain`] with `markup` beside the deepest state, inside its parent.
fn chain_holding(depth: usize, markup: &str) -> String {
    let deepest = format!(r#"<final id="s{depth}"/>"#);
    chain(depth).replacen(&deepest, &format!("{markup}{deepest}"), 1)
}

#[test]
fn a_depth_alone_reads_deeper_with_no_other_bound() {
    // Previously: the only depth setting was `with_limits`, which also
    // refuses names over 256 bytes and extension markup the reader does not
    // read, so this document had no reader past depth 64.
    let name = format!("gnomes:{}", "n".repeat(293));
    assert_eq!(name.len(), 300);
    let markup = format!(r#"<{name} xmlns:gnomes="{EXT_NS}"><inner/></{name}>"#);
    let xml = chain_holding(100, &markup);
    let deep = Depth::new(Depth::CEILING).unwrap();
    let options = XmlOptions::default().with_max_depth(deep);
    assert_eq!(options.max_depth(), deep);
    assert_eq!(options.limits(), None);

    let parsed = parse_xml_with(&xml, &options).unwrap_or_else(|e| panic!("{e}"));
    assert!(parsed.chart.find_state("s100").is_some());
    assert_eq!(
        parsed.warnings,
        [scxml::Warning::SkippedElement {
            element: name.clone(),
            state: Some("s99".into()),
        }]
    );
    // The same document under the defaults: refused for its depth alone.
    assert_eq!(XmlOptions::default().max_depth(), Depth::DEFAULT);
    assert_eq!(
        parse_xml_with(&xml, &XmlOptions::default()).map(drop),
        Err(ScxmlError::DepthLimitExceeded {
            state: format!("s{}", scxml::DEFAULT_MAX_DEPTH + 1),
            limit: scxml::DEFAULT_MAX_DEPTH,
        })
    );
    // With limits at the same depth, the long name is refused.
    let limited = XmlOptions::default().with_limits(InputLimits::default().with_max_depth(deep));
    assert_eq!(
        parse_xml_with(&xml, &limited).map(drop),
        Err(ScxmlError::LimitExceeded {
            what: Limit::NameBytes,
            limit: 256,
            actual: 300,
        })
    );
    // One level past the depth is refused.
    assert_eq!(
        parse_xml_with(&chain_holding(Depth::CEILING + 1, &markup), &options).map(drop),
        Err(ScxmlError::DepthLimitExceeded {
            state: format!("s{}", Depth::CEILING + 1),
            limit: Depth::CEILING,
        })
    );
}

#[test]
fn with_limits_the_depth_of_the_limits_governs() {
    let deep = Depth::new(Depth::CEILING).unwrap();
    let shallow = Depth::new(10).unwrap();
    let limits = InputLimits::default();
    let at_twenty = Depth::new(20).unwrap();
    assert_eq!(limits.max_depth(), at_twenty);
    // Whichever is called first, the depth is that of the limits.
    let after = XmlOptions::default()
        .with_limits(limits.clone())
        .with_max_depth(deep);
    let before = XmlOptions::default()
        .with_max_depth(deep)
        .with_limits(limits.clone());
    for options in [&after, &before] {
        assert_eq!(options.max_depth(), at_twenty);
        assert!(parse_xml_with(&chain(20), options).is_ok());
        assert_eq!(
            parse_xml_with(&chain(21), options).map(drop),
            Err(ScxmlError::DepthLimitExceeded {
                state: "s21".into(),
                limit: 20,
            })
        );
    }
    assert_eq!(after, XmlOptions::default().with_limits(limits.clone()));
    assert_eq!(before, after);
    // A smaller depth beside limits narrows nothing either.
    let untrusted = XmlOptions::untrusted(limits.with_max_depth(deep)).with_max_depth(shallow);
    assert_eq!(untrusted.max_depth(), deep);
    assert!(parse_xml_with(&chain(Depth::CEILING), &untrusted).is_ok());
}

#[test]
fn a_depth_below_the_default_narrows_the_reader() {
    let shallow = Depth::new(10).unwrap();
    let options = XmlOptions::default().with_max_depth(shallow);
    // Within that depth the document reads as under the defaults.
    assert_eq!(
        parse_xml_with(&chain(10), &options),
        parse_xml_with(&chain(10), &XmlOptions::default())
    );
    // A document the defaults read, with a state past that depth, is refused.
    assert!(parse_xml(&chain(30)).is_ok());
    assert_eq!(
        parse_xml_with(&chain(30), &options).map(drop),
        Err(ScxmlError::DepthLimitExceeded {
            state: "s11".into(),
            limit: 10,
        })
    );
}

/// An XState machine whose deepest state, a final state, is at `depth`.
#[cfg(feature = "xstate")]
fn xstate_chain(depth: usize) -> String {
    let mut json = String::from(r#"{"id":"m","initial":"s0","states":{"#);
    for i in 0..depth {
        json.push_str(&format!(r#""s{i}":{{"initial":"s{}","states":{{"#, i + 1));
    }
    json.push_str(&format!(r#""s{depth}":{{"type":"final"}}"#));
    json.push_str(&"}}".repeat(depth));
    json.push_str("}}");
    json
}

#[cfg(feature = "xstate")]
#[test]
fn the_xstate_entry_applies_the_callers_depth_up_to_the_ceiling() {
    // Previously: the strict XState entry took the smaller of the caller's
    // depth and 64, so a machine of 66 levels was refused at 64 under a
    // limit of 128.
    use scxml::xstate::parse_xstate_untrusted;
    let limits = at_the_ceiling();
    let deepest = parse_xstate_untrusted(&xstate_chain(Depth::CEILING), &limits)
        .map(|chart| chart.find_state(&format!("s{}", Depth::CEILING)).is_some());
    assert_eq!(deepest, Ok(true));
    assert_eq!(
        parse_xstate_untrusted(&xstate_chain(Depth::CEILING + 1), &limits).map(drop),
        Err(ScxmlError::DepthLimitExceeded {
            state: format!("s{}", Depth::CEILING + 1),
            limit: Depth::CEILING,
        })
    );
}

#[test]
fn a_document_far_past_the_ceiling_is_refused_at_it() {
    // 70,000 open states under a limit of the ceiling: the reader keeps a
    // stack of its own and refuses the first state past the limit.
    let xml = format!(
        r#"<scxml xmlns="{NS}" initial="a">{}"#,
        r#"<state id="a">"#.repeat(70_000)
    );
    let result = on_small_stack(move || parse_untrusted(&xml, &at_the_ceiling()).map(|_| ()));
    assert!(
        matches!(&result, Err(ScxmlError::DepthLimitExceeded { limit, .. }) if *limit == Depth::CEILING),
        "{result:?}"
    );
}

/// `<if>` blocks nested `ifs` deep in <onentry> around an empty <raise/>,
/// which therefore stands at action depth `ifs`.
fn raise_inside_ifs(ifs: usize) -> String {
    in_onentry(&format!(
        r#"{}<raise event="x"/>{}"#,
        r#"<if cond="c">"#.repeat(ifs),
        "</if>".repeat(ifs)
    ))
}

#[test]
fn empty_form_action_past_the_action_limit_is_refused() {
    // Previously: the empty form was never depth-checked, so a <raise/> at
    // action depth 33 parsed while <raise></raise> there was refused.
    assert_eq!(
        parse_xml(&raise_inside_ifs(33)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::ActionNesting,
            limit: 32,
            actual: 33,
        })
    );
    assert!(parse_xml(&raise_inside_ifs(32)).is_ok());
}

#[test]
fn long_values_reach_the_length_check_without_panic() {
    // The length refusal itself, for identifiers of allowed characters and
    // for free-form values whose byte 32 falls inside a character: no
    // message may slice the value at a byte index.
    let id = "a".repeat(257);
    let xml = format!(r#"<scxml xmlns="{NS}" initial="{id}"><final id="{id}"/></scxml>"#);
    let refused = untrusted_no_panic(&xml);
    assert!(
        matches!(
            &refused,
            Err(ScxmlError::UnsafeIdentifier {
                fault: TextFault::TooLong {
                    limit: 256,
                    actual: 257
                },
                ..
            })
        ),
        "{refused:?}"
    );

    let templates = [
        r#"<log expr="@"/>"#,
        r#"<assign location="x" expr="@"/>"#,
        r#"<send event="e" target="@"/>"#,
        r#"<gnomes:action name="n"><gnomes:param name="p" value="@"/></gnomes:action>"#,
    ];
    let mut failures = Vec::new();
    for template in templates {
        for ch in ['\u{e9}', '\u{3042}', '\u{10000}'] {
            for offset in 30..=34 {
                let value = straddling_id(4097, ch, offset);
                let xml = in_onentry(&template.replace('@', &value));
                match catch_unwind(AssertUnwindSafe(|| untrusted(&xml))) {
                    Ok(Err(ScxmlError::UnsafeText {
                        fault: TextFault::TooLong { limit: 4096, .. },
                        ..
                    })) => {}
                    Ok(other) => failures.push(format!(
                        "{template} U+{:X} {offset}: {:?}",
                        ch as u32,
                        other.map(|_| ())
                    )),
                    Err(_) => {
                        failures.push(format!("{template} U+{:X} {offset}: panicked", ch as u32))
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

// ── The reader's refusals, by kind ─────────────────────────────────────

#[test]
fn history_and_transition_types_are_invalid_attributes() {
    let history = format!(
        r#"<scxml xmlns="{NS}" initial="p"><state id="p"><history id="h" type="medium"/><state id="x"/></state></scxml>"#
    );
    assert_eq!(
        parse_xml(&history),
        Err(ScxmlError::InvalidAttribute {
            element: "history",
            attribute: "type",
            value: "medium".into(),
        })
    );
    let transition = in_state(r#"<transition event="e" target="b" type="medium"/>"#);
    assert_eq!(
        parse_xml(&transition),
        Err(ScxmlError::InvalidAttribute {
            element: "transition",
            attribute: "type",
            value: "medium".into(),
        })
    );
}

#[test]
fn every_typed_refusal_of_the_reader_has_a_case() {
    let deep_ifs = in_onentry(&format!(
        "{}<raise event=\"x\"/>{}",
        r#"<if cond="c">"#.repeat(33),
        "</if>".repeat(33)
    ));
    let long_name = "n".repeat(300);
    let cases: Vec<(String, bool, ScxmlError)> = vec![
        (
            r#"<scxml xmlns="http://example.com/other" initial="a"><state id="a"/></scxml>"#.into(),
            false,
            ScxmlError::UnexpectedElement {
                element: "scxml".into(),
                namespace: Some("http://example.com/other".into()),
                parent: None,
                state: None,
            },
        ),
        (
            format!(
                r#"<wrapper><scxml xmlns="{NS}" initial="a"><state id="a"/></scxml></wrapper>"#
            ),
            false,
            ScxmlError::UnexpectedElement {
                element: "wrapper".into(),
                namespace: None,
                parent: None,
                state: None,
            },
        ),
        (
            format!(
                r#"<scxml xmlns="{NS}" initial="a"><script>a();</script><script>b();</script><final id="a"/></scxml>"#
            ),
            false,
            ScxmlError::UnexpectedElement {
                element: "script".into(),
                namespace: Some(NS.into()),
                parent: Some("scxml".into()),
                state: None,
            },
        ),
        (
            format!(r#"<scxml xmlns="{NS}" initial="a"><script src="x"/><final id="a"/></scxml>"#),
            false,
            ScxmlError::UnexpectedAttribute {
                element: "script".into(),
                attribute: "src".into(),
                state: None,
            },
        ),
        (
            in_onentry(r#"<send event="e" eventexpr="f"/>"#),
            false,
            ScxmlError::UnexpectedAttribute {
                element: "send".into(),
                attribute: "eventexpr".into(),
                state: Some("a".into()),
            },
        ),
        (
            in_state(r#"<transition event="e" target="b" colour="red"/>"#),
            false,
            ScxmlError::UnexpectedAttribute {
                element: "transition".into(),
                attribute: "colour".into(),
                state: Some("a".into()),
            },
        ),
        (
            format!(
                r#"<scxml xmlns="{NS}" initial="q"><parallel id="q" initial="r1"><state id="r1"/><state id="r2"/></parallel></scxml>"#
            ),
            false,
            ScxmlError::InitialNotAllowed("q".into()),
        ),
        (
            data_chart(
                r#"<datamodel><data id="x"/><data id="x" expr="2"/></datamodel>"#,
                "",
            ),
            false,
            ScxmlError::DuplicateId {
                kind: scxml::IdKind::Data,
                state: None,
                transition: None,
                id: "x".into(),
            },
        ),
        (
            quorum_doc("0"),
            false,
            ScxmlError::InvalidAttribute {
                element: "transition",
                attribute: "gnomes:quorum",
                value: "0".into(),
            },
        ),
        (
            format!(r#"<scxml xmlns="{NS}" initial="a" binding="lazy"><final id="a"/></scxml>"#),
            false,
            ScxmlError::InvalidAttribute {
                element: "scxml",
                attribute: "binding",
                value: "lazy".into(),
            },
        ),
        (
            deep_ifs,
            false,
            ScxmlError::LimitExceeded {
                what: scxml::Limit::ActionNesting,
                limit: 32,
                actual: 33,
            },
        ),
        (
            format!(r#"<scxml xmlns="{NS}" initial="a"><{long_name}/><final id="a"/></scxml>"#),
            true,
            ScxmlError::LimitExceeded {
                what: scxml::Limit::NameBytes,
                limit: 256,
                actual: 300,
            },
        ),
        (
            format!(r#"<!DOCTYPE scxml><scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>"#),
            true,
            ScxmlError::ForbiddenDeclaration,
        ),
    ];
    for (xml, untrusted_only, expected) in cases {
        if !untrusted_only {
            assert_eq!(parse_xml(&xml).map(|_| ()), Err(expected.clone()), "{xml}");
        }
        assert_eq!(untrusted(&xml).map(|_| ()), Err(expected), "{xml}");
    }
}

/// Whether `text` ends with the place of a fault, " at line L, column C".
fn ends_with_a_place(text: &str) -> bool {
    let Some(at) = text.rfind(" at line ") else {
        return false;
    };
    let rest = &text[at + " at line ".len()..];
    let Some((line, column)) = rest.split_once(", column ") else {
        return false;
    };
    !line.is_empty()
        && line.bytes().all(|b| b.is_ascii_digit())
        && !column.is_empty()
        && column.bytes().all(|b| b.is_ascii_digit())
}

#[test]
fn well_formedness_refusals_stay_text() {
    let documents = [
        format!(r#"<scxml xmlns="{NS}" initial="a"><q:x/><final id="a"/></scxml>"#),
        format!(r#"<scxml xmlns="{NS}" initial="a"><final id="a" q:y="1"/></scxml>"#),
        format!(
            r#"<scxml xmlns="{NS}" xmlns:g="{EXT_NS}" xmlns:h="{EXT_NS}" initial="a"><state id="a"><transition event="e" target="a" g:quorum="2" h:quorum="2"/></state></scxml>"#
        ),
        format!(r#"text<scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>"#),
        format!(r#"<scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>text"#),
        format!(r#"<scxml xmlns="{NS}" initial="a"><final id="a"/></scxml><scxml xmlns="{NS}"/>"#),
        format!(r#"<scxml xmlns="{NS}" initial="a"><final id="a&bogus;"/></scxml>"#),
        format!(r#"<scxml xmlns="{NS}" initial="a"><final id="a&#1;"/></scxml>"#),
        format!(r#"<scxml xmlns="{NS}" initial="a"><state id="a">"#),
    ];
    // A DOCTYPE out of place is text for the trusted reading; the untrusted
    // one refuses every DOCTYPE by its variant.
    let doctype = format!(r#"<scxml xmlns="{NS}" initial="a"><!DOCTYPE x><final id="a"/></scxml>"#);
    let read = parse_xml(&doctype);
    assert!(
        matches!(&read, Err(ScxmlError::Xml(text)) if ends_with_a_place(text)),
        "{read:?}"
    );
    assert_eq!(
        untrusted(&doctype).map(|_| ()),
        Err(ScxmlError::ForbiddenDeclaration)
    );
    for xml in &documents {
        for result in [parse_xml(xml), untrusted(xml)] {
            assert!(
                matches!(&result, Err(ScxmlError::Xml(text)) if ends_with_a_place(text)),
                "{xml}: {result:?}"
            );
        }
    }
}

// ── Well-formedness the tokenizer leaves to the reader ──────────────────

/// The places a fault of well-formedness is tried in: the text or the
/// markup of a state, which the reader reads or skips, and the inline
/// content of a data item, which it keeps as written.
fn in_every_place(markup: &str) -> [String; 2] {
    [
        in_state(markup),
        format!(
            r#"<scxml xmlns="{NS}" version="1.0" initial="a"><datamodel><data id="d">{markup}</data></datamodel><final id="a"/></scxml>"#
        ),
    ]
}

/// Both readings refuse `xml` as text that ends with the place of the fault.
fn refused_as_text(xml: &str) {
    for result in [parse_xml(xml), untrusted(xml)] {
        assert!(
            matches!(&result, Err(ScxmlError::Xml(text)) if ends_with_a_place(text)),
            "{xml}: {result:?}"
        );
    }
}

#[test]
fn character_data_holding_the_end_of_a_cdata_section_is_refused() {
    // Previously: read, the text skipped or kept as written.
    for markup in ["]]>", "a ]]> b"] {
        for xml in in_every_place(markup) {
            refused_as_text(&xml);
        }
    }
    // The same characters inside a CDATA section, or split by a reference,
    // are character data XML allows.
    for markup in ["<![CDATA[a ]] b]]>", "]]&gt;"] {
        for xml in in_every_place(markup) {
            assert!(parse_xml(&xml).is_ok(), "{xml}");
            assert!(untrusted(&xml).is_ok(), "{xml}");
        }
    }
}

#[test]
fn a_comment_holding_two_hyphens_or_ending_in_one_is_refused() {
    // Previously: read, the comment passed over.
    for markup in ["<!-- a -- b -->", "<!-- a --->"] {
        for xml in in_every_place(markup) {
            refused_as_text(&xml);
        }
    }
    for markup in ["<!-- a - b -->", "<!---->"] {
        for xml in in_every_place(markup) {
            assert!(parse_xml(&xml).is_ok(), "{xml}");
            assert!(untrusted(&xml).is_ok(), "{xml}");
        }
    }
}

#[test]
fn an_xml_declaration_after_the_start_of_the_document_is_refused() {
    // Previously: read, the declaration passed over wherever it stood.
    let declaration = r#"<?xml version="1.0"?>"#;
    for xml in in_every_place(declaration) {
        refused_as_text(&xml);
    }
    let first = in_state("");
    refused_as_text(&format!(" {declaration}{first}"));
    refused_as_text(&format!("{declaration}{declaration}{first}"));
    // At the very start, after a byte order mark or none, it is the
    // document's declaration.
    for xml in [
        format!("{declaration}{first}"),
        format!("\u{feff}{declaration}{first}"),
    ] {
        assert!(parse_xml(&xml).is_ok(), "{xml}");
        assert!(untrusted(&xml).is_ok(), "{xml}");
    }
}

#[test]
fn a_processing_instruction_target_named_xml_or_holding_a_colon_is_refused() {
    // Previously: read, the instruction passed over.
    for markup in ["<?XML x?>", "<?Xml?>", "<?p:i x?>"] {
        for xml in in_every_place(markup) {
            refused_as_text(&xml);
        }
    }
    for markup in ["<?pi data?>", r#"<?xml-stylesheet href="s.css"?>"#] {
        for xml in in_every_place(markup) {
            assert!(parse_xml(&xml).is_ok(), "{xml}");
            assert!(untrusted(&xml).is_ok(), "{xml}");
        }
    }
}

#[test]
fn attributes_without_white_space_between_them_are_refused() {
    // Previously: read as two attributes.
    for xml in in_every_place(r#"<e a="1"b="2"/>"#) {
        refused_as_text(&xml);
    }
    refused_as_text(&in_state("").replace(r#"event="go" target"#, r#"event="go"target"#));
}

#[test]
fn a_less_than_sign_in_an_attribute_value_is_refused() {
    // Previously: read, the sign kept in the value.
    for xml in in_every_place(r#"<e a="<"/>"#) {
        refused_as_text(&xml);
    }
    refused_as_text(&in_state(
        r#"<transition event="e" cond="a<b" target="b"/>"#,
    ));
}

#[test]
fn two_attributes_with_one_namespace_and_local_name_are_refused() {
    // Previously: read, both attributes skipped.
    let two = r#"<e p:a="1" q:a="2" xmlns:p="urn:x" xmlns:q="urn:x"/>"#;
    for xml in in_every_place(two) {
        refused_as_text(&xml);
    }
    let on_a_state = in_state("").replace(
        r#"<state id="a">"#,
        r#"<state id="a" xmlns:p="urn:x" xmlns:q="urn:x" p:a="1" q:a="2">"#,
    );
    refused_as_text(&on_a_state);
    // Two prefixes of the extension's namespace on one name.
    let extension = in_state("").replace(
        r#"<state id="a">"#,
        &format!(r#"<state id="a" xmlns:h="{EXT_NS}" gnomes:note="1" h:note="2">"#),
    );
    refused_as_text(&extension);
}

#[test]
fn a_prefix_declared_with_the_empty_namespace_name_is_refused() {
    // Previously: read, the empty binding taken.
    for xml in in_every_place(r#"<e xmlns:p=""/>"#) {
        refused_as_text(&xml);
    }
    refused_as_text(&in_state("").replace(r#"<state id="a">"#, r#"<state id="a" xmlns:p="">"#));
    // The default namespace may be undeclared.
    for xml in in_every_place(r#"<e xmlns=""/>"#) {
        assert!(parse_xml(&xml).is_ok(), "{xml}");
    }
}

#[test]
fn content_kept_as_written_is_the_same_after_a_byte_order_mark() {
    // Previously: the slice of the source was three bytes off.
    let xml = in_state(r#"<datamodel><data id="d">123456</data></datamodel>"#);
    let chart = parse_xml(&format!("\u{feff}{xml}")).expect("the document reads");
    assert_eq!(chart, parse_xml(&xml).expect("the document reads"));
    // One mark is a signature; a second is text before the document element.
    refused_as_text(&format!("\u{feff}\u{feff}{xml}"));
}

/// The state that an attribute of its own tag is reported for has the id the
/// reader gives it, not the text that writes the id.
#[test]
fn an_attribute_is_reported_for_the_id_its_state_is_read_with() {
    let chart = |attribute: &str| {
        format!(
            "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" xmlns:p=\"urn:p\"><state id=\"&#9;s&#x32; \" {attribute}=\"1\"/></scxml>"
        )
    };
    let refused = scxml::parse_xml(&chart("x")).expect_err("x is no attribute of a state");
    assert_eq!(
        refused,
        ScxmlError::UnexpectedAttribute {
            element: "state".into(),
            attribute: "x".into(),
            state: Some("s2".into()),
        }
    );
    let parsed = scxml::parse_xml_with(&chart("p:x"), &scxml::XmlOptions::default());
    assert_eq!(
        parsed.expect("p:x is skipped").warnings,
        [scxml::Warning::SkippedAttribute {
            element: "state".into(),
            attribute: "p:x".into(),
            state: Some("s2".into()),
        }]
    );
}

/// serde's column of a lone surrogate can lie inside the character after it.
/// The refusal gives the place all the same, on the first line and below it.
#[cfg(feature = "json")]
#[test]
fn a_lone_surrogate_before_a_wide_character_is_refused_with_its_place() {
    for wide in ["é", "語", "🦀"] {
        for escape in ["\\uD800", "\\uDC00", "\\uD800\\u0041"] {
            for start in ["", "\n", "\n\n  "] {
                let chart = format!("{start}{{\"name\":\"{escape}{wide}\",\"states\":[]}}");
                let limits = scxml::sanitize::InputLimits::default();
                for refusal in [
                    scxml::parse_json(&chart),
                    scxml::sanitize::parse_json_untrusted(&chart, &limits),
                ] {
                    let text = refusal.expect_err("a lone surrogate").to_string();
                    let line = 1 + start.matches('\n').count();
                    assert!(text.contains(&format!(" at line {line} column ")), "{text}");
                }
            }
        }
    }
}
