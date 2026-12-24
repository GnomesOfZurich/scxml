//! Tests of the supported subset of W3C SCXML.
//!
//! Each case checks how one element or attribute of the specification is
//! parsed and validated (parsing, structural correctness, state hierarchy).
//! These are not documents of the W3C conformance test suite, and none of
//! them runs one. They test no execution: the reference interpreter behind
//! the `interpret` feature has its own tests in tests/interpret_semantics.rs.

use scxml::model::StateKind;
use scxml::{parse_xml, validate};

// ── §3.2 <state> ────────────────────────────────────────────────────────────

/// A state with no children is treated as atomic.
#[test]
fn state_without_children_is_atomic() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1">
                <transition event="done" target="pass"/>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    validate(&chart).unwrap();
    assert_eq!(chart.states[0].kind, StateKind::Atomic);
}

/// A `<state>` with child states is parsed as compound.
#[test]
fn state_with_children_is_compound() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1" initial="s1_1">
                <state id="s1_1">
                    <transition event="done" target="pass"/>
                </state>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    validate(&chart).unwrap();
    assert_eq!(chart.states[0].kind, StateKind::Compound);
    assert_eq!(chart.states[0].children.len(), 1);
}

// ── §3.3 <parallel> ────────────────────────────────────────────────────────

/// A `<parallel>` is parsed as a parallel state with its child regions.
#[test]
fn parallel_state_holds_its_regions() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
            <parallel id="p">
                <state id="r1" initial="r1_a">
                    <state id="r1_a">
                        <transition event="done" target="r1_b"/>
                    </state>
                    <final id="r1_b"/>
                </state>
                <state id="r2" initial="r2_a">
                    <state id="r2_a">
                        <transition event="done" target="r2_b"/>
                    </state>
                    <final id="r2_b"/>
                </state>
            </parallel>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    validate(&chart).unwrap();
    assert_eq!(chart.states[0].kind, StateKind::Parallel);
    assert_eq!(chart.states[0].children.len(), 2);
}

// ── §3.4 <transition> ──────────────────────────────────────────────────────

/// A transition without an event attribute is eventless.
#[test]
fn transition_without_event_is_eventless() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1">
                <transition target="pass"/>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    let t = &chart.states[0].transitions[0];
    assert!(t.event.is_none());
    assert_eq!(t.targets[0].as_str(), "pass");
}

/// A transition keeps its guard condition.
#[test]
fn transition_keeps_its_guard() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1">
                <transition event="e" cond="true" target="pass"/>
                <transition event="e" target="fail"/>
            </state>
            <final id="pass"/>
            <final id="fail"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    validate(&chart).unwrap();
    assert_eq!(
        chart.states[0].transitions[0].guard.as_deref(),
        Some("true")
    );
    assert!(chart.states[0].transitions[1].guard.is_none());
}

/// A space-separated target attribute gives several targets.
#[test]
fn transition_with_several_targets() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
            <parallel id="p">
                <state id="r1" initial="r1_a">
                    <state id="r1_a"/>
                    <state id="r1_b"/>
                </state>
                <state id="r2" initial="r2_a">
                    <state id="r2_a">
                        <transition event="e" target="r1_b r2_b"/>
                    </state>
                    <state id="r2_b"/>
                </state>
            </parallel>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    let t = &chart.states[0].children[1].children[0].transitions[0];
    assert_eq!(t.targets.len(), 2);
    assert_eq!(t.targets[0].as_str(), "r1_b");
    assert_eq!(t.targets[1].as_str(), "r2_b");
}

/// A transition with type="internal" is internal.
#[test]
fn internal_transition_type() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1" initial="s1_1">
                <transition event="e" type="internal" target="s1_1"/>
                <state id="s1_1">
                    <transition event="done" target="pass"/>
                </state>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    let t = &chart.states[0].transitions[0];
    assert_eq!(t.transition_type, scxml::model::TransitionType::Internal);
}

// ── §3.5 <final> ───────────────────────────────────────────────────────────

/// A `<final>` is parsed as a final state.
#[test]
fn final_state_is_recognized() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1">
                <transition event="done" target="pass"/>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    validate(&chart).unwrap();
    assert_eq!(chart.states[1].kind, StateKind::Final);
}

// ── §3.6 <history> ─────────────────────────────────────────────────────────

/// A history with type="shallow" is a shallow history state.
#[test]
fn shallow_history_state() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1" initial="s1_1">
                <history id="h" type="shallow">
                    <transition target="s1_1"/>
                </history>
                <state id="s1_1">
                    <transition event="next" target="s1_2"/>
                </state>
                <state id="s1_2">
                    <transition event="done" target="pass"/>
                </state>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    validate(&chart).unwrap();
    let hist = &chart.states[0].children[0];
    assert_eq!(
        hist.kind,
        StateKind::History(scxml::model::HistoryKind::Shallow)
    );
    assert_eq!(hist.transitions.len(), 1);
}

/// A history with type="deep" is a deep history state.
#[test]
fn deep_history_state() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1" initial="s1_1">
                <history id="h" type="deep">
                    <transition target="s1_1"/>
                </history>
                <state id="s1_1">
                    <transition event="done" target="pass"/>
                </state>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    let hist = &chart.states[0].children[0];
    assert_eq!(
        hist.kind,
        StateKind::History(scxml::model::HistoryKind::Deep)
    );
}

// ── §3.9 <datamodel> ──────────────────────────────────────────────────────

/// A `<datamodel>` keeps its data declarations.
#[test]
fn datamodel_keeps_its_data() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1"
               datamodel="null">
            <datamodel>
                <data id="x" expr="1"/>
                <data id="y"/>
            </datamodel>
            <state id="s1">
                <transition event="done" target="pass"/>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    assert_eq!(chart.datamodel.items.len(), 2);
    assert_eq!(chart.datamodel.items[0].id.as_str(), "x");
    assert_eq!(
        chart.datamodel.items[0].value,
        Some(scxml::DataValue::Expr("1".into()))
    );
    assert!(chart.datamodel.items[1].value.is_none());
}

// ── §3.12 <raise> ──────────────────────────────────────────────────────────

/// A `<raise>` is stored as an action descriptor.
#[test]
fn raise_is_stored_as_a_descriptor() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1">
                <onentry>
                    <raise event="internal_event"/>
                </onentry>
                <transition event="done" target="pass"/>
            </state>
            <final id="pass"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    assert_eq!(chart.states[0].on_entry.len(), 1);
    match &chart.states[0].on_entry[0].kind {
        scxml::model::ActionKind::Raise { event } => {
            assert_eq!(event.as_str(), "internal_event");
        }
        other => panic!("expected Raise, got {other:?}"),
    }
}

// ── §4.1 initial attribute ─────────────────────────────────────────────────

/// The initial attribute on <scxml> must reference an existing state.
#[test]
fn initial_attribute_must_exist() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="nonexistent">
            <state id="s1"/>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    let result = validate(&chart);
    assert!(result.is_err());
}

// ── Executable content elements stored as descriptors ──────────────────────

/// <script> is stored as a descriptor (not executed).
#[test]
fn script_is_stored_as_a_descriptor() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1">
                <onentry>
                    <script>var x = 1;</script>
                </onentry>
            </state>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    assert!(matches!(
        &chart.states[0].on_entry[0].kind,
        scxml::ActionKind::Script { content } if content == "var x = 1;"
    ));
}

/// <invoke> is stored as a descriptor (not executed).
#[test]
fn invoke_is_stored_as_a_descriptor() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1">
                <invoke type="scxml" src="child.scxml"/>
            </state>
        </scxml>
    "#;
    let chart = parse_xml(xml).unwrap();
    assert!(matches!(
        chart.states[0].invokes.as_slice(),
        [scxml::Invoke {
            invoke_type: Some(scxml::ValueOrExpr::Value(t)),
            source: Some(scxml::InvokeSource::Src(scxml::ValueOrExpr::Value(s))),
            ..
        }] if t == "scxml" && s == "child.scxml"
    ));
}

// ── The README's departures from the Recommendation ─────────────────────────

/// A chart whose state `s1` holds `content`.
fn holding(content: &str) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
            <state id="s1">{content}<transition event="done" target="pass"/></state>
            <final id="pass"/>
        </scxml>"#
    )
}

/// Sections 3.8 and 3.9: each handler is a block of its own. The model holds
/// one list, in document order, with nothing between the handlers.
#[test]
fn the_handlers_of_one_state_are_one_list() {
    let events = |actions: &[scxml::Action]| {
        actions
            .iter()
            .map(|action| match &action.kind {
                scxml::ActionKind::Raise { event } => event.to_string(),
                other => panic!("not a raise: {other:?}"),
            })
            .collect::<Vec<_>>()
    };
    let chart = parse_xml(&holding(
        r#"<onentry><raise event="a"/></onentry><onexit><raise event="x"/></onexit>
           <onentry><raise event="b"/></onentry><onexit><raise event="y"/></onexit>"#,
    ))
    .unwrap();
    assert_eq!(events(&chart.states[0].on_entry), ["a", "b"]);
    assert_eq!(events(&chart.states[0].on_exit), ["x", "y"]);
}

/// Section 6.2.2 gives a send's delay as a CSS2 time, a number with `s` or
/// `ms`. The reader and `resolve` keep it as written and `validate` accepts
/// it, beside the ISO 8601 form that no other processor reads (README,
/// "Departures from the Recommendation"). A transition's `delay` is the
/// crate's own attribute and takes ISO 8601 only.
#[test]
fn a_send_delay_is_a_css2_time_or_an_iso_8601_duration() {
    let with = |delay: &str| {
        holding(&format!(
            r#"<onentry><if cond="g"><send event="e" delay="{delay}"/></if></onentry>"#
        ))
    };
    let limits = scxml::sanitize::InputLimits::default();
    let accepted = [
        "1s", "0s", "500ms", "1.5s", ".5s", "0.25ms", "+2s", "1S", "10Ms", " 1s ", "PT1S", "P1D",
    ];
    for delay in accepted {
        let chart = parse_xml(&with(delay)).unwrap();
        assert_eq!(validate(&chart), Ok(()), "{delay:?}");
        assert!(scxml::resolve(&chart).is_ok(), "{delay:?}");
        let read = scxml::sanitize::parse_untrusted(&with(delay), &limits);
        assert_eq!(read.as_ref(), Ok(&chart), "{delay:?}");
        let scxml::ActionKind::If { actions, .. } = &chart.states[0].on_entry[0].kind else {
            panic!("the <if> is read");
        };
        assert!(
            matches!(
                &actions[0].kind,
                scxml::ActionKind::Send { delay: Some(scxml::ValueOrExpr::Value(kept)), .. }
                    if kept == delay
            ),
            "{delay:?} is kept as written"
        );
    }
    let refused = [
        "", "1", "s", "ms", ".s", "1.s", "-1s", "1 s", "1m", "1h", "1sec", "1,5s", "1e3s",
        "1.5.5s", "PT", "soon",
    ];
    for delay in refused {
        let chart = parse_xml(&with(delay)).unwrap();
        assert_eq!(
            validate(&chart),
            Err(scxml::ScxmlError::InvalidDelay {
                state: chart.states[0].id.to_string(),
                transition: None,
                delay: delay.into(),
            }),
            "{delay:?}"
        );
        assert!(scxml::resolve(&chart).is_ok(), "{delay:?}");
        let read = scxml::sanitize::parse_untrusted(&with(delay), &limits);
        assert!(read.is_err(), "{delay:?}");
    }
    let row = parse_xml(&holding(r#"<transition target="pass" delay="1s"/>"#)).unwrap();
    for refusal in [validate(&row).err(), scxml::resolve(&row).err()] {
        assert!(
            matches!(&refusal, Some(scxml::ScxmlError::InvalidDelay { delay, .. }) if delay == "1s"),
            "{refusal:?}"
        );
    }
}

/// Section 6.5.2 gives an empty `<finalize>` a meaning, and the model has no
/// place for it: it reads as no `<finalize>` (README, "Departures from the
/// Recommendation").
#[test]
fn an_empty_finalize_reads_as_none() {
    let read = |finalize: &str| {
        scxml::parse_xml(&format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0"><state id="s"><invoke src="u" namelist="x">{finalize}</invoke></state></scxml>"#
        ))
        .expect("the document is read")
    };
    let without = read("");
    assert_eq!(without.states[0].invokes.len(), 1);
    for empty in ["<finalize/>", "<finalize> <!-- none --> </finalize>"] {
        assert_eq!(read(empty), without, "{empty}");
    }
    assert_ne!(read(r#"<finalize><log expr="x"/></finalize>"#), without);
}

/// Constraints the Recommendation puts on conformant documents and no reader
/// of the crate checks, as `docs/conformance.md` lists them.
#[test]
fn constraints_on_documents_that_no_reader_checks() {
    for content in [
        // 3.5.1, a transition with none of its three attributes.
        "<transition/>",
        // 6.5.2, a raise in a finalize.
        r#"<invoke src="u"><finalize><raise event="e"/></finalize></invoke>"#,
        // 6.2.2, a delay on a send to the internal queue.
        r##"<onentry><send event="e" target="#_internal" delay="PT1S"/></onentry>"##,
        // 5.10, a data id that begins with an underscore.
        r#"<datamodel><data id="_x"/></datamodel>"#,
        // 3.14, an id unique among sends but shared with a state.
        r#"<onentry><send event="e" id="s1"/></onentry>"#,
        // 5.4.2, an assign with neither `expr` nor content.
        r#"<onentry><assign location="x"/></onentry>"#,
    ] {
        let chart = parse_xml(&holding(content)).unwrap();
        assert_eq!(validate(&chart), Ok(()), "{content}");
        assert!(scxml::resolve(&chart).is_ok(), "{content}");
    }
    // 3.2.1, a version other than 1.0.
    let chart = parse_xml(&holding("").replace("1.0", "2.0")).unwrap();
    assert_eq!(validate(&chart), Ok(()));
}
