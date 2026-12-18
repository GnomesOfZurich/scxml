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
