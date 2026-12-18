#![cfg(target_arch = "wasm32")]
//! The class as JavaScript calls it: a refusal arrives as a thrown `Error`
//! named `ScxmlError` whose `kind` names the error's variant, and a
//! simulation call without its `quorum` throws `MissingArgument`.
//!
//! Run with `wasm-pack test --node wasm` from the repository root (add
//! `--features xstate` for the XState methods).

use scxml_wasm::Chart;
use wasm_bindgen::prelude::*;
use wasm_bindgen_test::wasm_bindgen_test;

#[wasm_bindgen]
extern "C" {
    /// A thrown JavaScript `Error`.
    #[wasm_bindgen(js_name = Error)]
    type Thrown;

    #[wasm_bindgen(method, getter)]
    fn name(this: &Thrown) -> String;

    #[wasm_bindgen(method, getter)]
    fn kind(this: &Thrown) -> String;

    #[wasm_bindgen(method, getter)]
    fn message(this: &Thrown) -> String;
}

const XML: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
    <state id="a"><transition event="go" target="b"/></state>
    <final id="b"/>
</scxml>"#;

/// The thrown error of a call that must throw.
fn thrown<T>(result: Result<T, JsValue>) -> Thrown {
    match result {
        Ok(_) => panic!("accepted bad input"),
        Err(error) => error.unchecked_into(),
    }
}

#[wasm_bindgen_test]
fn a_refusal_is_thrown_as_an_error_with_its_kind() {
    let error = thrown(Chart::from_xml_js("<scxml", JsValue::UNDEFINED));
    assert_eq!(error.name(), "ScxmlError");
    assert_eq!(error.kind(), "Xml");
    assert!(!error.message().is_empty());

    let error = thrown(Chart::from_json_js("not json", JsValue::UNDEFINED));
    assert_eq!(error.kind(), "Json");

    let doctype = r#"<!DOCTYPE scxml><scxml/>"#;
    assert_eq!(
        thrown(Chart::from_xml_js(doctype, JsValue::UNDEFINED)).kind(),
        "ForbiddenDeclaration"
    );
}

#[wasm_bindgen_test]
fn a_chart_reads_and_exports() {
    let chart = Chart::from_xml_js(XML, JsValue::UNDEFINED).expect("the chart reads");
    let json = chart.to_json_js().expect("the chart writes");
    assert!(json.contains(r#""initial": ["#), "{json}");
    let dot = chart.to_dot_js(JsValue::UNDEFINED).expect("DOT");
    assert!(dot.contains(r#""a" -> "b""#), "{dot}");
}

#[wasm_bindgen_test]
fn a_simulation_call_without_its_quorum_throws() {
    let chart = Chart::from_xml_js(XML, JsValue::UNDEFINED).expect("the chart reads");
    let error = thrown(chart.start_js(JsValue::UNDEFINED, JsValue::UNDEFINED));
    assert_eq!(error.kind(), "MissingArgument");
    assert!(error.message().contains("quorum"));
    assert!(chart.start_js(JsValue::UNDEFINED, JsValue::TRUE).is_ok());
}

#[cfg(feature = "xstate")]
#[wasm_bindgen_test]
fn an_xstate_refusal_is_thrown_with_its_kind() {
    let machine =
        r#"{"id":"m","initial":"a","states":{"a":{"on":{"go now":"b"}},"b":{"type":"final"}}}"#;
    assert_eq!(
        thrown(Chart::from_xstate_js(machine, JsValue::UNDEFINED)).kind(),
        "XStateMismatch"
    );
}
