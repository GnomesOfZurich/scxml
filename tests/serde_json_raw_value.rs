//! The JSON readers and the XState export in a build where serde_json's
//! `raw_value` feature is on, as any crate of a build can turn it on (the
//! dev-dependency turns it on for every test build of this crate).
//!
//! serde_json's own value then reads an object whose one key is
//! `$serde_json::private::RawValue` by reading the string it holds as a JSON
//! text of its own. Nesting written inside that string is out of reach of a
//! count of the brackets of the outer text, and before serde_json 1.0.157 an
//! object of that form nested inside the string of another overflowed the
//! stack of the reader. The crate's readers and its export take such an
//! object as an object like any other: they refuse it where it cannot stand
//! and keep it, key and string as written, where it can.

#![cfg(all(feature = "json", feature = "xstate"))]

use scxml::parse::sanitize::{InputLimits, parse_json_untrusted};
use scxml::xstate::{
    parse_xstate, parse_xstate_untrusted, parse_xstate_value, parse_xstate_with, to_xstate,
    to_xstate_value,
};
use scxml::{DataModel, DataValue, ScxmlError};

/// The key under which serde_json hands over a raw value.
const TOKEN: &str = "$serde_json::private::RawValue";

/// An object whose one key is [`TOKEN`], its string holding a JSON text
/// that nests 120 arrays around the same object one layer down, `layers`
/// layers deep; at the foot, the number 1.
fn payload(layers: usize) -> String {
    let mut nested = "1".to_string();
    for _ in 0..layers {
        let text = format!("{}{nested}{}", "[".repeat(120), "]".repeat(120))
            .replace('\\', "\\u005c")
            .replace('"', "\\u0022");
        nested = format!(r#"{{"{TOKEN}":"{text}"}}"#);
    }
    nested
}

/// The default limits, with room for the 1.7 MB of [`payload`]`(400)`, so
/// the readers meet the text rather than its size.
fn roomy() -> InputLimits {
    InputLimits::default().with_max_input_bytes(4 << 20)
}

/// A machine with one final state whose `context` holds `value` under `x`.
fn machine_with_context(value: &str) -> String {
    format!(
        r#"{{"id":"m","initial":"a","context":{{"x":{value}}},"states":{{"a":{{"type":"final"}}}}}}"#
    )
}

/// Run `work` on a thread with a 2 MiB stack, the default of a spawned
/// thread, whatever `RUST_MIN_STACK` says.
fn on_small_stack<T: Send + 'static>(work: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(work)
        .expect("spawn")
        .join()
        .expect("the work returns")
}

/// An error or a value, cut short for an assertion's message.
fn shown(what: &impl std::fmt::Debug) -> String {
    format!("{what:?}").chars().take(300).collect()
}

#[test]
fn serde_json_reads_the_token_object_as_the_text_it_holds_in_this_build() {
    // Without the feature on, every test below measures nothing.
    let value: serde_json::Value =
        serde_json::from_str(&format!(r#"{{"{TOKEN}":"[1]"}}"#)).unwrap();
    assert_eq!(value, serde_json::json!([1]));
}

#[test]
fn the_untrusted_chart_reader_refuses_the_nested_token_object_by_name() {
    let err = on_small_stack(|| parse_json_untrusted(&payload(400), &roomy())).unwrap_err();
    assert!(
        matches!(&err, ScxmlError::Json(message) if message.contains("unknown field")),
        "{}",
        shown(&err)
    );
}

#[test]
fn the_untrusted_xstate_reader_refuses_the_nested_token_object_by_name() {
    let err = on_small_stack(|| parse_xstate_untrusted(&payload(400), &roomy())).unwrap_err();
    assert!(
        matches!(&err, ScxmlError::MissingKey { key: "initial", .. }),
        "{}",
        shown(&err)
    );
}

#[test]
fn the_lenient_xstate_readers_refuse_the_nested_token_object_by_name() {
    let (with, plain) = on_small_stack(|| {
        (
            parse_xstate_with(&payload(400), &roomy()).map(|(chart, _)| chart),
            parse_xstate(&payload(400)),
        )
    });
    for err in [with.unwrap_err(), plain.unwrap_err()] {
        assert!(
            matches!(&err, ScxmlError::MissingKey { key: "initial", .. }),
            "{}",
            shown(&err)
        );
    }
}

/// Read `machine` with `parse_xstate_with`, the lenient entry that admits a
/// data value of any length within the input bound, write the chart as
/// XState and read that again, on a 2 MiB stack: the data model read back
/// is the one read first, and its one item has a value.
fn round_trip(machine: String) -> DataModel {
    let (first, again) = on_small_stack(move || {
        let first = parse_xstate_with(&machine, &roomy()).expect("the machine reads");
        let written = to_xstate(&first.0).expect("the chart is written");
        let again = parse_xstate_with(&written, &roomy()).expect("the export reads");
        (first.0.datamodel, again.0.datamodel)
    });
    assert_eq!(first.items.len(), 1);
    assert!(first.items[0].value.is_some());
    assert!(again == first, "{}", shown(&again));
    first
}

#[test]
fn the_xstate_export_keeps_a_context_value_holding_the_nested_token_object() {
    round_trip(machine_with_context(&payload(400)));
}

#[test]
fn the_xstate_export_keeps_a_context_value_holding_a_token_object() {
    // A JSON text, and a string that is not one: serde_json's value reads
    // the first as the array and refuses the second. The strict entry reads
    // both machines, and their export, to the same data model.
    for value in [
        format!(r#"{{"{TOKEN}":"[1]"}}"#),
        format!(r#"{{"{TOKEN}":"1,\"role\":\"admin\""}}"#),
    ] {
        let machine = machine_with_context(&value);
        let lenient = round_trip(machine.clone());
        let strict = parse_xstate_untrusted(&machine, &roomy()).expect("the machine reads");
        let written = to_xstate(&strict).expect("the chart is written");
        let again = parse_xstate_untrusted(&written, &roomy()).expect("the export reads");
        assert_eq!(strict.datamodel, lenient);
        assert_eq!(again.datamodel, lenient);
    }
}

#[test]
fn the_value_reader_keeps_a_token_object_built_into_the_value() {
    // A value built in code, not read from a text, can hold the key.
    let machine = serde_json::json!({
        "id": "m",
        "initial": "a",
        "context": { "x": { TOKEN: "[1]" } },
        "states": { "a": { "type": "final" } },
    });
    let chart = parse_xstate_value(machine).unwrap();
    let written = to_xstate(&chart).unwrap();
    let again = parse_xstate_untrusted(&written, &InputLimits::default()).unwrap();
    assert_eq!(again.datamodel, chart.datamodel);
}

#[test]
fn the_xstate_export_writes_a_token_free_context_value_as_serde_json_reads_it() {
    // serde_json's own reading is the reference for every value without
    // the key: numbers, strings with escapes, and nested arrays and objects.
    let values = [
        "0",
        "-0",
        "1.5",
        "0.1",
        "1e10",
        "-1E-7",
        "18446744073709551615",
        "-9223372036854775808",
        "123456789012345678901234567890",
        "true",
        r#""a\u00e9 \"b\" \\ c""#,
        "[]",
        "{}",
        r#"[1,[2,[3,{"k":[null]}]]]"#,
        r#"{"b":1,"a":[true,false,null],"":{"c":"d"}}"#,
    ];
    for text in values {
        let chart = parse_xstate_untrusted(&machine_with_context(text), &InputLimits::default())
            .unwrap_or_else(|e| panic!("{text}: {e}"));
        let Some(DataValue::Expr(expr)) = &chart.datamodel.items[0].value else {
            panic!("{text}: no expression");
        };
        let written = to_xstate_value(&chart).unwrap();
        let reference: serde_json::Value = serde_json::from_str(expr).unwrap();
        assert_eq!(written["context"]["x"], reference, "{text}");
    }
}
