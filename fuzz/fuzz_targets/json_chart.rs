//! JSON text through the lenient and the untrusted JSON parser, and every
//! walker over what they return, valid or not. A chart the untrusted parser
//! accepts must read back from its own export as the same chart (with an
//! input limit of the export's own length, which may exceed the input's).
//! The input is read once more through `parse_json_with` at a depth its first
//! byte draws, from 0 to `Depth::CEILING`, so that the reader runs past the
//! default depth. The two halves of the input are read as charts too, and
//! every two charts read are compared by diff and is_equivalent, both ways.

#![no_main]

use libfuzzer_sys::fuzz_target;
use scxml::parse::sanitize::{InputLimits, parse_json_untrusted};
use scxml::{Depth, Statechart};

fn walk(chart: &Statechart) {
    let _ = scxml::validate_all(chart);
    let _ = scxml::resolve(chart);
    let _ = scxml::export::dot::to_dot(chart);
    let _ = scxml::export::mermaid::to_mermaid(chart);
    if let Ok(text) = scxml::export::xml::to_xml(chart) {
        let _ = scxml::parse_xml(&text);
    }
    let _ = scxml::to_xstate(chart);
    let _ = scxml::diff::diff(chart, chart);
    let _ = scxml::stats(chart);
    let _ = scxml::flatten(chart);
    let _ = scxml::StateIndex::new(chart);
}

/// A depth from 0 to `Depth::CEILING`, drawn from the first byte of `data`.
fn drawn_depth(data: &[u8]) -> Option<Depth> {
    Depth::new(usize::from(data.first().copied().unwrap_or(0)) % (Depth::CEILING + 1))
}

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let mut charts = Vec::new();
    if let Ok(chart) = scxml::parse_json(text) {
        walk(&chart);
        charts.push(chart);
    }
    if let Some(depth) = drawn_depth(data) {
        let deep = InputLimits::default().with_max_depth(depth);
        if let Ok(chart) = scxml::parse_json_with(text, &deep) {
            walk(&chart);
            charts.push(chart);
        }
    }
    let limits = InputLimits::default();
    if let Ok(chart) = parse_json_untrusted(text, &limits) {
        walk(&chart);
        let exported = match scxml::export::json::to_json_string(&chart) {
            Ok(exported) => exported,
            Err(e) => panic!("a chart parse_json_untrusted accepted does not serialize: {e}"),
        };
        let reread = InputLimits::default()
            .with_max_input_bytes(limits.max_input_bytes().max(exported.len()));
        match parse_json_untrusted(&exported, &reread) {
            Ok(again) => assert_eq!(chart, again, "the export reads back as another chart"),
            Err(e) => panic!("parse_json_untrusted refused the export of a chart it accepted: {e}"),
        }
        charts.push(chart);
    }
    let middle = (0..=text.len() / 2)
        .rev()
        .find(|&i| text.is_char_boundary(i))
        .unwrap_or(0);
    let (first, second) = text.split_at(middle);
    for half in [first, second] {
        if let Ok(chart) = scxml::parse_json(half) {
            walk(&chart);
            charts.push(chart);
        }
    }
    for a in &charts {
        for b in &charts {
            let _ = scxml::diff::diff(a, b);
            let _ = scxml::diff::is_equivalent(a, b);
        }
    }
});
