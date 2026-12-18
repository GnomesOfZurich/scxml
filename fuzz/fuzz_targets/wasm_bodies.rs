//! The native bodies of the WebAssembly class `Chart`, each a plain Rust method
//! that returns a value or a `Failure`, on hostile text.
//!
//! The input is split at the first three unit separators (U+001F) into a
//! document, a `limits` text, a configuration text and a guards text; a part
//! that is missing is `None`, as an argument the caller left out. The document
//! is read by every constructor, `fromXml`, `fromJson` and `fromXstate`, with
//! the `limits` text and with none, and checked by `validateXml`; the
//! configuration text is read as an XML and a JSON document too. Every chart
//! read goes through every method: its warnings, `validate` and `check`, the
//! writers, `flatten`, `resolve`, `fingerprint`, `toGraph`, and `diff` with
//! every other chart read, both ways. The simulation methods run with the
//! guards text as both the guards and the quorum answers, and with all of them
//! holding: `start`, then `events`, `step` with each event of the chart and
//! each word of the document, and `fire` of the first transitions, from the
//! configuration `start` returned and from the configuration text.
//!
//! Every call must return; a `Failure` is an answer like any other.
//!
//! Two inputs are too large to keep in the corpus, so each is built from a
//! short input that names it, which the corpus holds: `large argument` is a
//! document whose one `<log>` label is 16 MiB long, with a configuration and
//! a guards text; `large chart` is a chart of 100,000 transitions with a
//! `limits` text that admits it. Any other input is read as written.

#![no_main]

use libfuzzer_sys::fuzz_target;
use scxml_wasm::Chart;

/// The answers that let every guard and every quorum hold.
const HOLDS: (Option<&str>, Option<&str>) = (None, Some("true"));

fn walk(chart: &Chart, configuration: Option<&str>, guards: Option<&str>, words: &[&str]) {
    let _ = chart.warnings();
    let _ = chart.validate();
    let _ = chart.check();
    let _ = chart.to_json();
    let _ = chart.to_xml();
    let _ = chart.to_dot(None);
    let _ = chart.to_dot(guards);
    let _ = chart.to_mermaid();
    let _ = chart.to_xstate();
    let _ = chart.flatten();
    let _ = chart.resolve();
    let _ = chart.fingerprint();
    let _ = chart.to_graph();
    let mut events: Vec<String> = chart
        .statechart()
        .iter_all_states()
        .flat_map(|s| s.transitions.iter().filter_map(|t| t.event.as_deref()))
        .take(16)
        .map(str::to_string)
        .collect();
    events.extend(words.iter().take(16).map(|w| w.to_string()));
    for (g, q) in [(guards, guards), HOLDS] {
        let mut configurations: Vec<String> = configuration.iter().map(|c| c.to_string()).collect();
        if let Ok(started) = chart.start(g, q)
            && let Ok(text) = serde_json::to_string(&started.configuration)
        {
            configurations.push(text);
        }
        for c in &configurations {
            let _ = chart.events(c, g, q);
            for event in &events {
                let _ = chart.step(c, event, g, q);
            }
            for transition in 0..4 {
                let _ = chart.fire(c, transition, g, q);
            }
            let _ = chart.fire(c, u32::MAX, g, q);
        }
    }
}

/// The input the short input `text` names, if it names one.
fn large(text: &str) -> Option<String> {
    const HEAD: &str =
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\" initial=\"a\">\n";
    match text {
        "large argument" => Some(format!(
            "{HEAD}<state id=\"a\"><onentry><log label=\"{}\"/></onentry></state>\n</scxml>\n\
             \u{1f}\u{1f}{{\"active\":[\"a\"],\"history\":{{}}}}\u{1f}{}",
            "x".repeat(16 * 1024 * 1024),
            "y".repeat(1024)
        )),
        "large chart" => {
            let rows: String = (0..100_000)
                .map(|i| format!("<transition event=\"e{i}\" target=\"b\"/>"))
                .collect();
            Some(format!(
                "{HEAD}<state id=\"a\">{rows}</state>\n<final id=\"b\"/>\n</scxml>\n\
                 \u{1f}{{\"maxInputBytes\":16000000,\"maxTransitions\":200000}}"
            ))
        }
        _ => None,
    }
}

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let built = large(text);
    let text = built.as_deref().unwrap_or(text);
    let mut parts = text.splitn(4, '\u{1f}');
    let document = parts.next().unwrap_or_default();
    let limits = parts.next();
    let configuration = parts.next();
    let guards = parts.next();
    let words: Vec<&str> = document.split_whitespace().collect();
    let _ = Chart::validate_xml(document, limits);
    let _ = Chart::validate_xml(document, None);
    let mut charts = Vec::new();
    for limits in [limits, None] {
        charts.extend(Chart::from_xml(document, limits).ok());
        charts.extend(Chart::from_json(document, limits).ok());
        charts.extend(Chart::from_xstate(document, limits).ok());
    }
    // The configuration text read as a document too, so that two different
    // charts meet in diff.
    if let Some(other) = configuration {
        charts.extend(Chart::from_xml(other, None).ok());
        charts.extend(Chart::from_json(other, None).ok());
    }
    for chart in &charts {
        walk(chart, configuration, guards, &words);
    }
    for a in &charts {
        for b in &charts {
            let _ = a.diff(b);
        }
    }
});
