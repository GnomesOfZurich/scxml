//! SCXML text through the trusted parser, which reads what the untrusted one
//! refuses (a DOCTYPE, unknown extension attributes and elements, long names,
//! nesting to the process-wide limit) and checks nothing. What it returns is
//! walked whether it is valid or not: validation, resolve, the exporters and
//! the parser again on the XML export, diff, stats and flatten.
//!
//! The text is also read through `parse_xml_with` at a depth its first byte
//! draws, from 0 to `Depth::CEILING`, past the default depth, and what it
//! returns is written by `to_xml_with` at that depth and read back by
//! `parse_xml_with` at that depth: a chart the writer writes must read back.

#![no_main]

use libfuzzer_sys::fuzz_target;
use scxml::{Depth, Statechart, XmlOptions};

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    if let Some(depth) =
        Depth::new(usize::from(data.first().copied().unwrap_or(0)) % (Depth::CEILING + 1))
    {
        let options = XmlOptions::default().with_max_depth(depth);
        if let Ok(parsed) = scxml::parse_xml_with(text, &options) {
            let _ = scxml::validate_all(&parsed.chart);
            let _ = scxml::resolve(&parsed.chart);
            if let Ok(written) = scxml::export::xml::to_xml_with(&parsed.chart, depth)
                && let Err(e) = scxml::parse_xml_with(&written, &options)
            {
                panic!(
                    "parse_xml_with refused at depth {} what to_xml_with wrote at that depth: {e}",
                    depth.get()
                );
            }
        }
    }
    let Ok(chart) = scxml::parse_xml(text) else {
        return;
    };
    let _ = scxml::validate_all(&chart);
    let _ = scxml::resolve(&chart);
    let _ = scxml::export::dot::to_dot(&chart);
    let _ = scxml::export::mermaid::to_mermaid(&chart);
    if let Ok(text) = scxml::export::xml::to_xml(&chart) {
        let _ = scxml::parse_xml(&text);
    }
    let empty = Statechart::new("other", Vec::new());
    let _ = scxml::diff::diff(&chart, &empty);
    let _ = scxml::diff::diff(&empty, &chart);
    let _ = scxml::stats(&chart);
    let _ = scxml::flatten(&chart);
    let _ = scxml::StateIndex::new(&chart);
});
