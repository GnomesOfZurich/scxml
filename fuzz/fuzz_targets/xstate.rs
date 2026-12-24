//! XState machine JSON through both importers, the lenient `parse_xstate` and
//! the untrusted `parse_xstate_untrusted` with the default limits, then
//! through the sanitizer's check and the exporter. resolve runs on every
//! chart either importer returns, whether the check accepts it or not.
//!
//! `validate_all` must find nothing in a chart the untrusted importer accepts
//! but ids that are no NCNames, since a state key is any JavaScript property
//! name and becomes the state's id as it is. The exporter may refuse such a chart: its refusals
//! include forms the importer reads, such as siblings JavaScript lists in
//! another order. A machine the exporter writes must read back through
//! `parse_xstate`, since every key it writes is one the importers read; it
//! need not read back as the same chart, because the round trip fills a
//! compound state's initial in and writes an exact key as a wildcard. Its
//! data model must read back as the same values: a chart of the data model
//! alone writes the same `context` before and after the round trip.
//!
//! The text is also read by `parse_xstate_with` at a depth its first byte
//! draws, from 0 to `Depth::CEILING`, past the default depth, and a chart it
//! returns is written by `to_xstate_with` at that depth and read back by
//! `parse_xstate_with` at that depth.

#![no_main]

use libfuzzer_sys::fuzz_target;
use scxml::parse::sanitize::{InputLimits, check};
use scxml::xstate::{parse_xstate_untrusted, parse_xstate_with, to_xstate_with};

use scxml::{Depth, ScxmlError, State, Statechart, TextFault};

/// The machine of a chart that holds `chart`'s data model and one final
/// state, as `to_xstate` writes it, if it writes it.
fn context_of(chart: &Statechart) -> Option<String> {
    let alone = Statechart::new("only", vec![State::final_state("only")])
        .with_datamodel(chart.datamodel.clone());
    scxml::to_xstate(&alone).ok()
}

/// Whether `error` refuses an id for a character that no NCName holds there,
/// white space excepted, which the importer refuses as well.
fn is_a_key(error: &ScxmlError) -> bool {
    matches!(
        error,
        ScxmlError::UnsafeIdentifier { fault: TextFault::Character(c), .. }
            if !matches!(c, ' ' | '\t' | '\r' | '\n')
    )
}

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    if let Ok(chart) = scxml::parse_xstate(text) {
        let _ = check(&chart, &InputLimits::default());
        let _ = scxml::validate_all(&chart);
        let _ = scxml::resolve(&chart);
        if let Ok(exported) = scxml::to_xstate(&chart) {
            let _ = scxml::parse_xstate(&exported);
        }
    }
    if let Ok(chart) = parse_xstate_untrusted(text, &InputLimits::default()) {
        for e in scxml::validate_all(&chart) {
            assert!(
                is_a_key(&e),
                "parse_xstate_untrusted accepted a chart that validate refuses: {e}"
            );
        }
        let _ = scxml::resolve(&chart);
        if let Ok(exported) = scxml::to_xstate(&chart) {
            match scxml::parse_xstate(&exported) {
                Ok(again) => assert_eq!(
                    context_of(&chart),
                    context_of(&again),
                    "the data model reads back from the export as other values"
                ),
                Err(e) => panic!(
                    "parse_xstate refused the export of a chart parse_xstate_untrusted accepted: {e}"
                ),
            }
        }
    }
    if let Some(depth) =
        Depth::new(usize::from(data.first().copied().unwrap_or(0)) % (Depth::CEILING + 1))
    {
        let deep = InputLimits::default().with_max_depth(depth);
        if let Ok((chart, _)) = parse_xstate_with(text, &deep) {
            let _ = scxml::resolve(&chart);
            if let Ok(exported) = to_xstate_with(&chart, depth) {
                let _ = parse_xstate_with(&exported, &deep);
            }
        }
    }
});
