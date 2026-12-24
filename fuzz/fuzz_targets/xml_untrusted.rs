//! SCXML text through the untrusted parser. A chart it accepts must be
//! valid, must resolve, and must read back from its own export as the same
//! chart: the reader refuses the inline content the writer refuses, so the
//! writer refuses no chart the reader accepts. The export may be longer than
//! the input, so it is read back with an input limit of its own length;
//! every other limit is the default. The resolved chart then goes through
//! the check, the fingerprint, the code generator and the interpreter (see
//! `common/engines.rs`).
//!
//! The text is also diagnosed, whether or not it reads: the refusal of the
//! reader is among the findings, and every range is one of the text.

#![no_main]

#[path = "common/engines.rs"]
mod engines;

use libfuzzer_sys::fuzz_target;
use scxml::parse::sanitize::{InputLimits, parse_untrusted};

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let limits = InputLimits::default();
    let options = scxml::XmlOptions::untrusted(limits.clone());
    let found = scxml::diagnose(text, &options);
    if let Err(refusal) = scxml::parse_xml_located(text, &options) {
        assert!(
            found.errors.contains(&refusal),
            "the refusal is not among the findings: {refusal:?}"
        );
    }
    for error in &found.errors {
        assert!(text.get(error.span.range()).is_some(), "{error:?}");
    }
    let Ok(chart) = parse_untrusted(text, &limits) else {
        return;
    };
    if let Err(e) = scxml::validate(&chart) {
        panic!("parse_untrusted accepted a chart that validate refuses: {e}");
    }
    if let Ok(ir) = scxml::resolve(&chart) {
        engines::run(&ir);
    }
    let exported = match scxml::export::xml::to_xml(&chart) {
        Ok(exported) => exported,
        Err(e) => panic!("to_xml refused a chart parse_untrusted accepted: {e}"),
    };
    let reread =
        InputLimits::default().with_max_input_bytes(limits.max_input_bytes().max(exported.len()));
    match parse_untrusted(&exported, &reread) {
        Ok(again) => assert_eq!(chart, again, "the export reads back as another chart"),
        Err(e) => panic!("parse_untrusted refused the export of a chart it accepted: {e}"),
    }
});
