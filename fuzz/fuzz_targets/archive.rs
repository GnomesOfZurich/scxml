//! Bytes through the checked archive reader. What it accepts is
//! deserialized, checked like a chart from any other source, and resolved
//! and exported whether the check accepts it or not.

#![no_main]

use libfuzzer_sys::fuzz_target;
use rkyv::util::AlignedVec;
use scxml::Statechart;
use scxml::parse::sanitize::{InputLimits, check};

fuzz_target!(|data: &[u8]| {
    let mut bytes = AlignedVec::<16>::new();
    bytes.extend_from_slice(data);
    let Ok(archived) = scxml::from_archived_bytes(&bytes) else {
        return;
    };
    let Ok(chart) = rkyv::deserialize::<Statechart, rkyv::rancor::Error>(archived) else {
        return;
    };
    let _ = check(&chart, &InputLimits::default());
    let _ = scxml::resolve(&chart);
    let _ = scxml::export::xml::to_xml(&chart);
});
