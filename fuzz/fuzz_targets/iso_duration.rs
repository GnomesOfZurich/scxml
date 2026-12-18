//! Text through `IsoDuration::parse`. A duration it returns is written in its
//! canonical text, which must parse back to the same duration, as the
//! rustdoc of its `Display` promises, and is converted by `fixed`.

#![no_main]

use libfuzzer_sys::fuzz_target;
use scxml::IsoDuration;

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let Ok(duration) = IsoDuration::parse(text) else {
        return;
    };
    let written = duration.to_string();
    match IsoDuration::parse(&written) {
        Ok(again) => assert_eq!(duration, again, "{written} parses as another duration"),
        Err(e) => panic!("parse refused the canonical text {written}: {e}"),
    }
    let _ = duration.fixed();
});
