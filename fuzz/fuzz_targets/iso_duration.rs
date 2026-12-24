//! Text through `IsoDuration::parse` and `IsoDuration::parse_css_time`. No text
//! is read by both. A duration either returns is written in its
//! canonical text, which must parse back to the same duration, as the
//! rustdoc of its `Display` promises, and is converted by `fixed`.

#![no_main]

use libfuzzer_sys::fuzz_target;
use scxml::IsoDuration;

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    let (iso, css) = (IsoDuration::parse(text), IsoDuration::parse_css_time(text));
    assert!(iso.is_err() || css.is_err(), "both forms read {text:?}");
    let Ok(duration) = iso.or(css) else {
        return;
    };
    let written = duration.to_string();
    match IsoDuration::parse(&written) {
        Ok(again) => assert_eq!(duration, again, "{written} parses as another duration"),
        Err(e) => panic!("parse refused the canonical text {written}: {e}"),
    }
    let _ = duration.fixed();
});
