//! Text through both readers of the resolved chart's JSON, the checked
//! `ResolvedChart::from_json` and `from_json_unchecked`, and every chart
//! either returns through the check, the fingerprint, the code generator and
//! the interpreter (see `common/engines.rs`). Each call must return, with a
//! value or an error; a panic or a run past its bound is a crash.

#![no_main]

#[path = "common/engines.rs"]
mod engines;

use libfuzzer_sys::fuzz_target;
use scxml::ResolvedChart;

fuzz_target!(|data: &[u8]| {
    let Ok(text) = std::str::from_utf8(data) else {
        return;
    };
    if let Ok(ir) = ResolvedChart::from_json(text) {
        engines::run(&ir);
    }
    if let Ok(ir) = ResolvedChart::from_json_unchecked(text) {
        engines::run(&ir);
    }
});
