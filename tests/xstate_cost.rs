//! The cost of the strict XState entry on hostile JSON, measured by a
//! counting allocator.
//!
//! One test runs every shape in turn, so no other test of this binary
//! allocates while a shape is measured.

#![cfg(feature = "xstate")]

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};

use scxml::parse::sanitize::InputLimits;
use scxml::xstate::parse_xstate_untrusted;
use scxml::{ScxmlError, TextFault, XStateGap};

/// The system allocator, counting the bytes of every block asked for.
struct Counting;

static ASKED: AtomicU64 = AtomicU64::new(0);

// SAFETY: every call is passed on to the system allocator unchanged; the
// counter is an atomic add.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ASKED.fetch_add(layout.size() as u64, Ordering::Relaxed);
        // SAFETY: the caller's contract for `alloc` is the system's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract for `dealloc` is the system's.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ASKED.fetch_add(new_size as u64, Ordering::Relaxed);
        // SAFETY: the caller's contract for `realloc` is the system's.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The bytes the strict entry asks for while it reads `json`, its result
/// as text, and its refusal.
fn measured(json: &str) -> (u64, String, Option<ScxmlError>) {
    let limits = InputLimits::default();
    let before = ASKED.load(Ordering::Relaxed);
    let result = parse_xstate_untrusted(json, &limits);
    let asked = ASKED.load(Ordering::Relaxed) - before;
    match result {
        Ok(_) => (asked, "accepted".to_string(), None),
        Err(e) => (asked, e.to_string(), Some(e)),
    }
}

/// A count past a limit.
fn too_many(err: &ScxmlError) -> bool {
    matches!(err, ScxmlError::LimitExceeded { .. })
}

/// A text longer than its bound.
fn too_long(err: &ScxmlError) -> bool {
    matches!(
        err,
        ScxmlError::UnsafeIdentifier {
            fault: TextFault::TooLong { .. },
            ..
        } | ScxmlError::UnsafeText {
            fault: TextFault::TooLong { .. },
            ..
        }
    )
}

/// A transition into a history state without reenter.
fn without_reenter(err: &ScxmlError) -> bool {
    matches!(
        err,
        ScxmlError::XStateMismatch {
            gap: XStateGap::NoReenter { .. },
            ..
        }
    )
}

/// The sizes of the shapes: the full sizes, or a
/// thirtieth of them in their counts and lengths when `SCXML_COST_SCALE` is
/// `small` (for a run on code that would spend gigabytes on the full
/// shapes).
fn scale(n: usize) -> usize {
    match std::env::var("SCXML_COST_SCALE").as_deref() {
        Ok("small") => n / 30,
        _ => n,
    }
}

/// Targetless transitions on one state with many empty parallel children.
fn transitions_above_parallel_states() -> String {
    let mut json =
        String::from(r#"{"id":"m","initial":"A","states":{"A":{"initial":"p0","on":{"e":["#);
    json.push_str(&vec![r#""""#; scale(200_000)].join(","));
    json.push_str(r#"]},"states":{"#);
    for i in 0..scale(9_000) {
        if i > 0 {
            json.push(',');
        }
        json.push_str(&format!(r#""p{i}":{{"type":"parallel"}}"#));
    }
    json.push_str("}}}}");
    json
}

/// A long event key with many transitions under it.
fn long_key_many_transitions() -> String {
    let key = "e".repeat(scale(500_000));
    let list = vec![r#""""#; scale(150_000)].join(",");
    format!(r#"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"{key}":[{list}]}}}}}}}}"#)
}

/// A long machine id and many states.
fn long_machine_id() -> String {
    let id = "a".repeat(scale(900_000));
    let mut json = format!(r#"{{"id":"{id}","initial":"k0","states":{{"#);
    for i in 0..scale(10_000) {
        if i > 0 {
            json.push(',');
        }
        json.push_str(&format!(r#""k{i}":{{}}"#));
    }
    json.push_str("}}");
    json
}

/// History states without a default beside many regions of a parallel
/// state.
fn history_defaults_under_a_parallel_state() -> String {
    let mut json =
        String::from(r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"#);
    for i in 0..scale(5_000) {
        json.push_str(&format!(r#""r{i:060}":{{}},"#));
    }
    for i in 0..scale(4_999) {
        if i > 0 {
            json.push(',');
        }
        json.push_str(&format!(r#""h{i}":{{"type":"history"}}"#));
    }
    json.push_str("}}}}");
    json
}

/// A long state key over many children.
fn long_key_many_children() -> String {
    let key = "k".repeat(scale(900_000));
    let kids = (0..scale(9_000))
        .map(|i| format!("\"c{i}\":{{}}"))
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "{{\"id\":\"m\",\"initial\":\"a\",\"states\":{{\"a\":{{}},\"{key}\":{{\"initial\":\"c0\",\"states\":{{{kids}}}}}}}}}"
    )
}

/// A long state key with an explicit id, referenced by many targets.
fn long_key_many_references() -> String {
    let key = "k".repeat(scale(400_000));
    let targets = vec![r##""#z""##; scale(40_000)].join(",");
    format!(
        r#"{{"id":"m","initial":"{key}","states":{{"{key}":{{"id":"z","on":{{"e":{{"target":[{targets}],"reenter":true}}}}}}}}}}"#
    )
}

/// Many targetless keys on one state above many parallel children.
fn keys_above_parallel_states() -> String {
    let mut on = String::new();
    for i in 0..scale(60_000) {
        if i > 0 {
            on.push(',');
        }
        on.push_str(&format!(r#""k{i}":"""#));
    }
    let mut st = String::new();
    for i in 0..scale(9_999) {
        if i > 0 {
            st.push(',');
        }
        st.push_str(&format!(r#""p{i}":{{"type":"parallel"}}"#));
    }
    format!(
        r#"{{"id":"m","initial":"s","states":{{"s":{{"initial":"p0","on":{{{on}}},"states":{{{st}}}}}}}}}"#
    )
}

/// Many transitions of a compound state into a deep history state above it
/// whose default has many targets: the limits count both, and neither
/// against the other.
fn transitions_into_a_deep_history_state() -> String {
    let into = vec![r#""h""#; scale(25_000)].join(",");
    let default = vec![r#""S.c""#; scale(49_000)].join(",");
    format!(
        r#"{{"id":"m","initial":"C","states":{{"C":{{"initial":"S","states":{{"S":{{"initial":"c","on":{{"e":[{into}]}},"states":{{"c":{{"type":"final"}}}}}},"h":{{"type":"history","history":"deep","target":[{default}]}}}}}}}}}}"#
    )
}

/// Many long wildcard keys on one state below many parallel states, one in
/// the other: inside every default limit, and each key lies below every one
/// of the parallel states.
fn wildcard_keys_below_nested_parallel_states() -> String {
    let on = (0..scale(3_900))
        .map(|i| format!(r#""k{i:04}{}.*":"""#, ".a".repeat(124)))
        .collect::<Vec<_>>()
        .join(",");
    let mut nest = format!(r#""L":{{"on":{{{on}}}}}"#);
    for k in (0..20).rev() {
        nest = format!(r#""p{k}":{{"type":"parallel","states":{{"d{k}":{{}},{nest}}}}}"#);
    }
    format!(r#"{{"id":"m","initial":"p0","states":{{{nest}}}}}"#)
}

/// A machine inside every default limit: many states, each with many
/// transitions on distinct keys.
fn inside_the_limits() -> String {
    let states = 1_800;
    let mut json = String::from(r#"{"id":"m","initial":"s0","states":{"#);
    for i in 0..states {
        if i > 0 {
            json.push(',');
        }
        let next = (i + 1) % states;
        let on = (0..40)
            .map(|k| format!(r#""e{k}":"s{next}""#))
            .collect::<Vec<_>>()
            .join(",");
        json.push_str(&format!(r#""s{i}":{{"on":{{{on}}}}}"#));
    }
    json.push_str("}}");
    json
}

/// The bytes asked for, at most, per byte of a hostile input the strict
/// entry refuses.
const HOSTILE_FACTOR: u64 = 64;

/// The bytes asked for, at most, while the machine inside the limits is
/// read and checked.
const INSIDE_BOUND: u64 = 256 * 1024 * 1024;

#[test]
fn the_strict_entry_refuses_hostile_shapes_in_memory_linear_in_the_input() {
    type Shape = (&'static str, fn() -> String, fn(&ScxmlError) -> bool);
    let shapes: [Shape; 8] = [
        (
            "transitions above parallel states",
            transitions_above_parallel_states,
            too_many,
        ),
        (
            "a long key over many transitions",
            long_key_many_transitions,
            too_long,
        ),
        ("a long machine id", long_machine_id, too_long),
        (
            "history defaults under a parallel state",
            history_defaults_under_a_parallel_state,
            too_many,
        ),
        (
            "a long key over many children",
            long_key_many_children,
            too_long,
        ),
        (
            "a long key referenced many times",
            long_key_many_references,
            too_long,
        ),
        (
            "keys above parallel states",
            keys_above_parallel_states,
            too_many,
        ),
        (
            "transitions into a deep history state with a long default",
            transitions_into_a_deep_history_state,
            without_reenter,
        ),
    ];
    let small = std::env::var("SCXML_COST_SCALE").as_deref() == Ok("small");
    let mut over: Vec<String> = Vec::new();
    for (name, build, refused) in shapes {
        let json = build();
        assert!(
            json.len() <= InputLimits::default().max_input_bytes(),
            "{name}: {} bytes",
            json.len()
        );
        let (asked, text, refusal) = measured(&json);
        eprintln!(
            "{name}: {} bytes of input, {asked} bytes asked for, {:.1} per input byte: {}",
            json.len(),
            asked as f64 / json.len() as f64,
            &text[..text.len().min(120)]
        );
        if asked > HOSTILE_FACTOR * json.len() as u64 {
            over.push(format!(
                "{name}: {asked} bytes asked for {} bytes of input",
                json.len()
            ));
        }
        if !small {
            assert!(refusal.as_ref().is_some_and(refused), "{name}: {text}");
        }
    }
    assert!(over.is_empty(), "{over:#?}");
    let json = inside_the_limits();
    assert!(json.len() <= InputLimits::default().max_input_bytes());
    let (asked, text, _) = measured(&json);
    eprintln!(
        "inside the limits: {} bytes of input, {asked} bytes asked for, {:.1} per input byte: {}",
        json.len(),
        asked as f64 / json.len() as f64,
        &text[..text.len().min(120)]
    );
    assert!(asked <= INSIDE_BOUND, "{asked} bytes asked for");
    assert_eq!(text, "accepted");
    // A machine inside the limits that the passes after the limit pass read
    // in full: the chart's check accepts it at the end, since the deadlock
    // rule counts the keys' transitions as able to leave the passive
    // regions beside them, so every pass of the entry has run.
    let json = wildcard_keys_below_nested_parallel_states();
    assert!(json.len() <= InputLimits::default().max_input_bytes());
    let (asked, text, _) = measured(&json);
    eprintln!(
        "wildcard keys below nested parallel states: {} bytes of input, {asked} bytes asked for, {:.1} per input byte: {}",
        json.len(),
        asked as f64 / json.len() as f64,
        &text[..text.len().min(120)]
    );
    assert!(asked <= INSIDE_BOUND, "{asked} bytes asked for");
    if !small {
        assert_eq!(text, "accepted");
    }
}
