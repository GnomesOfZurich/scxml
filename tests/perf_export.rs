//! The allocations of the DOT, Mermaid and JSON exports, counted by a
//! counting allocator for the charts of the export benchmarks: the
//! document lifecycle example and chains of 10, 50 and 500 states, built as
//! the benchmarks build them, with charts of compound states beside them.
//!
//! The allocator counts per thread, so the tests of this file run side by
//! side and each counts only its own exports.

#![cfg(all(feature = "export", feature = "xml"))]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use scxml::model::{State, Statechart, Transition};

/// The system allocator, counting on each thread every block asked for and
/// every block grown.
struct Counting;

thread_local! {
    static ASKED: Cell<u64> = const { Cell::new(0) };
}

/// Count one block on this thread. A thread being torn down counts nothing.
fn note() {
    let _ = ASKED.try_with(|asked| asked.set(asked.get() + 1));
}

// SAFETY: every call is passed on to the system allocator unchanged; the
// counter is a thread-local cell that needs no allocation.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note();
        // SAFETY: the caller's contract for `alloc` is the system's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract for `dealloc` is the system's.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        note();
        // SAFETY: the caller's contract for `realloc` is the system's.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The allocations `f` makes on this thread while it runs, and what it
/// returns.
fn counted<T>(f: impl FnOnce() -> T) -> (u64, T) {
    let before = ASKED.with(Cell::get);
    let value = f();
    (ASKED.with(Cell::get) - before, value)
}

/// The document lifecycle example, as the benchmarks read it.
fn document() -> Statechart {
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/examples/document_lifecycle.scxml"
    );
    let xml = std::fs::read_to_string(path).expect("the example is readable");
    scxml::parse_xml(&xml).expect("the example parses")
}

/// `n` states in a row, `s0` to `s{n-1}`, each with a transition to the
/// next and the last one final: the chain of the export benchmarks.
fn chain(n: usize) -> Statechart {
    let mut states = Vec::with_capacity(n);
    for i in 0..n - 1 {
        let mut s = State::atomic(format!("s{i}"));
        s.transitions
            .push(Transition::new("next", format!("s{}", i + 1)));
        states.push(s);
    }
    states.push(State::final_state(format!("s{}", n - 1)));
    Statechart::new("s0", states)
}

/// `groups` compound states in a row, each holding `size` states in a row
/// and moving on to the next compound state from its last one.
fn compound(groups: usize, size: usize) -> Statechart {
    let mut states = Vec::with_capacity(groups);
    for g in 0..groups {
        let mut children = Vec::with_capacity(size);
        for i in 0..size {
            let mut s = State::atomic(format!("g{g}_s{i}"));
            let target = if i + 1 < size {
                format!("g{g}_s{}", i + 1)
            } else {
                format!("g{}", (g + 1) % groups)
            };
            s.transitions.push(Transition::new("next", target));
            children.push(s);
        }
        states.push(State::compound(
            format!("g{g}"),
            format!("g{g}_s0"),
            children,
        ));
    }
    Statechart::new("g0", states)
}

/// The allocations of one export of each chart, printed with its name.
fn counts(
    what: &str,
    charts: &[(&str, Statechart)],
    export: impl Fn(&Statechart) -> usize,
) -> Vec<u64> {
    charts
        .iter()
        .map(|(name, chart)| {
            let (count, written) = counted(|| export(chart));
            assert!(written > 0, "the {what} export of {name} wrote nothing");
            println!("{what} {name}: {count} allocations");
            count
        })
        .collect()
}

/// The charts of the export benchmarks, and two charts of compound states.
fn charts() -> Vec<(&'static str, Statechart)> {
    vec![
        ("document", document()),
        ("chain 10", chain(10)),
        ("chain 50", chain(50)),
        ("chain 500", chain(500)),
        ("compound 5 x 10", compound(5, 10)),
        ("compound 50 x 10", compound(50, 10)),
    ]
}

#[test]
fn the_dot_export_of_a_chain_allocates_alike_at_every_length() {
    let charts = charts();
    let n = counts("DOT", &charts, |chart| {
        scxml::export::dot::to_dot(chart).len()
    });
    // The export resolves the transitions once, into lists sized from the
    // chart, and writes into a string sized from the chart: a longer chain
    // takes no more allocations than a shorter one.
    assert_eq!(
        (n[1], n[2]),
        (n[3], n[3]),
        "the DOT export of a chain of 10, 50 and 500 states allocates {}, {} and {} times",
        n[1],
        n[2],
        n[3]
    );
}

/// `chart` with no event on any transition: its edges carry no text.
fn without_events(mut chart: Statechart) -> Statechart {
    for state in &mut chart.states {
        for t in &mut state.transitions {
            t.event = None;
        }
    }
    chart
}

/// A chart of one state whose id is `a` and `n` zero-width spaces, which a
/// drawn label shows each as a code.
fn zero_width(n: usize) -> Statechart {
    let id: String = std::iter::once('a')
        .chain(std::iter::repeat_n('\u{200B}', n))
        .collect();
    Statechart::new(id.as_str(), vec![State::final_state(id.as_str())])
}

#[test]
fn a_drawn_label_allocates_alike_however_many_codes_it_shows() {
    let charts = [("1 code", zero_width(1)), ("100 codes", zero_width(100))];
    let n = counts("DOT", &charts, |chart| {
        scxml::export::dot::to_dot(chart).len()
    });
    // The label and the text grow by doubling; one allocation for each
    // code shown adds 99.
    let grown = n[1].saturating_sub(n[0]);
    assert!(
        grown <= 10,
        "the DOT export of a label of 1 and of 100 codes allocates {} and {} times",
        n[0],
        n[1]
    );
}

#[test]
fn the_mermaid_export_reads_an_id_without_copying_it() {
    let charts = [
        ("chain 50 without events", without_events(chain(50))),
        ("chain 500 without events", without_events(chain(500))),
    ];
    let n = counts("Mermaid", &charts, |chart| {
        scxml::export::mermaid::to_mermaid(chart).len()
    });
    // From 50 states to 500 the tables of the export double a few times;
    // one allocation for each id read adds 450.
    let grown = n[1].saturating_sub(n[0]);
    assert!(
        grown <= 45,
        "the Mermaid export of a chain without events allocates {} times at 50 states and {} at 500",
        n[0],
        n[1]
    );
}

#[test]
fn the_mermaid_export_writes_a_label_without_copying_it() {
    let charts = charts();
    let n = counts("Mermaid", &charts, |chart| {
        scxml::export::mermaid::to_mermaid(chart).len()
    });
    // One allocation for each event written adds 450 from 50 states to 500.
    let grown = n[3].saturating_sub(n[2]);
    assert!(
        grown <= 45,
        "the Mermaid export of a chain allocates {} times at 50 states and {} at 500",
        n[2],
        n[3]
    );
}

#[test]
fn the_mermaid_export_marks_a_default_entry_without_allocating() {
    let charts = charts();
    let n = counts("Mermaid", &charts, |chart| {
        scxml::export::mermaid::to_mermaid(chart).len()
    });
    // Ten times the compound states: their tables double a few times, where
    // one allocation for each compound state adds 45.
    let grown = n[5].saturating_sub(n[4]);
    assert!(
        grown <= 45,
        "the Mermaid export of 5 compound states allocates {} times and of 50 {}",
        n[4],
        n[5]
    );
}

#[test]
fn the_mermaid_export_sizes_its_tables_from_the_chart() {
    let charts = charts();
    let n = counts("Mermaid", &charts, |chart| {
        scxml::export::mermaid::to_mermaid(chart).len()
    });
    // The export's own tables are sized from the chart: from 50 states to
    // 500 only the index of the states' places in the walk, which the
    // export shares and does not size, doubles a few times.
    let grown = n[3].saturating_sub(n[2]);
    assert!(
        grown <= 8,
        "the Mermaid export of a chain allocates {} times at 50 states and {} at 500",
        n[2],
        n[3]
    );
}

#[cfg(feature = "json")]
#[test]
fn the_json_export_allocates_nothing_for_each_state() {
    let charts = charts();
    let n = counts("JSON", &charts, |chart| {
        scxml::export::json::to_json_string(chart)
            .expect("the chart is exported")
            .len()
    });
    // The checks walk the chart once on a stack of its depth and the text
    // grows by doubling: a chain ten times longer adds a few allocations.
    let grown = n[3].saturating_sub(n[2]);
    assert!(
        grown <= 8,
        "the JSON export of a chain allocates {} times at 50 states and {} at 500",
        n[2],
        n[3]
    );
}
