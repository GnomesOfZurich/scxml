//! The allocations of validation, counted by a counting allocator on the
//! benchmark charts: the document lifecycle example, chains of 10, 50 and
//! 500 states, the parallel chart of four regions of ten states, and chains
//! of states that hold actions, several transitions and event lists.
//!
//! The allocator counts per thread, so the tests of this binary may run in
//! parallel.

#![cfg(feature = "xml")]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use scxml::model::{
    Action, ActionKind, DataItem, SendMessage, State, Statechart, Transition, ValueOrExpr,
};
use scxml::validate::liveness::validate_liveness;
use scxml::validate::structural::validate_structure;
use scxml::validate::warnings;
use scxml::{EventDescriptor, parse_xml, resolve, validate, validate_all, validate_report};

/// The system allocator, counting on the calling thread every block asked
/// for and every block grown.
struct Counting;

thread_local! {
    static ASKED: Cell<u64> = const { Cell::new(0) };
}

fn note_allocation() {
    // A thread that is being torn down has no counter; it is not measured.
    let _ = ASKED.try_with(|asked| asked.set(asked.get() + 1));
}

// SAFETY: every call is passed on to the system allocator unchanged; the
// counter is a thread-local cell without a destructor.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note_allocation();
        // SAFETY: the caller's contract for `alloc` is the system's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract for `dealloc` is the system's.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        note_allocation();
        // SAFETY: the caller's contract for `realloc` is the system's.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The allocations `f` makes on this thread while it runs.
fn counted<T>(f: impl FnOnce() -> T) -> u64 {
    let before = ASKED.with(Cell::get);
    let value = f();
    let after = ASKED.with(Cell::get);
    drop(value);
    after - before
}

/// The document lifecycle example, as the benchmarks read it.
fn document() -> Statechart {
    let xml = include_str!("../examples/document_lifecycle.scxml");
    parse_xml(xml).expect("the example reads")
}

/// `n` states in a row, each with a transition to the next and the last one
/// final: the chain of the benchmarks.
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

/// One parallel state of `regions` regions, each `depth` states in a row
/// ending in a final state: the parallel chart of the benchmarks.
fn parallel(regions: usize, depth: usize) -> Statechart {
    let mut region_states = Vec::with_capacity(regions);
    for r in 0..regions {
        let mut children = Vec::with_capacity(depth);
        for d in 0..depth - 1 {
            let mut s = State::atomic(format!("r{r}_s{d}"));
            s.transitions
                .push(Transition::new("next", format!("r{r}_s{}", d + 1)));
            children.push(s);
        }
        children.push(State::final_state(format!("r{r}_s{}", depth - 1)));
        region_states.push(State::compound(
            format!("region{r}"),
            format!("r{r}_s0"),
            children,
        ));
    }
    Statechart::new("par", vec![State::parallel("par", region_states)])
}

/// `n` states in a row, each but the last with three transitions to the
/// next (on `go.a`, on `go` under a condition, and on the list `other more`)
/// and an entry action list that sends with an id and a delay and raises
/// inside an `<if>`. The chart is valid and draws warnings.
fn busy(n: usize) -> Statechart {
    let mut states = Vec::with_capacity(n);
    for i in 0..n - 1 {
        let next = format!("s{}", i + 1);
        let mut s = State::atomic(format!("s{i}"));
        s.transitions.push(Transition::new("go.a", next.as_str()));
        let mut guarded = Transition::new("go", next.as_str());
        guarded.guard = Some("ready".into());
        s.transitions.push(guarded);
        s.transitions.push(Transition::new("other more", next));
        s.on_entry.push(Action {
            kind: ActionKind::Send {
                message: SendMessage::event("ping"),
                target: None,
                send_type: None,
                id: Some(ValueOrExpr::Value(format!("send{i}").into())),
                delay: Some(ValueOrExpr::Value("PT1S".into())),
            },
        });
        s.on_entry.push(Action {
            kind: ActionKind::If {
                cond: "ready".into(),
                actions: vec![Action::raise("inner")],
                else_ifs: Vec::new(),
                else_actions: None,
            },
        });
        states.push(s);
    }
    states.push(State::final_state(format!("s{}", n - 1)));
    Statechart::new("s0", states)
}

/// The passes measured, by name: the passes of validation, then one parse
/// of every event attribute of the chart and one resolve with its
/// fingerprint, which the bounds below are stated against.
const PASSES: [&str; 8] = [
    "validate",
    "validate_all",
    "validate_structure",
    "validate_liveness",
    "warnings",
    "validate_report",
    "parse_events",
    "resolve_fingerprint",
];

/// The allocations of one run of the pass named `pass` on `chart`.
fn measured(pass: &str, chart: &Statechart) -> u64 {
    match pass {
        "validate" => counted(|| assert_eq!(validate(chart), Ok(()))),
        "validate_all" => counted(|| assert!(validate_all(chart).is_empty())),
        "validate_structure" => counted(|| assert_eq!(validate_structure(chart), Ok(()))),
        "validate_liveness" => counted(|| assert_eq!(validate_liveness(chart), Ok(()))),
        "warnings" => counted(|| warnings(chart)),
        "validate_report" => counted(|| assert!(validate_report(chart).valid)),
        "parse_events" => counted(|| {
            for state in chart.iter_all_states() {
                for event in state.transitions.iter().filter_map(|t| t.event.as_deref()) {
                    assert!(EventDescriptor::parse_list(event).is_some());
                }
            }
        }),
        "resolve_fingerprint" => counted(|| resolve(chart).map(|resolved| resolved.fingerprint())),
        _ => unreachable!("no pass {pass}"),
    }
}

/// The benchmark charts and the busy chains, by name.
fn charts() -> Vec<(&'static str, Statechart)> {
    vec![
        ("document_5states", document()),
        ("chain/10", chain(10)),
        ("chain/50", chain(50)),
        ("chain/500", chain(500)),
        ("parallel_4x10", parallel(4, 10)),
        ("busy/50", busy(50)),
        ("busy/500", busy(500)),
        ("chain_with_data/500", chain_with_data(500)),
    ]
}

/// Prints the allocations of every pass on every chart, one line each, and
/// the slope of each pass per state between the chains of 50 and 500.
#[test]
fn allocation_table() {
    let charts = charts();
    warm_up();
    for pass in PASSES {
        for (name, chart) in &charts {
            eprintln!("count {pass} {name} {}", measured(pass, chart));
        }
        for (label, shape) in [
            ("chain", chain as fn(usize) -> Statechart),
            ("busy", busy),
            ("chain_with_data", chain_with_data),
        ] {
            eprintln!("slope {pass} {label} {:.2}", slope(pass, shape));
        }
    }
}

/// The growth per state of the allocations of `pass` between `shape(50)`
/// and `shape(500)`.
fn slope(pass: &str, shape: fn(usize) -> Statechart) -> f64 {
    let small = measured(pass, &shape(50));
    let large = measured(pass, &shape(500));
    (large as f64 - small as f64) / 450.0
}

/// Room for the lists and maps of a pass that double as the chart grows,
/// per state, between 50 and 500 states.
const DOUBLING: f64 = 0.1;

/// The semantic pass parses each event attribute once, for its own rule and
/// for the conflict rule, walks each state's actions once with one stack
/// for the whole chart, and builds the conflict map only for a state with
/// two rows to compare. So beyond the structural pass, validation allocates
/// per state what one parse of its event attributes takes, and one map for
/// a state of the busy chain, which has two guardless rows.
#[test]
fn the_semantic_pass_allocates_one_parse_of_each_event_list_per_state() {
    for (shape, maps) in [(chain as fn(usize) -> Statechart, 0.0), (busy, 1.0)] {
        warm_up();
        let own = slope("validate", shape) - slope("validate_structure", shape);
        let parse = slope("parse_events", shape);
        assert!(
            own <= parse + maps + DOUBLING,
            "{own:.2} allocations per state beyond the structural pass, \
             {parse:.2} to parse the event lists and {maps} for the conflict map"
        );
    }
}

/// `n` states in a row as [`chain`] builds them, each declaring one data
/// item.
fn chain_with_data(n: usize) -> Statechart {
    let mut chart = chain(n);
    for (i, state) in chart.states.iter_mut().enumerate() {
        if i + 1 < n {
            state.datamodel.items.push(DataItem::new(format!("d{i}")));
        }
    }
    chart
}

/// The data model rule writes no text for a data item it does not report:
/// a data item adds no allocation to validation beyond the set of ids,
/// which doubles.
#[test]
fn the_data_model_rule_allocates_nothing_per_item_it_accepts() {
    warm_up();
    let with = slope("validate", chain_with_data);
    let without = slope("validate", chain);
    assert!(
        with <= without + DOUBLING,
        "{with:.2} allocations per state with a data item, {without:.2} without"
    );
}

/// The warnings parse each event attribute once and walk the states and
/// their actions with one stack each; a trie of descriptors is built only
/// for a state with two rows or more, in three blocks (the roots per delay,
/// the end flags and the edges). So per state they allocate one parse of its
/// event attributes, one text per warning, and three blocks on the busy
/// chain. Without a pre-order of the chart, a chain with no warning costs
/// beyond its parses no more than the walk's stack.
#[test]
fn the_warnings_allocate_one_parse_of_each_event_list_per_state() {
    for (shape, tries) in [(chain as fn(usize) -> Statechart, 0.0), (busy, 3.0)] {
        warm_up();
        let own = slope("warnings", shape);
        let parse = slope("parse_events", shape);
        let texts =
            (warnings(&shape(500)).len() as f64 - warnings(&shape(50)).len() as f64) / 450.0;
        assert!(
            own <= parse + texts + tries + DOUBLING,
            "{own:.2} allocations per state, {parse:.2} to parse the event lists, \
             {texts:.2} texts and {tries} for the tries"
        );
    }
    let chart = chain(500);
    let fixed = measured("warnings", &chart).saturating_sub(measured("parse_events", &chart));
    eprintln!("warnings beyond the parses on a chain of 500: {fixed}");
    assert!(
        fixed <= 4,
        "{fixed} allocations beyond the parses on a chain of 500"
    );
}

/// The report finds its errors, its warnings and its counts over one
/// pre-order of the chart, and walks it no second time: on a chain of 500
/// states it allocates beyond the errors, the parses of the warnings and
/// the resolved chart's fingerprint only the few texts the report holds.
#[test]
fn the_report_numbers_the_states_once() {
    warm_up();
    let chart = chain(500);
    let report = measured("validate_report", &chart);
    let parts = measured("validate_all", &chart)
        + measured("parse_events", &chart)
        + measured("resolve_fingerprint", &chart);
    let rest = report.saturating_sub(parts);
    eprintln!("report {report}, parts {parts}, rest {rest}");
    assert!(
        rest <= 8,
        "{report} allocations for the report, {parts} for its parts: {rest} more"
    );
}

/// A first run of every pass, so that one-time set-up of the thread is not
/// counted.
fn warm_up() {
    let chart = document();
    for pass in PASSES {
        measured(pass, &chart);
    }
}
