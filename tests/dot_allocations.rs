//! The allocations of the DOT export, counted by a counting allocator, held
//! under a ceiling for every chart and against growth as the chart grows
//! tenfold.
//!
//! The export writes into a sink that keeps no text, so the count is the
//! exporter's own work.

#![cfg(feature = "export")]

#[path = "common/allocations.rs"]
pub mod allocations;

use allocations::{Counts, Discard, compound, counted, flat, over_bounds, parallel};
use scxml::export::dot::{DotOptions, write_dot_with};
use scxml::model::Statechart;

/// The allocations of one DOT export of `chart` drawn with `options`.
fn measured((chart, options): &(Statechart, DotOptions)) -> u64 {
    let mut sink = Discard::default();
    let (count, dot) = counted(|| write_dot_with(chart, options, &mut sink));
    assert!(dot.is_ok(), "the DOT export failed");
    assert!(sink.bytes > 0, "the DOT export wrote nothing");
    count
}

/// `chart` drawn with every state folded, or unfolded.
fn drawn(chart: Statechart, folded: bool) -> (Statechart, DotOptions) {
    let options = if folded {
        DotOptions::folding(chart.iter_all_states().map(|s| s.id.clone()))
    } else {
        DotOptions::default()
    };
    (chart, options)
}

/// The most allocations the DOT export of a chart here may take. The export
/// resolves the transitions of the drawn states once, into lists of the
/// whole chart, writes every line straight into the sink and keeps the
/// lines to or from a folded state in one string, so what it allocates grows
/// only as those lists and that string double: 32 to 80 times for these
/// charts. One allocation for each state or for each line of a chart of 500
/// states is over it.
const CEILING: u64 = 128;

/// How many times the allocations of a chart may grow when it grows from
/// 500 to 5,000 states: lists that double add a few allocations, where one
/// allocation for each state adds thousands.
const GROWTH: u64 = 2;

#[test]
fn the_dot_export_allocates_a_near_constant_number_of_times_as_the_chart_grows() {
    // Each shape at 500 states and at 5,000. A folded compound state is
    // drawn as one node, and each edge to or from it is drawn once, however
    // many transitions draw it alike.
    let shapes = [
        (
            "flat",
            [drawn(flat(500), false), drawn(flat(5_000), false)],
            ["500", "5000"],
        ),
        (
            "compound",
            [
                drawn(compound(50, 10), false),
                drawn(compound(500, 10), false),
            ],
            ["50 x 10", "500 x 10"],
        ),
        (
            "folded compound",
            [
                drawn(compound(50, 10), true),
                drawn(compound(500, 10), true),
            ],
            ["50 x 10", "500 x 10"],
        ),
        (
            "parallel",
            [
                drawn(parallel(10, 50), false),
                drawn(parallel(100, 50), false),
            ],
            ["10 x 50", "100 x 50"],
        ),
    ];
    let mut counts: Vec<Counts> = Vec::with_capacity(shapes.len());
    for (shape, charts, sizes) in &shapes {
        counts.push((*shape, *sizes, [measured(&charts[0]), measured(&charts[1])]));
    }
    let over = over_bounds("DOT", &counts, CEILING, GROWTH);
    assert!(over.is_empty(), "{}", over.join("\n"));
}
