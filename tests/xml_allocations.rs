//! The allocations of the XML export, counted by a counting allocator, held
//! under a ceiling for every chart and against growth as the chart grows
//! tenfold.
//!
//! The export writes into a sink that keeps no text, so the count is the
//! exporter's own work, its checks before the first byte included.

#![cfg(feature = "xml")]

#[path = "common/allocations.rs"]
pub mod allocations;

use allocations::{Counts, Discard, counted, over_bounds, shapes};
use scxml::export::xml::write_xml;
use scxml::model::Statechart;

/// The allocations of one XML export of `chart`.
fn measured(chart: &Statechart) -> u64 {
    let mut sink = Discard::default();
    let (count, xml) = counted(|| write_xml(chart, &mut sink));
    assert!(xml.is_ok(), "the XML export failed: {xml:?}");
    assert!(sink.bytes > 0, "the XML export wrote nothing");
    count
}

/// The most allocations the XML export of a chart here may take. The
/// export writes every id of an id list straight into the sink, and its
/// checks walk the chart with stacks that grow only with its depth, so a
/// chart without actions allocates a few times whatever its size. One
/// allocation for each state or for each transition of a chart of 500
/// states is over it.
const CEILING: u64 = 64;

/// How many times the allocations of a chart may grow when it grows from
/// 500 to 5,000 states.
const GROWTH: u64 = 2;

#[test]
fn the_xml_export_allocates_a_near_constant_number_of_times_as_the_chart_grows() {
    let shapes = shapes();
    let mut counts: Vec<Counts> = Vec::with_capacity(shapes.len());
    for (shape, charts, sizes) in &shapes {
        counts.push((*shape, *sizes, [measured(&charts[0]), measured(&charts[1])]));
    }
    let over = over_bounds("XML", &counts, CEILING, GROWTH);
    assert!(over.is_empty(), "{}", over.join("\n"));
}
