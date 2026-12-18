//! The allocations of a walk over every state of a chart, counted by a
//! counting allocator, held under a ceiling for every chart and against
//! growth as the chart grows tenfold.

#[path = "common/allocations.rs"]
pub mod allocations;

use allocations::{Counts, counted, over_bounds, shapes};
use scxml::model::Statechart;

/// The allocations of one walk of `Statechart::iter_all_states` to its end
/// and of one `Statechart::find_state` of the last state, which walks every
/// state.
fn measured(chart: &Statechart) -> u64 {
    let last = chart.iter_all_states().last().map(|s| s.id.clone());
    let last = last.as_deref().unwrap_or_default();
    let (count, (states, found)) = counted(|| {
        let states = chart.iter_all_states().count();
        let found = chart.find_state(last).is_some();
        (states, found)
    });
    assert!(states > 0, "the walk saw no state");
    assert!(found, "the last state was not found");
    count
}

/// The most allocations one walk and one search of a chart here may take:
/// the walk keeps one stack, which grows only with the children of the
/// states it holds. One allocation for each state of a chart of 500 states
/// is over it.
const CEILING: u64 = 32;

/// How many times the allocations of a chart may grow when it grows from
/// 500 to 5,000 states.
const GROWTH: u64 = 2;

#[test]
fn a_walk_over_every_state_allocates_a_near_constant_number_of_times_as_the_chart_grows() {
    let shapes = shapes();
    let mut counts: Vec<Counts> = Vec::with_capacity(shapes.len());
    for (shape, charts, sizes) in &shapes {
        counts.push((*shape, *sizes, [measured(&charts[0]), measured(&charts[1])]));
    }
    let over = over_bounds("walk", &counts, CEILING, GROWTH);
    assert!(over.is_empty(), "{}", over.join("\n"));
}
