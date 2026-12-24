//! A chart with the children of its states written in another order.

use scxml::model::{State, Statechart};

/// FNV-1a over `seed` and `text`.
fn fnv(seed: u64, text: &str) -> u64 {
    seed.to_le_bytes()
        .into_iter()
        .chain(text.bytes())
        .fold(0xcbf2_9ce4_8422_2325, |h, byte| {
            (h ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
        })
}

fn find<'a>(states: &'a mut [State], id: &str) -> Option<&'a mut State> {
    states.iter_mut().find_map(|s| {
        if s.id.as_str() == id {
            Some(s)
        } else {
            find(&mut s.children, id)
        }
    })
}

/// The chart with the children of each state reordered in turn, three times as `seed` draws the
/// order, each kept where `keep` accepts the chart with it; and the number of orders kept.
pub fn reorder_children(
    chart: &Statechart,
    seed: u64,
    keep: impl Fn(&Statechart) -> bool,
) -> (Statechart, usize) {
    let mut out = chart.clone();
    let mut moved = 0;
    let parents: Vec<String> = chart
        .iter_all_states()
        .filter(|s| s.children.len() > 1)
        .map(|s| s.id.to_string())
        .collect();
    for (draw, id) in parents.iter().flat_map(|id| (0..3).map(move |d| (d, id))) {
        let mut candidate = out.clone();
        let Some(state) = find(&mut candidate.states, id) else {
            continue;
        };
        state.children.sort_by_key(|c| fnv(seed ^ draw, &c.id));
        if candidate != out && keep(&candidate) {
            out = candidate;
            moved += 1;
        }
    }
    (out, moved)
}
