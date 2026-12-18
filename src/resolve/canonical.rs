//! Canonical ordering of the resolved IR.
//!
//! `resolve` emits states in document order and transitions in document
//! order of their sources. A transition's targets and the initial lists each
//! name a set of states, so their written order carries no meaning; this
//! module puts them in the ordering rule of the [`resolve`](super) module
//! documentation.
//!
//! On a list without history states the order carries no meaning: the
//! structural pass admits such a list only when it is a legal state
//! specification, and on a legal one the entry procedure of Appendix D of
//! the standard enters the same set whatever order the targets are written
//! in, while on a list that holds a state beside its own ancestor it would
//! not. A list that names a history state is refused when some records the
//! history states can hold make it no legal state specification, each
//! history state replaced by its record or default, except in the cases the
//! structural pass leaves to the run. The engines replace every history
//! state of a list before they build the entry set, so on such a list the
//! order carries no meaning either.

use compact_str::CompactString;

use super::{IrIndex, StateId};

/// The states `names` name, in document order and without repeats.
///
/// A name is the position of the first state that carries it, as `index`
/// maps it. A name that names no state of the chart has no position and is
/// left out, so even an invalid chart lowers deterministically.
pub(super) fn targets(names: &[CompactString], index: &IrIndex<'_>) -> Vec<StateId> {
    let mut targets: Vec<StateId> = names
        .iter()
        .filter_map(|name| index.state_id(name))
        .collect();
    targets.sort_unstable();
    targets.dedup();
    targets
}
