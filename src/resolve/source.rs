//! From a row of the resolved chart back to the transition written in the
//! source chart, so a host reads its annotations without parsing again.

use super::{ResolvedChart, StateId, TransitionId};
use crate::model::{State, Statechart, Transition, Visit};

impl ResolvedChart {
    /// The state that defines the row `id`, and the row's position among
    /// that state's transitions in the order written, counted from 0.
    /// Returns `None` when the table holds no such row or its state does not
    /// list it.
    ///
    /// The position indexes the source state's [`State::transitions`].
    /// `resolve` lists a state's rows in the order written and keeps every
    /// transition of a state that is not a history state, so the row is the
    /// state's transition at this index. The search is linear in the rows of
    /// the state.
    pub fn transition_origin(&self, id: TransitionId) -> Option<(StateId, usize)> {
        let source = self.transition(id)?.source;
        let index = self
            .state(source)?
            .transitions
            .iter()
            .position(|&t| t == id)?;
        Some((source, index))
    }
}

/// The states of a source chart by [`StateId`], for reading what the
/// resolved chart leaves out: the [`Extension`](crate::Extension)
/// attributes of states and transitions, and each transition as written.
///
/// Use it with the chart the resolved chart was built from. With another
/// chart, a lookup whose state ids differ answers `None`, and one whose ids
/// agree reads that chart's transition. The line and column of a transition
/// in an XML source are in the `SpanTable` the XML reader can return
/// (feature `xml`), keyed by the same [`TransitionId`].
///
/// # Annotations
///
/// A host annotates a chart with attributes of the extension namespace,
/// `http://gnomes.dev/scxml`. The XML reader keeps them on the chart, each
/// state and each transition. The crate interprets only `gnomes:quorum`, as
/// [`Transition::quorum`]. `resolve` drops the rest, so they change neither
/// the resolved chart nor its fingerprint. A host checks the names against
/// its own register with [`Statechart::extension_names`] and reads the
/// values through this map:
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use scxml::resolve::SourceMap;
/// use scxml::{TransitionId, parse_xml, resolve};
///
/// let chart = parse_xml(r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml"
///            version="1.0" initial="draft">
///         <state id="draft">
///             <transition event="submit" target="review" gnomes:message="order.submit"/>
///         </state>
///         <final id="review"/>
///     </scxml>
/// "#).unwrap();
/// let ir = resolve(&chart).unwrap();
/// let map = SourceMap::new(&chart);
/// let row = map.transition(&ir, TransitionId::new(0)).unwrap();
/// assert_eq!(row.source().id, "draft");
/// assert_eq!(row.extension("message"), Some("order.submit"));
/// assert!(chart.extension_names().contains("message"));
/// # }
/// ```
#[derive(Debug, Clone)]
pub struct SourceMap<'c> {
    states: Vec<&'c State>,
}

impl<'c> SourceMap<'c> {
    /// The map of `chart`'s states in pre-order, the order of
    /// [`ResolvedChart::states`].
    pub fn new(chart: &'c Statechart) -> Self {
        let states = chart
            .walk()
            .filter_map(|visit| match visit {
                Visit::Enter { state, .. } => Some(state),
                Visit::Leave { .. } => None,
            })
            .collect();
        Self { states }
    }

    /// The source state at `id`, `None` past the last state.
    pub fn state(&self, id: StateId) -> Option<&'c State> {
        self.states.get(id.index()).copied()
    }

    /// The transition written for the row `id` of `ir`, with the state that
    /// defines it. Returns `None` when `ir` holds no such row, when the
    /// source state's id is not the resolved state's, or when the source
    /// state has no transition at the row's position
    /// ([`ResolvedChart::transition_origin`]).
    pub fn transition(
        &self,
        ir: &ResolvedChart,
        id: TransitionId,
    ) -> Option<WrittenTransition<'c>> {
        let (state, index) = ir.transition_origin(id)?;
        let source = self.state(state)?;
        if source.id != ir.state(state)?.id {
            return None;
        }
        let transition = source.transitions.get(index)?;
        Some(WrittenTransition {
            state,
            index,
            source,
            transition,
        })
    }
}

/// A row of the resolved chart as it was written: the state that defines it
/// and the transition itself, from a [`SourceMap`].
#[derive(Debug, Clone, Copy)]
pub struct WrittenTransition<'c> {
    state: StateId,
    index: usize,
    source: &'c State,
    transition: &'c Transition,
}

impl<'c> WrittenTransition<'c> {
    /// The position of the state that defines the transition.
    pub fn state(&self) -> StateId {
        self.state
    }

    /// The transition's position among its state's transitions, in the
    /// order written, counted from 0.
    pub fn index(&self) -> usize {
        self.index
    }

    /// The state that defines the transition, as written.
    pub fn source(&self) -> &'c State {
        self.source
    }

    /// The transition as written.
    pub fn transition(&self) -> &'c Transition {
        self.transition
    }

    /// The value of the transition's extension attribute `name` (`step` for
    /// `gnomes:step`), or `None` when the transition carries none. A repeated
    /// name, which `validate` refuses, gives the first value.
    pub fn extension(&self, name: &str) -> Option<&'c str> {
        self.transition
            .extensions
            .iter()
            .find(|e| e.name == name)
            .map(|e| e.value.as_str())
    }
}
