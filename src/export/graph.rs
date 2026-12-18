//! A resolved chart as a graph of its states and transitions, each part a
//! field of its own, for a program that lays out and draws a chart itself.
//!
//! [`state_graph`] reads a [`ResolvedChart`] and gives a [`StateGraph`]:
//!
//! - one [`GraphNode`] per state, with its id, kind, parent, depth, the
//!   states it enters by default and, for a history state, its default;
//! - one [`GraphEdge`] per transition, with its source, every target in one
//!   list, its event descriptors, guard text, delay, quorum and type, each a
//!   field of its own and none encoded into a text syntax;
//! - the chart's first states.
//!
//! Node `i` is the state at [`StateId`] `i` of the resolved chart and edge
//! `j` the transition at [`TransitionId`] `j`. A program reads what the
//! graph leaves out from the resolved chart at the same position: the
//! actions (entry, exit, initial, transition and history default actions),
//! the invocations, the data models, the done data, the entry and exit sets,
//! and the chart's script, name, binding and data model language. The graph
//! holds no coordinates: the layout is the drawing program's.
//!
//! # The rules
//!
//! The graph computes no default of its own: it reads those of the resolved
//! chart, which `resolve` derives by the crate's one default-entry rule.
//!
//! - The chart enters its `initial` states, or its first state when it names
//!   none (SCXML 3.2, 3.2.1): [`StateGraph::initial`].
//! - A compound state enters its declared initial states, which may lie
//!   deeper than its children, or, with neither an `initial` attribute nor
//!   an `<initial>` child, its first child state (3.1.4), which the crate
//!   takes as its first child that is not a history state:
//!   [`GraphNode::initial`].
//! - A `<history>` holds one transition whose target is its default
//!   (3.10.2): [`GraphHistoryDefault::Written`]. The crate also reads a
//!   history state that writes no transition: it takes its parent's default
//!   entry, [`GraphHistoryDefault::ParentsDefault`]. That is a compound
//!   parent's initial states, or its first child that is not a history state
//!   when those name a history state, and every region of a parallel parent.
//!   The parent lists those states once, in
//!   [`GraphNode::default_for_history`], however many history children take
//!   them.
//!
//! # Order and size
//!
//! Every parent comes before its children, and siblings keep document order,
//! so a program builds the tree in one pass. Every list of the graph is a
//! list the resolved chart stores, by id, but a parent's
//! `default_for_history`, which lists each child at most once: the graph is
//! linear in the resolved chart.
//!
//! # What it refuses
//!
//! The graph is built after the structural tier of [`ResolvedChart::check`],
//! its rules 1 to 9, under the default [`ResolveLimits`] or, with
//! [`state_graph_with`], under the caller's, whose depth limit it applies.
//! Its refusal is returned unchanged as an [`IrError`], which `?` carries
//! into [`ScxmlError::Ir`](crate::ScxmlError::Ir). A chart that `resolve`
//! built always passes it. A chart read from outside whose derived fields
//! disagree with the fields they derive from, which the full tier refuses,
//! is drawn as stored. A chart that `resolve` refuses, such as a draft with a target
//! that names no state, has no resolved chart and so no graph; the DOT
//! exporter draws it from the model.
//!
//! # Which to use
//!
//! [`dot`](super::dot) writes Graphviz DOT, which Graphviz lays out,
//! compound states included. The graph is for a program that lays out and
//! draws the chart itself, for example with ELK, Cytoscape.js or React Flow:
//! it folds compound states by `parent` and marks the states of a
//! configuration by their ids. [`flatten`](crate::flatten::flatten) lists
//! the states, and one row per target of each transition, from the model.
//!
//! # The JSON form
//!
//! Through serde every type writes each of its fields, `null` for an absent
//! value. This is layout 1 of the form. [`STATE_GRAPH_SCHEMA`] is its closed
//! JSON schema, shipped with the crate as
//! `schema/state-graph.layout-1.schema.json`.
//!
//! The form evolves by one rule. Each layout has one closed schema, and the
//! schema of a released layout is never edited: a field added, removed or
//! retyped makes a new layout, with a schema file of its own.
//!
//! ```rust
//! # #[cfg(feature = "xml")]
//! # {
//! use scxml::export::graph::{GraphHistoryDefault, state_graph};
//! use scxml::{parse_xml, resolve};
//!
//! let chart = parse_xml(r#"
//!     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0">
//!         <state id="draft">
//!             <history id="last"/>
//!             <state id="editing"><transition event="submit" target="review"/></state>
//!             <state id="review"/>
//!         </state>
//!     </scxml>
//! "#).unwrap();
//! let graph = state_graph(&resolve(&chart).unwrap()).unwrap();
//!
//! assert_eq!(graph.initial, ["draft"]);
//! let draft = &graph.nodes[0];
//! assert_eq!(draft.initial, ["editing"]);
//! assert_eq!(draft.default_for_history, ["editing"]);
//! let last = &graph.nodes[1];
//! assert_eq!(last.parent.as_deref(), Some("draft"));
//! assert_eq!(last.history_default, Some(GraphHistoryDefault::ParentsDefault));
//! let submit = &graph.edges[0];
//! assert_eq!(submit.source, "editing");
//! assert_eq!(submit.targets, ["review"]);
//! # }
//! ```

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use crate::model::state::StateKind;
use crate::model::transition::TransitionType;
use crate::resolve::entry_exit::parents_default;
use crate::resolve::{
    EventDescriptor, GuardId, HistoryDefaultTargets, IrError, IrTable, IsoDuration, ResolveLimits,
    ResolvedChart, StateId, TransitionId,
};

/// The closed JSON schema (draft 2020-12) of layout 1 of a [`StateGraph`] as
/// serde writes it: every field present, `null` for an absent value, and no
/// other property at any level. It is
/// `schema/state-graph.layout-1.schema.json`, shipped with the crate, and is
/// never edited once released: a new layout comes with a schema of its own.
pub const STATE_GRAPH_SCHEMA: &str = include_str!("../../schema/state-graph.layout-1.schema.json");

/// A resolved chart as nodes and edges: node `i` is the state at
/// [`StateId`] `i`, edge `j` the transition at [`TransitionId`] `j`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StateGraph {
    /// The states the chart enters first, by id: its `initial` list, or its
    /// first top-level state when the list is empty
    /// ([`ResolvedChart::initial`]).
    pub initial: Vec<CompactString>,
    /// One node per state, in document order, so every parent comes before
    /// its children.
    pub nodes: Vec<GraphNode>,
    /// One edge per transition, in the order of the resolved chart's table.
    pub edges: Vec<GraphEdge>,
}

/// A state of the graph.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GraphNode {
    /// The state's id.
    pub id: CompactString,
    /// The state's kind.
    pub kind: StateKind,
    /// The id of the state's parent; `None` for a top-level state.
    pub parent: Option<CompactString>,
    /// The state's nesting depth, 0 at the top level.
    pub depth: u32,
    /// The states a compound state enters by default, by id
    /// ([`ResolvedState::initial`](crate::ResolvedState::initial)): its
    /// declared `initial` list, or its first child that is not a history
    /// state. Empty for every other kind.
    pub initial: Vec<CompactString>,
    /// The default of a history state, as the resolved chart stores it:
    /// `Some` for a history state, `None` for every other state.
    pub history_default: Option<GraphHistoryDefault>,
    /// The states a child of this state enters when its default is
    /// [`GraphHistoryDefault::ParentsDefault`], by id, listed once for all
    /// such children; empty when no child's default is.
    pub default_for_history: Vec<CompactString>,
}

/// The default of a history state: the states it enters when its parent has
/// no recorded configuration.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum GraphHistoryDefault {
    /// The history state writes a transition: its targets.
    Written {
        /// The ids of the targets in document order, without repeats.
        targets: Vec<CompactString>,
    },
    /// The history state writes no transition: it enters its parent's
    /// [`default_for_history`](GraphNode::default_for_history).
    ParentsDefault,
}

/// A transition of the graph, every target in the one edge.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GraphEdge {
    /// The id of the state that defines the transition.
    pub source: CompactString,
    /// The ids of its targets in document order, without repeats; empty for
    /// a transition without a target.
    pub targets: Vec<CompactString>,
    /// The canonical descriptors of its `event` attribute; empty for an
    /// eventless transition.
    pub descriptors: Vec<EventDescriptor>,
    /// The text of its guard, trimmed; `None` when its `cond` is absent or
    /// blank.
    pub guard: Option<CompactString>,
    /// The delay of a timed transition; `None` when it has none.
    pub delay: Option<IsoDuration>,
    /// Its approval quorum; `None` when it has none.
    pub quorum: Option<u32>,
    /// External or internal, as written.
    pub transition_type: TransitionType,
}

/// The graph of `ir`, after the structural tier of its check under the
/// default [`ResolveLimits`]: [`state_graph_with`] with
/// `ResolveLimits::default()`.
pub fn state_graph(ir: &ResolvedChart) -> Result<StateGraph, IrError> {
    state_graph_with(ir, &ResolveLimits::default())
}

/// The graph of `ir`, after the structural tier of its check under
/// `limits`, whose depth limit it applies.
///
/// It returns the tier's refusal unchanged. It then builds the graph in one
/// pass over the states and one over the transitions.
pub fn state_graph_with(ir: &ResolvedChart, limits: &ResolveLimits) -> Result<StateGraph, IrError> {
    ir.check_structure_with(limits)?;
    let chart = Holder {
        state: None,
        transition: None,
    };
    let initial = ids(ir, &ir.initial, chart)?;
    let mut nodes = Vec::with_capacity(ir.states.len());
    for (i, state) in ir.states.iter().enumerate() {
        let holder = Holder {
            state: Some(StateId::new(position(i))),
            transition: None,
        };
        let parent = match state.parent {
            Some(p) => Some(id(ir, p, holder)?),
            None => None,
        };
        let history_default = match state.history_default.as_ref().map(|d| &d.targets) {
            Some(HistoryDefaultTargets::Written { targets, .. }) => {
                Some(GraphHistoryDefault::Written {
                    targets: ids(ir, targets, holder)?,
                })
            }
            Some(HistoryDefaultTargets::ParentsDefault) => {
                Some(GraphHistoryDefault::ParentsDefault)
            }
            None => None,
        };
        nodes.push(GraphNode {
            id: state.id.clone(),
            kind: state.kind,
            parent,
            depth: state.depth,
            initial: ids(ir, &state.initial, holder)?,
            history_default,
            default_for_history: Vec::new(),
        });
    }
    defaults_for_history(ir, &mut nodes)?;
    let mut edges = Vec::with_capacity(ir.transitions.len());
    for (j, transition) in ir.transitions.iter().enumerate() {
        let holder = Holder {
            state: None,
            transition: Some(TransitionId::new(position(j))),
        };
        let guard = match transition.guard_id {
            Some(g) => Some(guard(ir, g, holder)?),
            None => None,
        };
        edges.push(GraphEdge {
            source: id(ir, transition.source, holder)?,
            targets: ids(ir, &transition.targets, holder)?,
            descriptors: transition.descriptors.clone(),
            guard,
            delay: transition.delay,
            quorum: transition.quorum,
            transition_type: transition.transition_type,
        });
    }
    Ok(StateGraph {
        initial,
        nodes,
        edges,
    })
}

/// Fill in the [`default_for_history`](GraphNode::default_for_history) of
/// every state with a child whose default is its parent's: the targets
/// `parents_default` gives for the first such child, computed once per
/// parent, so each parent lists them once however many children take them.
fn defaults_for_history(ir: &ResolvedChart, nodes: &mut [GraphNode]) -> Result<(), IrError> {
    let index = ir.index();
    let mut listed = vec![false; nodes.len()];
    for (i, state) in ir.states.iter().enumerate() {
        let takes_parents = matches!(
            state.history_default.as_ref().map(|d| &d.targets),
            Some(HistoryDefaultTargets::ParentsDefault)
        );
        let Some(p) = state.parent.filter(|_| takes_parents) else {
            continue;
        };
        let holder = Holder {
            state: Some(StateId::new(position(i))),
            transition: None,
        };
        let out_of_range = || IrError::OutOfRange {
            table: IrTable::States,
            index: position(p.index()),
            state: holder.state,
            transition: None,
        };
        let seen = listed.get_mut(p.index()).ok_or_else(out_of_range)?;
        if *seen {
            continue;
        }
        *seen = true;
        let targets: Vec<StateId> = parents_default(&index, i)
            .into_iter()
            .map(|t| StateId::new(position(t)))
            .collect();
        let targets = ids(ir, &targets, holder)?;
        nodes
            .get_mut(p.index())
            .ok_or_else(out_of_range)?
            .default_for_history = targets;
    }
    Ok(())
}

/// The state or the transition that holds a position, for
/// [`IrError::OutOfRange`].
#[derive(Clone, Copy)]
struct Holder {
    state: Option<StateId>,
    transition: Option<TransitionId>,
}

/// The id of the state at `at`, or the refusal of a position out of the
/// state table, held by `holder`.
fn id(ir: &ResolvedChart, at: StateId, holder: Holder) -> Result<CompactString, IrError> {
    ir.states
        .get(at.index())
        .map(|s| s.id.clone())
        .ok_or(IrError::OutOfRange {
            table: IrTable::States,
            index: position(at.index()),
            state: holder.state,
            transition: holder.transition,
        })
}

/// The text of the guard at `at`, or the refusal of a position out of the
/// guard table, held by `holder`.
fn guard(ir: &ResolvedChart, at: GuardId, holder: Holder) -> Result<CompactString, IrError> {
    ir.guards
        .get(at.index())
        .cloned()
        .ok_or(IrError::OutOfRange {
            table: IrTable::Guards,
            index: position(at.index()),
            state: holder.state,
            transition: holder.transition,
        })
}

/// The ids of the states at `at`, in order, by [`id`].
fn ids(ir: &ResolvedChart, at: &[StateId], holder: Holder) -> Result<Vec<CompactString>, IrError> {
    at.iter().map(|&s| id(ir, s, holder)).collect()
}

/// A position as the `u32` of an id.
fn position(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}
