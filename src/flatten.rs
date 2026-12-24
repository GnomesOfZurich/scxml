use std::collections::HashSet;

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use crate::model::state::StateKind;
use crate::model::{Statechart, Visit};

/// A state as [`flatten`] lists it: its id, kind, parent and depth, and
/// whether the chart enters it first.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct FlatState {
    /// State identifier.
    pub id: CompactString,
    /// What kind of state this is.
    pub kind: StateKind,
    /// Parent state id, if nested.
    pub parent: Option<CompactString>,
    /// Whether this is a state the chart enters first: one its initial list
    /// names, or its first top-level state when the list is empty. Every
    /// state the list names is marked, and every state with such an id.
    pub initial: bool,
    /// Nesting depth (0 = top level); `u32::MAX` for a depth that does not
    /// fit a `u32`.
    pub depth: u32,
}

/// A flat transition representation for frontend rendering.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
pub struct FlatTransition {
    /// Source state id.
    pub source: CompactString,
    /// Target state id.
    pub target: CompactString,
    /// Triggering event, if any.
    pub event: Option<CompactString>,
    /// Guard condition name, if any.
    pub guard: Option<CompactString>,
}

/// Flatten a statechart into lists of states and transitions suitable for
/// frontend rendering.
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use scxml::{parse_xml, flatten};
///
/// let xml = r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
///         <state id="a"><transition event="go" target="b"/></state>
///         <final id="b"/>
///     </scxml>
/// "#;
/// let chart = parse_xml(xml).unwrap();
/// let (states, transitions) = flatten(&chart);
/// assert_eq!(states.len(), 2);
/// assert_eq!(transitions.len(), 1);
/// # }
/// ```
///
/// Takes the states in one pass of the chart's
/// [`walk`](Statechart::walk), which keeps its own stack, so every state at
/// every depth is listed, in document order, with its parent and its depth.
/// Transitions are denormalized to source→target pairs (one per target for
/// multi-target transitions), by source state in document order, then each
/// state's transitions in the order written.
///
/// For each transition as one edge with all its targets, its event
/// descriptors, guard, delay, quorum and type as fields, and every default
/// state resolved, see [`export::graph`](crate::export::graph), which reads
/// a resolved chart.
pub fn flatten(chart: &Statechart) -> (Vec<FlatState>, Vec<FlatTransition>) {
    let (state_count, trans_count) = {
        let mut sc = 0;
        let mut tc = 0;
        for s in chart.iter_all_states() {
            sc += 1;
            tc += s.transitions.len();
        }
        (sc, tc)
    };
    let mut states = Vec::with_capacity(state_count);
    let mut transitions = Vec::with_capacity(trans_count);
    let entered: HashSet<&str> = crate::resolve::chart_default_entry(chart)
        .iter()
        .map(|id| id.as_str())
        .collect();

    for visit in chart.walk() {
        let Visit::Enter {
            state,
            parent,
            depth,
            ..
        } = visit
        else {
            continue;
        };
        states.push(FlatState {
            id: state.id.clone(),
            kind: state.kind,
            parent: parent.map(|p| p.id.clone()),
            initial: entered.contains(state.id.as_str()),
            depth: u32::try_from(depth).unwrap_or(u32::MAX),
        });
        for t in &state.transitions {
            for target in &t.targets {
                transitions.push(FlatTransition {
                    source: state.id.clone(),
                    target: target.clone(),
                    event: t.event.clone(),
                    guard: t.guard.clone(),
                });
            }
        }
    }

    (states, transitions)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{State, Transition};

    #[test]
    fn flatten_simple_chart() {
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions.push(Transition::new("go", "b"));
                    s
                },
                {
                    let mut s = State::atomic("b");
                    s.transitions.push(Transition::new("done", "end"));
                    s
                },
                State::final_state("end"),
            ],
        );

        let (states, transitions) = flatten(&chart);
        assert_eq!(states.len(), 3);
        assert_eq!(transitions.len(), 2);
        assert!(states[0].initial);
        assert_eq!(states[0].depth, 0);
    }

    #[test]
    fn flatten_nested_chart() {
        let chart = Statechart::new(
            "main",
            vec![State::compound(
                "main",
                "child_a",
                vec![
                    {
                        let mut s = State::atomic("child_a");
                        s.transitions.push(Transition::new("next", "child_b"));
                        s
                    },
                    State::atomic("child_b"),
                ],
            )],
        );

        let (states, _) = flatten(&chart);
        assert_eq!(states.len(), 3); // main + child_a + child_b
        assert_eq!(states[0].depth, 0);
        assert_eq!(states[1].depth, 1);
        assert_eq!(states[1].parent.as_deref(), Some("main"));
    }

    #[test]
    fn flatten_marks_every_initial_target() {
        let chart = crate::builder::StatechartBuilder::new("p")
            .initial(["a", "b"])
            .parallel("p", |p| {
                p.compound("r1", "a", |r| r.state("a", |_| {}));
                p.compound("r2", "b", |r| r.state("b", |_| {}));
            })
            .build();
        let (states, _) = flatten(&chart);
        let marked: Vec<&str> = states
            .iter()
            .filter(|s| s.initial)
            .map(|s| s.id.as_str())
            .collect();
        assert_eq!(marked, ["a", "b"]);
        // An empty list marks the first top-level state.
        let chart = chart.with_initial(Vec::<&str>::new());
        let (states, _) = flatten(&chart);
        let marked: Vec<&str> = states
            .iter()
            .filter(|s| s.initial)
            .map(|s| s.id.as_str())
            .collect();
        assert_eq!(marked, ["p"]);
    }
}
