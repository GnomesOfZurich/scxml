//! Statechart metrics: state, transition and action counts, nesting depth.

use serde::{Deserialize, Serialize};

use crate::model::action::{nested_lists, state_action_lists};
use crate::model::{Action, StateKind, Statechart, Visit};

/// Summary metrics for a statechart.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StatechartStats {
    /// Total number of states (including nested).
    pub total_states: usize,
    /// Number of atomic (leaf) states.
    pub atomic_states: usize,
    /// Number of compound states.
    pub compound_states: usize,
    /// Number of parallel states.
    pub parallel_states: usize,
    /// Number of final states.
    pub final_states: usize,
    /// Number of history pseudo-states.
    pub history_states: usize,
    /// Total number of transitions.
    pub total_transitions: usize,
    /// Number of guarded transitions.
    pub guarded_transitions: usize,
    /// Number of transitions with a delay.
    pub deadline_transitions: usize,
    /// The depth of the deepest state (0 = flat, 1 = one level of
    /// compound/parallel), at any depth.
    pub max_depth: usize,
    /// Number of data model declarations, the chart's and every state's.
    pub data_items: usize,
    /// Total number of actions across all states (entry, initial, exit and
    /// transition actions, and the `<finalize>` actions of invocations), and
    /// the chart's own `<script>`.
    pub total_actions: usize,
}

/// Compute summary metrics for a statechart.
///
/// Every state at every depth is counted, in one pass of the chart's
/// [`walk`](Statechart::walk), and the actions of each state, nested ones
/// included, on a stack of their own: nothing recurses per level of states
/// or of actions.
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use scxml::{parse_xml, stats};
///
/// let xml = r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
///         <state id="a"><transition event="go" target="b"/></state>
///         <final id="b"/>
///     </scxml>
/// "#;
/// let chart = parse_xml(xml).unwrap();
/// let s = stats(&chart);
/// assert_eq!(s.total_states, 2);
/// assert_eq!(s.final_states, 1);
/// # }
/// ```
pub fn stats(chart: &Statechart) -> StatechartStats {
    let mut s = StatechartStats {
        total_states: 0,
        atomic_states: 0,
        compound_states: 0,
        parallel_states: 0,
        final_states: 0,
        history_states: 0,
        total_transitions: 0,
        guarded_transitions: 0,
        deadline_transitions: 0,
        max_depth: 0,
        data_items: chart.datamodel.items.len(),
        total_actions: usize::from(chart.script.is_some()),
    };

    // One walk of the states, which keeps its own stack, and for each state
    // one walk of its actions on a stack of action lists: nothing here
    // recurses per level of states or of actions.
    let mut lists: Vec<&[Action]> = Vec::new();
    for visit in chart.walk() {
        let Visit::Enter { state, depth, .. } = visit else {
            continue;
        };
        s.total_states += 1;
        s.data_items += state.datamodel.items.len();
        s.max_depth = s.max_depth.max(depth);
        match state.kind {
            StateKind::Atomic => s.atomic_states += 1,
            StateKind::Compound => s.compound_states += 1,
            StateKind::Parallel => s.parallel_states += 1,
            StateKind::Final => s.final_states += 1,
            StateKind::History(_) => s.history_states += 1,
        }
        for t in &state.transitions {
            s.total_transitions += 1;
            if t.guard.is_some() {
                s.guarded_transitions += 1;
            }
            if t.delay.is_some() {
                s.deadline_transitions += 1;
            }
        }
        lists.extend(state_action_lists(state));
        while let Some(list) = lists.pop() {
            s.total_actions += list.len();
            for action in list {
                lists.extend(nested_lists(action));
            }
        }
    }

    s
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{State, Transition};

    #[test]
    fn stats_simple_chart() {
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions
                        .push(Transition::new("go", "b").with_guard("ready"));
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

        let s = stats(&chart);
        assert_eq!(s.total_states, 3);
        assert_eq!(s.atomic_states, 2);
        assert_eq!(s.final_states, 1);
        assert_eq!(s.total_transitions, 2);
        assert_eq!(s.guarded_transitions, 1);
        assert_eq!(s.max_depth, 0);
    }

    #[test]
    fn stats_nested_chart() {
        let chart = Statechart::new(
            "main",
            vec![State::compound(
                "main",
                "child",
                vec![
                    {
                        let mut s = State::atomic("child");
                        s.transitions.push(Transition::new("done", "end"));
                        s
                    },
                    State::final_state("end"),
                ],
            )],
        );

        let s = stats(&chart);
        assert_eq!(s.total_states, 3); // main + child + end
        assert_eq!(s.compound_states, 1);
        assert_eq!(s.max_depth, 1);
    }

    #[test]
    fn stats_counts_actions_without_recursion() {
        const LEVELS: usize = 100_000;
        let total = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut action = crate::model::Action::raise("x");
                for _ in 0..LEVELS {
                    action = crate::model::Action {
                        kind: crate::model::ActionKind::If {
                            cond: "c".into(),
                            actions: vec![action],
                            else_ifs: Vec::new(),
                            else_actions: None,
                        },
                    };
                }
                let mut state = State::atomic("a");
                state.on_entry.push(action);
                stats(&Statechart::new("a", vec![state])).total_actions
            })
            .expect("a thread")
            .join()
            .expect("stats returns");
        assert_eq!(total, LEVELS + 1);
    }
}
