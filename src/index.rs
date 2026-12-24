//! Pre-built index over a statechart's state tree.
//!
//! Building the index walks the tree once. The resulting [`StateIndex`] provides
//! O(1) lookups by state ID and parent ID, used by validation, simulation, and
//! any code that needs fast random access into the state tree.

use std::collections::HashMap;
use std::collections::hash_map::Entry;

use crate::error::{Result, ScxmlError};
use crate::model::{State, Statechart, Visit};

/// Pre-built index over a statechart's state tree.
///
/// Borrows from the `Statechart`; the index is valid as long as the chart is.
///
/// When an id occurs more than once (a chart that validation refuses),
/// [`new`](Self::new) indexes the first occurrence in document order and
/// gives a repeat no entry, so following [`parent`](Self::parent) always
/// ends, and [`try_new`](Self::try_new) refuses the chart.
///
/// ```rust
/// # #[cfg(feature = "xml")]
/// # {
/// use scxml::{parse_xml, StateIndex};
///
/// let chart = parse_xml(r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
///         <state id="a"><transition event="go" target="b"/></state>
///         <final id="b"/>
///     </scxml>
/// "#).unwrap();
///
/// let index = StateIndex::new(&chart);
/// assert_eq!(index.state_count(), 2);
/// assert!(index.get("a").is_some());
/// assert!(index.get("missing").is_none());
/// # }
/// ```
pub struct StateIndex<'a> {
    /// State ID → &State for O(1) lookup.
    states: HashMap<&'a str, &'a State>,
    /// Child state ID → parent state ID.
    parents: HashMap<&'a str, &'a str>,
}

impl<'a> StateIndex<'a> {
    /// Build an index over every state of the chart, at every depth.
    ///
    /// It takes the states in one pass of the chart's
    /// [`walk`](Statechart::walk), which keeps its own stack. When an id
    /// repeats, the first state with it in document order is indexed and a
    /// repeat writes neither map. On a chart without a repeat, `new` and
    /// [`try_new`](Self::try_new) build the same index.
    pub fn new(chart: &'a Statechart) -> Self {
        let mut states = HashMap::new();
        let mut parents = HashMap::new();
        for (state, parent, _) in entered(chart) {
            // First occurrence wins. A repeat writes neither map: writing its
            // parent entry could close a cycle (a state that repeats the id of
            // an ancestor would become its own parent).
            if let Entry::Vacant(slot) = states.entry(state.id.as_str()) {
                slot.insert(state);
                if let Some(parent) = parent {
                    parents.insert(state.id.as_str(), parent.id.as_str());
                }
            }
        }
        Self { states, parents }
    }

    /// Build an index over every state of the chart, refusing a chart that
    /// repeats a state id.
    ///
    /// It takes the states in one pass of the chart's
    /// [`walk`](Statechart::walk), which keeps its own stack, so it indexes
    /// the states at every depth. The refusal is
    /// [`ScxmlError::DuplicateStateId`] for the first repeat in document
    /// order, with its pre-order position ([`Visit`]'s `index`). On a chart
    /// without a repeat, `try_new` and [`new`](Self::new) build the same
    /// index.
    pub fn try_new(chart: &'a Statechart) -> Result<Self> {
        let mut states = HashMap::new();
        let mut parents = HashMap::new();
        for (state, parent, index) in entered(chart) {
            match states.entry(state.id.as_str()) {
                Entry::Occupied(_) => {
                    return Err(ScxmlError::DuplicateStateId {
                        id: state.id.to_string(),
                        index,
                    });
                }
                Entry::Vacant(slot) => {
                    slot.insert(state);
                }
            }
            if let Some(parent) = parent {
                parents.insert(state.id.as_str(), parent.id.as_str());
            }
        }
        Ok(Self { states, parents })
    }

    /// Look up a state by ID.
    pub fn get(&self, id: &str) -> Option<&'a State> {
        self.states.get(id).copied()
    }

    /// Look up the parent state ID of a given state.
    ///
    /// Every parent entry names an id first seen earlier in document order
    /// than the child it belongs to, so following `parent` from any id ends
    /// within [`state_count`](Self::state_count) steps, even when the chart
    /// repeats an id.
    pub fn parent(&self, id: &str) -> Option<&'a str> {
        self.parents.get(id).copied()
    }

    /// Total number of indexed states.
    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    /// Check whether a state ID exists.
    pub fn contains(&self, id: &str) -> bool {
        self.states.contains_key(id)
    }

    /// Iterate over all (id, state) pairs.
    pub fn iter(&self) -> impl Iterator<Item = (&'a str, &'a State)> + '_ {
        self.states.iter().map(|(&k, &v)| (k, v))
    }
}

/// Every state of the chart as the walk enters it, in document order, with
/// the state that holds it and its pre-order position.
fn entered(chart: &Statechart) -> impl Iterator<Item = (&State, Option<&State>, usize)> {
    chart.walk().filter_map(|visit| match visit {
        Visit::Enter {
            state,
            parent,
            index,
            ..
        } => Some((state, parent, index)),
        Visit::Leave { .. } => None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::ScxmlError;

    #[test]
    fn get_returns_a_single_reference() {
        let chart = Statechart::new("a", vec![State::atomic("a"), State::final_state("b")]);
        let index = StateIndex::new(&chart);
        let a: Option<&State> = index.get("a");
        assert!(a.is_some_and(|a| std::ptr::eq(a, &chart.states[0])));
        assert!(index.get("missing").is_none());
        let mut pairs: Vec<(&str, &State)> = index.iter().collect();
        pairs.sort_by_key(|(id, _)| *id);
        assert_eq!(pairs.len(), 2);
        assert!(std::ptr::eq(pairs[1].1, &chart.states[1]));
    }

    #[test]
    fn contains_says_whether_a_state_at_any_depth_has_the_id() {
        let inner = State::compound("b", "c", vec![State::atomic("c")]);
        let chart = Statechart::new("a", vec![State::compound("a", "b", vec![inner])]);
        let index = StateIndex::new(&chart);
        for id in ["a", "b", "c"] {
            assert!(index.contains(id), "{id}");
        }
        for id in ["", "d", "A", "a.b"] {
            assert!(!index.contains(id), "{id:?}");
        }
        assert!(!StateIndex::new(&Statechart::new("a", Vec::new())).contains("a"));
    }

    /// The chain `ids[0] > ids[1] > ...`, each state the only child of the
    /// one before it.
    fn chain(ids: &[String]) -> Statechart {
        let mut ids = ids.iter().rev();
        let last = ids.next().expect("a state");
        let mut state = State::atomic(last.as_str());
        for id in ids {
            let child = state.id.clone();
            state = State::compound(id.as_str(), child, vec![state]);
        }
        Statechart::new(state.id.clone(), vec![state])
    }

    #[test]
    fn try_new_refuses_a_repeated_id() {
        // a > b > a: the repeat is the third state in pre-order.
        let inner = State::compound("b", "a", vec![State::atomic("a")]);
        let a_b_a = Statechart::new("a", vec![State::compound("a", "b", vec![inner])]);
        assert_eq!(
            StateIndex::try_new(&a_b_a).err(),
            Some(ScxmlError::DuplicateStateId {
                id: "a".into(),
                index: 2,
            })
        );

        // A repeat in another branch. Pre-order: p 0, a 1, q 2, the second
        // a 3.
        let nested = State::compound("q", "a", vec![State::atomic("a")]);
        let branches = Statechart::new(
            "p",
            vec![State::compound("p", "a", vec![State::atomic("a"), nested])],
        );
        assert_eq!(
            StateIndex::try_new(&branches).err(),
            Some(ScxmlError::DuplicateStateId {
                id: "a".into(),
                index: 3,
            })
        );

        // Two top-level states without a repeat.
        let two = Statechart::new("a", vec![State::atomic("a"), State::final_state("b")]);
        assert!(StateIndex::try_new(&two).is_ok_and(|index| index.state_count() == 2));

        // A chain deeper than the default depth limit, whose last state
        // repeats the first.
        let n = crate::DEFAULT_MAX_DEPTH + 2;
        let ids: Vec<String> = (0..n).map(|i| format!("s{i}")).collect();
        let mut repeated = ids.clone();
        repeated[n - 1] = ids[0].clone();
        assert_eq!(
            StateIndex::try_new(&chain(&repeated)).err(),
            Some(ScxmlError::DuplicateStateId {
                id: ids[0].clone(),
                index: n - 1,
            })
        );

        // Without a repeat, `try_new` and `new` index every state of that
        // chain and answer alike for every id.
        let fine = chain(&ids);
        let full = StateIndex::try_new(&fine).expect("no repeat");
        let cut = StateIndex::new(&fine);
        assert_eq!(full.state_count(), n);
        assert_eq!(
            cut.state_count(),
            n,
            "population: `new` indexes every state of the chain"
        );
        for (at, id) in ids.iter().enumerate() {
            assert_eq!(full.get(id).map(|s| s.id.as_str()), Some(id.as_str()));
            let parent = at.checked_sub(1).map(|p| ids[p].as_str());
            assert_eq!(full.parent(id), parent, "{id}");
            assert!(std::ptr::eq(
                full.get(id).expect("indexed"),
                cut.get(id).expect("indexed")
            ));
            assert_eq!(full.parent(id), cut.parent(id), "{id}");
        }

        // The charts of a repeated id: each with the pre-order position of
        // its first repeat.
        let mut inner_a = State::atomic("a");
        inner_a
            .transitions
            .push(crate::model::Transition::new("go", "b"));
        let cases: Vec<(&str, Statechart, usize)> = vec![
            (
                "a > a",
                Statechart::new(
                    "a",
                    vec![State::compound("a", "a", vec![State::atomic("a")])],
                ),
                1,
            ),
            (
                "a > b > a, the inner a with a transition to b",
                Statechart::new(
                    "a",
                    vec![State::compound(
                        "a",
                        "b",
                        vec![State::compound("b", "a", vec![inner_a])],
                    )],
                ),
                2,
            ),
            (
                "x holding a beside a holding x",
                Statechart::new(
                    "x",
                    vec![
                        State::compound("x", "a", vec![State::atomic("a")]),
                        State::compound("a", "x", vec![State::atomic("x")]),
                    ],
                ),
                2,
            ),
            (
                "two sibling top-level a",
                Statechart::new("a", vec![State::atomic("a"), State::atomic("a")]),
                1,
            ),
            (
                "three states a at 0, 2 and 4",
                Statechart::new(
                    "a",
                    vec![State::compound(
                        "a",
                        "b",
                        vec![
                            State::atomic("b"),
                            State::compound("a", "c", vec![State::atomic("c"), State::atomic("a")]),
                        ],
                    )],
                ),
                2,
            ),
        ];
        for (name, chart, first_repeat) in &cases {
            let repeated = chart
                .iter_all_states()
                .nth(*first_repeat)
                .expect("the repeat")
                .id
                .to_string();
            assert_eq!(
                StateIndex::try_new(chart).err(),
                Some(ScxmlError::DuplicateStateId {
                    id: repeated,
                    index: *first_repeat,
                }),
                "{name}"
            );
            let index = StateIndex::new(chart);
            // `get` gives the first state with each id in document order.
            for state in chart.iter_all_states() {
                let first = chart
                    .iter_all_states()
                    .find(|s| s.id == state.id)
                    .expect("the state itself");
                assert!(
                    index
                        .get(&state.id)
                        .is_some_and(|got| std::ptr::eq(got, first)),
                    "{name}: {}",
                    state.id
                );
            }
            // Following `parent` from every id ends within `state_count`
            // steps; the loop is bounded at one turn more.
            for state in chart.iter_all_states() {
                let mut at = Some(state.id.as_str());
                let mut steps = 0;
                for _ in 0..=index.state_count() {
                    let Some(here) = at else { break };
                    at = index.parent(here);
                    steps += 1;
                }
                assert_eq!(at, None, "{name}: the walk from {} ends", state.id);
                assert!(
                    steps <= index.state_count(),
                    "{name}: {steps} steps from {}",
                    state.id
                );
            }
        }

        // Following `parent` through `new` on a > b > a ends within
        // `state_count` steps.
        let index = StateIndex::new(&a_b_a);
        for id in ["a", "b"] {
            let mut at = Some(id);
            let mut steps = 0;
            for _ in 0..=index.state_count() {
                let Some(here) = at else { break };
                at = index.parent(here);
                steps += 1;
            }
            assert_eq!(at, None, "{id}: the walk ends");
            assert!(steps <= index.state_count(), "{id}: {steps} steps");
        }
    }
}
