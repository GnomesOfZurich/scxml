//! A walk over the states of a chart that keeps its own stack.

use super::state::State;
use super::statechart::Statechart;

/// One step of a walk over a chart's states in document order.
///
/// Two visits are equal when they are the same step: the references are
/// compared by address (`std::ptr::eq`), the numbers by value. The `Debug`
/// output prints the state's derived `Debug`, which recurses once per level
/// of the state's subtree.
#[derive(Debug, Clone, Copy)]
pub enum Visit<'a> {
    /// The walk enters `state`; its children are entered next, in the order written.
    Enter {
        /// The state entered.
        state: &'a State,
        /// The state it is a child of, `None` for a top-level state.
        parent: Option<&'a State>,
        /// 0 for a top-level state.
        depth: usize,
        /// The state's pre-order position from 0: its `StateId`, and the `index` of `EmptyStateId` and `DuplicateStateId`.
        index: usize,
    },
    /// The walk leaves `state`: every descendant was entered and left.
    Leave {
        /// The state left.
        state: &'a State,
        /// 0 for a top-level state.
        depth: usize,
        /// The state's pre-order position from 0.
        index: usize,
    },
}

impl PartialEq for Visit<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (
                Visit::Enter {
                    state,
                    parent,
                    depth,
                    index,
                },
                Visit::Enter {
                    state: other_state,
                    parent: other_parent,
                    depth: other_depth,
                    index: other_index,
                },
            ) => {
                std::ptr::eq(*state, *other_state)
                    && match (parent, other_parent) {
                        (Some(a), Some(b)) => std::ptr::eq(*a, *b),
                        (None, None) => true,
                        _ => false,
                    }
                    && depth == other_depth
                    && index == other_index
            }
            (
                Visit::Leave {
                    state,
                    depth,
                    index,
                },
                Visit::Leave {
                    state: other_state,
                    depth: other_depth,
                    index: other_index,
                },
            ) => std::ptr::eq(*state, *other_state) && depth == other_depth && index == other_index,
            _ => false,
        }
    }
}

impl Eq for Visit<'_> {}

/// A state the walk is inside: its children still to enter.
#[derive(Debug, Clone)]
struct Frame<'a> {
    state: &'a State,
    depth: usize,
    index: usize,
    children: std::slice::Iter<'a, State>,
}

/// The iterator of [`Statechart::walk`]. Its memory grows with the depth of the chart, never its call stack.
#[derive(Debug, Clone)]
pub struct Walk<'a> {
    top: std::slice::Iter<'a, State>,
    stack: Vec<Frame<'a>>,
    entered: usize,
}

impl<'a> Walk<'a> {
    fn enter(&mut self, state: &'a State, parent: Option<&'a State>, depth: usize) -> Visit<'a> {
        let index = self.entered;
        self.entered += 1;
        self.stack.push(Frame {
            state,
            depth,
            index,
            children: state.children.iter(),
        });
        Visit::Enter {
            state,
            parent,
            depth,
            index,
        }
    }
}

impl<'a> Iterator for Walk<'a> {
    type Item = Visit<'a>;

    fn next(&mut self) -> Option<Visit<'a>> {
        let Some(frame) = self.stack.last_mut() else {
            let state = self.top.next()?;
            return Some(self.enter(state, None, 0));
        };
        let (parent, depth) = (frame.state, frame.depth);
        match frame.children.next() {
            Some(child) => Some(self.enter(child, Some(parent), depth + 1)),
            None => {
                let frame = self.stack.pop()?;
                Some(Visit::Leave {
                    state: frame.state,
                    depth: frame.depth,
                    index: frame.index,
                })
            }
        }
    }
}

impl Statechart {
    /// Every state, entered and left, in document order.
    pub fn walk(&self) -> Walk<'_> {
        Walk {
            top: self.states.iter(),
            stack: Vec::new(),
            entered: 0,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::Visit;
    use crate::model::{HistoryKind, State, Statechart};

    #[test]
    fn walk_enters_and_leaves_every_state_in_document_order() {
        let chart = Statechart::new(
            "c",
            vec![
                State::compound(
                    "c",
                    "c1",
                    vec![
                        State::atomic("c1"),
                        State::history("h", HistoryKind::Shallow),
                    ],
                ),
                State::parallel(
                    "p",
                    vec![
                        State::compound("r1", "a", vec![State::atomic("a")]),
                        State::atomic("r2"),
                    ],
                ),
                State::final_state("f"),
            ],
        );
        let steps: Vec<(bool, &str, usize, usize)> = chart
            .walk()
            .map(|visit| match visit {
                Visit::Enter {
                    state,
                    depth,
                    index,
                    ..
                } => (true, state.id.as_str(), depth, index),
                Visit::Leave {
                    state,
                    depth,
                    index,
                } => (false, state.id.as_str(), depth, index),
            })
            .collect();
        assert_eq!(
            steps,
            [
                (true, "c", 0, 0),
                (true, "c1", 1, 1),
                (false, "c1", 1, 1),
                (true, "h", 1, 2),
                (false, "h", 1, 2),
                (false, "c", 0, 0),
                (true, "p", 0, 3),
                (true, "r1", 1, 4),
                (true, "a", 2, 5),
                (false, "a", 2, 5),
                (false, "r1", 1, 4),
                (true, "r2", 1, 6),
                (false, "r2", 1, 6),
                (false, "p", 0, 3),
                (true, "f", 0, 7),
                (false, "f", 0, 7),
            ]
        );

        // The index is the position in `iter_all_states`, and each parent is
        // the state that holds the child.
        let all: Vec<&State> = chart.iter_all_states().collect();
        for visit in chart.walk() {
            if let Visit::Enter {
                state,
                parent,
                index,
                ..
            } = visit
            {
                assert!(std::ptr::eq(all[index], state), "{}", state.id);
                if let Some(parent) = parent {
                    assert!(parent.children.iter().any(|c| std::ptr::eq(c, state)));
                }
            }
        }
        let first = chart.walk().next();
        assert_eq!(first, chart.walk().next());
        assert_ne!(first, chart.walk().nth(1));
    }

    #[test]
    fn walk_does_not_recurse() {
        const LEVELS: usize = 100_000;
        let visits = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                let mut state = State::atomic("s0");
                for i in 1..LEVELS {
                    state = State::compound(format!("s{i}"), format!("s{}", i - 1), vec![state]);
                }
                let chart = Statechart::new(state.id.clone(), vec![state]);
                chart.walk().count()
            })
            .expect("a thread")
            .join()
            .expect("the walk returns");
        assert_eq!(visits, 2 * LEVELS);
    }
}
