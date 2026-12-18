use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use super::action::Action;
use super::datamodel::DataModel;
use super::invoke::{DoneData, Invoke};
use super::statechart::Extension;
use super::transition::Transition;

/// A single state in a statechart. Maps to `<state>`, `<parallel>`, `<final>`,
/// or `<history>` in W3C SCXML.
///
/// A state tree built in code should stay within the depth limit
/// [`crate::DEFAULT_MAX_DEPTH`] (which says how depth is counted) and
/// within the 33 levels of `<if>` and `<foreach>` actions that `parse_xml`
/// and the checks of the `sanitize` module accept. Dropping a state never
/// recurses: the drop of a state and of an action keeps the states and
/// actions nested in it on a stack of its own. The derived `Clone`,
/// `PartialEq`, `Eq`, `Hash`, `Debug` and serde impls recurse once per level
/// of states and of actions, so a tree nested about 100,000 levels deep
/// overflows the stack in them. [`crate::diff::diff`] and
/// [`crate::stats()`] recurse neither per level of states nor per level of
/// actions. In the debug profile, on a thread with a 2 MiB stack (the default
/// of a spawned thread), all of them but `Deserialize` return for a tree
/// whose states nest four times [`Depth::CEILING`](crate::Depth::CEILING)
/// levels deep and whose deepest state holds actions nested
/// [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH) levels through `<elseif>`
/// branches. `Deserialize` is bounded by the reader that drives it instead:
/// `serde_json::from_str`, for a caller who uses it directly, refuses the
/// 128th level of JSON nesting, about 63 levels of states, and a reader
/// without such a limit recurses as deep as its input nests; `parse_json`
/// reads each state and each action through it from a text of its own, and
/// keeps no call depth per level. Action nesting is bounded by
/// [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH)
/// (32 levels below the top) in exactly these entries: the XML reader
/// (`parse_xml` and `sanitize::parse_untrusted`); the chart JSON reader
/// (`parse_json` and `sanitize::parse_json_untrusted`), while it reads;
/// `sanitize::check`; the XState readers
/// (`xstate::parse_xstate`, `xstate::parse_xstate_with_warnings`,
/// `xstate::parse_xstate_value`, `xstate::parse_xstate_value_with_warnings`
/// and `xstate::parse_xstate_untrusted`), before they read the machine;
/// `from_archived_bytes`; `validate` and `validate_all`;
/// [`crate::resolve()`] and [`crate::resolve_with`];
/// `ResolvedChart::from_json`, `from_json_with` and `from_json_unchecked`;
/// `to_xml` and `write_xml`, which refuse to write such a chart; `to_json`
/// and `to_json_string`, which refuse to write it as well; and the XState
/// writers (`to_xstate` and `xstate::to_xstate_value`), which refuse it
/// before they write anything.
/// Untrusted input is bounded by `InputLimits::max_depth` of the `sanitize`
/// module.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[cfg_attr(
    feature = "rkyv",
    rkyv(
        serialize_bounds(__S: rkyv::ser::Writer + rkyv::ser::Allocator),
        deserialize_bounds(__D::Error: rkyv::rancor::Source),
        bytecheck(bounds(
            __C: rkyv::validation::ArchiveContext,
            <__C as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source,
        )),
    )
)]
#[serde(deny_unknown_fields)]
pub struct State {
    /// Unique identifier within the statechart (W3C `id` attribute).
    pub id: CompactString,

    /// What kind of state this is.
    pub kind: StateKind,

    /// Outgoing transitions from this state.
    #[serde(default)]
    pub transitions: Vec<Transition>,

    /// Actions executed on entry.
    #[serde(default)]
    pub on_entry: Vec<Action>,

    /// Actions executed on exit.
    #[serde(default)]
    pub on_exit: Vec<Action>,

    /// Child states (non-empty for Compound and Parallel).
    #[serde(default)]
    #[cfg_attr(feature = "rkyv", rkyv(omit_bounds))]
    pub children: Vec<State>,

    /// The ids this compound state enters by default, from its `initial` attribute or the target
    /// of its `<initial>` element, in the order written; empty when it declares none.
    #[serde(default)]
    pub initial: Vec<CompactString>,

    /// The executable content of the transition of this state's `<initial>` element: it runs
    /// after this state's entry actions and before its children are entered by default.
    #[serde(default)]
    pub initial_actions: Vec<Action>,

    /// The `<invoke>` children of this state, in the order written.
    #[serde(default)]
    pub invokes: Vec<Invoke>,

    /// The `<datamodel>` of this state.
    #[serde(default)]
    pub datamodel: DataModel,

    /// The `<donedata>` of a final state, sent with its `done.state.<id>`
    /// event; the default means none.
    #[serde(default)]
    pub donedata: DoneData,

    /// The attributes of the extension namespace on the state's element
    /// that the crate does not interpret, in document order (see
    /// [`Extension`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extensions: Vec<Extension>,
}

/// The kind of state, following W3C SCXML semantics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum StateKind {
    /// Leaf state with no children.
    Atomic,
    /// Has children; exactly one child is active at a time.
    Compound,
    /// All children are active simultaneously (orthogonal regions).
    Parallel,
    /// Terminal state. No outgoing transitions.
    Final,
    /// Pseudo-state that remembers the last active child of its parent.
    History(HistoryKind),
}

/// Shallow vs deep history.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum HistoryKind {
    /// Remembers only the immediate child.
    Shallow,
    /// Remembers the full descendant configuration.
    Deep,
}

impl Drop for State {
    /// Drops the subtree without recursion: the children of every state are
    /// moved onto one stack and dropped one by one, each with its children
    /// taken first.
    fn drop(&mut self) {
        let mut stack = std::mem::take(&mut self.children);
        while let Some(mut state) = stack.pop() {
            stack.append(&mut state.children);
        }
    }
}

impl State {
    /// Create a new atomic state with the given id.
    pub fn atomic(id: impl Into<CompactString>) -> Self {
        Self {
            id: id.into(),
            kind: StateKind::Atomic,
            transitions: Vec::new(),
            on_entry: Vec::new(),
            on_exit: Vec::new(),
            children: Vec::new(),
            initial: Vec::new(),
            initial_actions: Vec::new(),
            invokes: Vec::new(),
            datamodel: DataModel::default(),
            donedata: DoneData::default(),
            extensions: Vec::new(),
        }
    }

    /// Create a new compound state whose initial list holds the one id `initial`.
    pub fn compound(
        id: impl Into<CompactString>,
        initial: impl Into<CompactString>,
        children: Vec<State>,
    ) -> Self {
        Self {
            id: id.into(),
            kind: StateKind::Compound,
            transitions: Vec::new(),
            on_entry: Vec::new(),
            on_exit: Vec::new(),
            children,
            initial: vec![initial.into()],
            initial_actions: Vec::new(),
            invokes: Vec::new(),
            datamodel: DataModel::default(),
            donedata: DoneData::default(),
            extensions: Vec::new(),
        }
    }

    /// Create a new parallel state.
    pub fn parallel(id: impl Into<CompactString>, children: Vec<State>) -> Self {
        Self {
            id: id.into(),
            kind: StateKind::Parallel,
            transitions: Vec::new(),
            on_entry: Vec::new(),
            on_exit: Vec::new(),
            children,
            initial: Vec::new(),
            initial_actions: Vec::new(),
            invokes: Vec::new(),
            datamodel: DataModel::default(),
            donedata: DoneData::default(),
            extensions: Vec::new(),
        }
    }

    /// Create a new final state.
    pub fn final_state(id: impl Into<CompactString>) -> Self {
        Self {
            id: id.into(),
            kind: StateKind::Final,
            transitions: Vec::new(),
            on_entry: Vec::new(),
            on_exit: Vec::new(),
            children: Vec::new(),
            initial: Vec::new(),
            initial_actions: Vec::new(),
            invokes: Vec::new(),
            datamodel: DataModel::default(),
            donedata: DoneData::default(),
            extensions: Vec::new(),
        }
    }

    /// Create a history pseudo-state.
    pub fn history(id: impl Into<CompactString>, kind: HistoryKind) -> Self {
        Self {
            id: id.into(),
            kind: StateKind::History(kind),
            transitions: Vec::new(),
            on_entry: Vec::new(),
            on_exit: Vec::new(),
            children: Vec::new(),
            initial: Vec::new(),
            initial_actions: Vec::new(),
            invokes: Vec::new(),
            datamodel: DataModel::default(),
            donedata: DoneData::default(),
            extensions: Vec::new(),
        }
    }

    /// Set the ids this state enters by default, in order; an empty list
    /// declares none.
    pub fn with_initial<I, S>(mut self, initial: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<CompactString>,
    {
        self.initial = initial.into_iter().map(Into::into).collect();
        self
    }

    /// Returns `true` if this state is a leaf (Atomic or Final).
    pub fn is_leaf(&self) -> bool {
        matches!(self.kind, StateKind::Atomic | StateKind::Final)
    }

    /// Returns `true` if this state has children.
    pub fn is_composite(&self) -> bool {
        matches!(self.kind, StateKind::Compound | StateKind::Parallel)
    }

    /// Recursively iterate over this state and all descendants.
    pub fn iter_all(&self) -> impl Iterator<Item = &State> {
        StateIter::new(std::slice::from_ref(self))
    }

    /// The ids this state enters by default. For a compound state that is
    /// its [`initial`](Self::initial) list as written, or, when the list is
    /// empty, the id of its first child that is not a history state, which
    /// SCXML enters by default. For every other kind it is empty, whatever
    /// the list holds: an atomic, a final or a history state has no child to
    /// enter, and a parallel state enters each of its children that is not a
    /// history state. It is empty too for a compound state with no list and
    /// only history children, which [`crate::resolve()`] refuses. The ids are
    /// borrowed from the state; nothing is allocated.
    ///
    /// These are the states of
    /// [`ResolvedState::initial`](crate::ResolvedState::initial), which keeps
    /// each once, in document order, where this list keeps a repeated id as
    /// written.
    ///
    /// ```
    /// use scxml::model::{HistoryKind, State};
    ///
    /// let children = vec![
    ///     State::history("h", HistoryKind::Shallow),
    ///     State::atomic("a"),
    ///     State::atomic("b"),
    /// ];
    /// let state = State::compound("p", "b", children);
    /// assert_eq!(state.entry_ids(), ["b"]);
    ///
    /// // No `initial`: the first child that is not a history state.
    /// let state = state.with_initial(Vec::<&str>::new());
    /// assert_eq!(state.entry_ids(), ["a"]);
    ///
    /// assert!(State::atomic("a").entry_ids().is_empty());
    /// ```
    pub fn entry_ids(&self) -> &[CompactString] {
        crate::resolve::default_entry(self)
    }
}

/// Depth-first iterator over a list of states and all their descendants,
/// in document order. The states of the list are taken one at a time, so
/// its stack holds only the children of states already visited, and a list
/// of leaves is walked with nothing allocated.
pub(crate) struct StateIter<'a> {
    top: std::slice::Iter<'a, State>,
    stack: Vec<&'a State>,
}

impl<'a> StateIter<'a> {
    /// The walk over `states` and their descendants.
    pub(crate) fn new(states: &'a [State]) -> Self {
        StateIter {
            top: states.iter(),
            stack: Vec::new(),
        }
    }
}

impl<'a> Iterator for StateIter<'a> {
    type Item = &'a State;

    fn next(&mut self) -> Option<Self::Item> {
        let state = match self.stack.pop() {
            Some(state) => state,
            None => self.top.next()?,
        };
        // Push children in reverse so leftmost is visited first.
        self.stack.extend(state.children.iter().rev());
        Some(state)
    }
}

#[cfg(test)]
mod tests {
    use super::State;
    use crate::model::{Action, ActionKind, ElseIf, Invoke, Statechart};

    /// A chain of `levels` states, each the only child of the next.
    fn deep_states(levels: usize) -> Statechart {
        let mut state = State::atomic("s0");
        for i in 1..levels {
            state = State::compound(format!("s{i}"), format!("s{}", i - 1), vec![state]);
        }
        let top = state.id.clone();
        Statechart::new(top, vec![state])
    }

    /// An action that nests `if` `levels` deep, in the list `place` picks:
    /// 0 for the `if`'s own actions, 1 for an `elseif`'s, 2 for the `else`.
    fn deep_if(levels: usize, place: usize) -> Action {
        let mut action = Action::raise("x");
        for _ in 0..levels {
            let mut inner = vec![action];
            let (mut actions, mut else_ifs, mut else_actions) = (Vec::new(), Vec::new(), None);
            match place {
                0 => actions = std::mem::take(&mut inner),
                1 => else_ifs.push(ElseIf {
                    cond: "d".into(),
                    actions: std::mem::take(&mut inner),
                }),
                _ => else_actions = Some(std::mem::take(&mut inner)),
            }
            action = Action {
                kind: ActionKind::If {
                    cond: "c".into(),
                    actions,
                    else_ifs,
                    else_actions,
                },
            };
        }
        action
    }

    /// An action that nests `foreach` `levels` deep.
    fn deep_foreach(levels: usize) -> Action {
        let mut action = Action::raise("x");
        for _ in 0..levels {
            action = Action {
                kind: ActionKind::Foreach {
                    array: "items".into(),
                    item: "item".into(),
                    index: None,
                    actions: vec![action],
                },
            };
        }
        action
    }

    #[test]
    fn constructors_build_initial_lists_of_one() {
        let compound = State::compound("p", "a", vec![State::atomic("a")]);
        assert_eq!(compound.initial, vec!["a"]);
        for state in [
            State::atomic("a"),
            State::parallel("p", Vec::new()),
            State::final_state("f"),
            State::history("h", crate::model::HistoryKind::Deep),
        ] {
            assert!(state.initial.is_empty(), "{}", state.id);
        }
        let chart = Statechart::new("p", vec![compound]);
        assert_eq!(chart.initial, vec!["p"]);
        let chart = chart.with_initial(["a", "b"]);
        assert_eq!(chart.initial, vec!["a", "b"]);
        let state = State::atomic("x").with_initial(Vec::<&str>::new());
        assert!(state.initial.is_empty());
        let state = State::compound("q", "a", Vec::new()).with_initial(["b", "c"]);
        assert_eq!(state.initial, vec!["b", "c"]);
    }

    #[test]
    fn a_chart_without_initial_enters_its_first_state() {
        let chart = Statechart::new("b", vec![State::atomic("a"), State::atomic("b")])
            .with_initial(Vec::<&str>::new());
        assert_eq!(chart.entry_ids(), ["a"]);
        assert!(std::ptr::eq(&chart.entry_ids()[0], &chart.states[0].id));
    }

    #[test]
    fn a_chart_enters_its_listed_ids_as_written() {
        let states = vec![State::atomic("a"), State::atomic("b")];
        let chart = Statechart::new("b", states).with_initial(["b", "a", "b"]);
        assert_eq!(chart.entry_ids(), ["b", "a", "b"]);
        assert!(std::ptr::eq(chart.entry_ids(), chart.initial.as_slice()));
        let empty = Statechart::new("a", Vec::new()).with_initial(Vec::<&str>::new());
        assert!(empty.entry_ids().is_empty());
    }

    #[test]
    fn a_compound_state_without_initial_skips_a_history_child() {
        let state = State::compound(
            "p",
            "unused",
            vec![
                State::history("h", crate::model::HistoryKind::Shallow),
                State::atomic("a"),
                State::atomic("b"),
            ],
        )
        .with_initial(Vec::<&str>::new());
        assert_eq!(state.entry_ids(), ["a"]);
        assert!(std::ptr::eq(&state.entry_ids()[0], &state.children[1].id));
    }

    #[test]
    fn a_compound_state_enters_its_listed_ids_as_written() {
        let children = vec![
            State::history("h", crate::model::HistoryKind::Deep),
            State::atomic("a"),
            State::atomic("b"),
        ];
        let state = State::compound("p", "b", children);
        assert_eq!(state.entry_ids(), ["b"]);
        let state = state.with_initial(["h"]);
        assert_eq!(state.entry_ids(), ["h"]);
        assert!(std::ptr::eq(state.entry_ids(), state.initial.as_slice()));
    }

    #[test]
    fn only_a_compound_state_has_entry_ids() {
        let regions = vec![
            State::history("h", crate::model::HistoryKind::Shallow),
            State::atomic("a"),
            State::atomic("b"),
        ];
        for state in [
            State::atomic("a"),
            State::atomic("a").with_initial(["x"]),
            State::final_state("f"),
            State::history("h", crate::model::HistoryKind::Deep),
            State::parallel("p", regions),
        ] {
            assert!(state.entry_ids().is_empty(), "{}", state.id);
        }
        let only_history = State::compound(
            "p",
            "unused",
            vec![State::history("h", crate::model::HistoryKind::Shallow)],
        )
        .with_initial(Vec::<&str>::new());
        assert!(only_history.entry_ids().is_empty());
    }

    /// The entry ids are read through the one default-entry rule of the
    /// crate, the rule `resolve` reports and the writers draw, which counts
    /// each child it scans.
    #[test]
    fn entry_ids_apply_the_default_entry_rule_of_resolve() {
        use crate::resolve::DEFAULT_SCANS;
        let scans = || DEFAULT_SCANS.with(std::cell::Cell::get);
        let state = State::compound(
            "p",
            "unused",
            vec![
                State::history("h", crate::model::HistoryKind::Shallow),
                State::atomic("a"),
                State::atomic("b"),
            ],
        )
        .with_initial(Vec::<&str>::new());
        DEFAULT_SCANS.with(|v| v.set(0));
        assert_eq!(state.entry_ids(), ["a"]);
        assert_eq!(scans(), 2, "the history child and the first other child");

        let chart = Statechart::new("b", vec![State::atomic("a"), State::atomic("b")])
            .with_initial(Vec::<&str>::new());
        DEFAULT_SCANS.with(|v| v.set(0));
        assert_eq!(chart.entry_ids(), ["a"]);
        assert_eq!(scans(), 1, "the first top-level state");
    }

    #[test]
    fn dropping_a_deep_chart_does_not_overflow() {
        const LEVELS: usize = 100_000;
        let dropped = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(|| {
                drop(deep_states(LEVELS));
                let mut state = State::atomic("a");
                state.on_entry.push(deep_if(LEVELS, 0));
                state.on_exit.push(deep_foreach(LEVELS));
                state.initial_actions.push(deep_if(LEVELS, 1));
                state.initial_actions.push(deep_if(LEVELS, 2));
                drop(Statechart::new("a", vec![state]));
                let mut invoking = State::atomic("i");
                invoking.invokes.push(Invoke {
                    finalize: vec![deep_if(LEVELS, 1)],
                    ..Invoke::new()
                });
                drop(Statechart::new("i", vec![invoking]));
            })
            .expect("a thread")
            .join();
        assert!(dropped.is_ok());
    }
}
