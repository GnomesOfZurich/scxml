//! Guards and actions as normalised, interned references.
//!
//! The crate never evaluates a guard or runs an action. The IR therefore holds
//! each distinct guard string and each distinct action once, in tables on the
//! [`ResolvedChart`](super::ResolvedChart), and every transition and state
//! points into them by index. Consumers key their implementations on the index
//! (or on the string it names) and the fingerprint covers the tables.

use std::collections::HashMap;
use std::fmt;

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use super::{
    HistoryDefault, HistoryDefaultTargets, InvokeId, ResolvedInvoke, ResolvedState,
    ResolvedTransition,
};
use crate::model::action::{Action, ActionKind};
use crate::model::{State, Transition};

/// Index of a guard in [`ResolvedChart::guards`](super::ResolvedChart::guards).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(transparent)]
pub struct GuardId(u32);

impl GuardId {
    /// The guard at position `index`.
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// The position, for indexing.
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for GuardId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

/// Index of an action in [`ResolvedChart::actions`](super::ResolvedChart::actions).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(transparent)]
pub struct ActionId(u32);

impl ActionId {
    /// The action at position `index`.
    pub const fn new(index: u32) -> Self {
        Self(index)
    }

    /// The position, for indexing.
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for ActionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

// Calls of `Interner::action`, which clones and hashes a whole action tree,
// counted for the tests on this thread.
#[cfg(test)]
thread_local! {
    static ACTION_INTERNS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[derive(Default)]
struct Interner {
    guards: Vec<CompactString>,
    guard_ix: HashMap<CompactString, u32>,
    actions: Vec<Action>,
    action_ix: HashMap<Action, u32>,
}

fn index(len: usize) -> u32 {
    u32::try_from(len).unwrap_or(u32::MAX)
}

/// A string with surrounding whitespace removed, `None` when nothing is left.
fn trimmed(s: &CompactString) -> Option<CompactString> {
    let t = s.trim();
    if t.is_empty() {
        None
    } else {
        Some(CompactString::from(t))
    }
}

impl Interner {
    fn guard(&mut self, g: CompactString) -> GuardId {
        if let Some(&i) = self.guard_ix.get(&g) {
            return GuardId(i);
        }
        let i = index(self.guards.len());
        self.guards.push(g.clone());
        self.guard_ix.insert(g, i);
        GuardId(i)
    }

    /// Normalise a copy of `a` (trim every `<if>` condition, nested ones
    /// too, and intern them as guards), then intern it.
    fn action(&mut self, a: &Action) -> ActionId {
        #[cfg(test)]
        ACTION_INTERNS.with(|n| n.set(n.get() + 1));
        let mut a = a.clone();
        self.normalise(&mut a);
        if let Some(&i) = self.action_ix.get(&a) {
            return ActionId(i);
        }
        let i = index(self.actions.len());
        self.actions.push(a.clone());
        self.action_ix.insert(a, i);
        ActionId(i)
    }

    /// Intern the conditions of `a`'s `<if>`s, trimmed, in the walk's order
    /// ([`conditions`]), and trim them in `a`.
    fn normalise(&mut self, a: &mut Action) {
        let Ok(()) = conditions::<std::convert::Infallible>(a, &mut |c| {
            self.guard(CompactString::from(c.trim()));
            Ok(())
        });
        trim_conditions(a);
    }
}

/// Trim every `<if>` and `<elseif>` condition of `a`, nested ones too.
fn trim_conditions(a: &mut Action) {
    match &mut a.kind {
        ActionKind::If {
            cond,
            actions,
            else_ifs,
            else_actions,
        } => {
            for c in std::iter::once(cond).chain(else_ifs.iter_mut().map(|b| &mut b.cond)) {
                *c = CompactString::from(c.trim());
            }
            let lists = std::iter::once(actions)
                .chain(else_ifs.iter_mut().map(|b| &mut b.actions))
                .chain(else_actions.iter_mut());
            for x in lists.flatten() {
                trim_conditions(x);
            }
        }
        ActionKind::Foreach { actions, .. } => {
            for x in actions.iter_mut() {
                trim_conditions(x);
            }
        }
        _ => {}
    }
}

/// Visit the conditions of `action`'s `<if>`s as written, in the order the
/// walk interns them: an `<if>`'s own condition, then each `<elseif>`'s,
/// then the conditions of the actions its lists hold (its own actions, each
/// `<elseif>`'s, the `<else>` actions), and those of a `<foreach>`'s
/// actions. Stops at the first error `visit` returns. The nesting is the
/// caller's to bound: `resolve` refuses an action nested past
/// [`MAX_ACTION_DEPTH`](crate::MAX_ACTION_DEPTH) before it interns, and the
/// check before it walks.
pub(super) fn conditions<E>(
    action: &Action,
    visit: &mut impl FnMut(&CompactString) -> Result<(), E>,
) -> Result<(), E> {
    match &action.kind {
        ActionKind::If {
            cond,
            actions,
            else_ifs,
            else_actions,
        } => {
            for c in std::iter::once(cond).chain(else_ifs.iter().map(|b| &b.cond)) {
                visit(c)?;
            }
            let lists = std::iter::once(actions)
                .chain(else_ifs.iter().map(|b| &b.actions))
                .chain(else_actions.iter());
            for x in lists.flatten() {
                conditions(x, visit)?;
            }
            Ok(())
        }
        ActionKind::Foreach { actions, .. } => {
            for x in actions {
                conditions(x, visit)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

/// One list of a state, or the chart's script, that the walk visits.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Slot {
    /// The entry actions of the state at this position.
    OnEntry(usize),
    /// Its initial transition's actions.
    InitialActions(usize),
    /// Its exit actions.
    OnExit(usize),
    /// The `<finalize>` actions of its invocation at the second position
    /// among its own.
    Finalize(usize, usize),
    /// The actions of its history default.
    HistoryDefault(usize),
    /// The guard of its own transition at the second position among its
    /// own.
    Guard(usize, usize),
    /// The actions of that transition.
    Actions(usize, usize),
    /// The chart's script.
    Script,
}

/// The walk that gives the guard, action and invocation tables their
/// order, over states with `counts` invocations and own transitions each,
/// in document order: per state its entry actions, initial actions and exit
/// actions, each invocation's `<finalize>` actions, its history default's
/// actions, then each own transition's guard and actions; the chart's
/// script last. Within an action, its conditions come first
/// ([`conditions`]). [`intern`] fills the tables in this order, and the
/// check of a stored chart reads them in it.
pub(super) fn walk(counts: impl IntoIterator<Item = (usize, usize)>) -> impl Iterator<Item = Slot> {
    counts
        .into_iter()
        .enumerate()
        .flat_map(|(i, (invokes, transitions))| {
            [Slot::OnEntry(i), Slot::InitialActions(i), Slot::OnExit(i)]
                .into_iter()
                .chain((0..invokes).map(move |k| Slot::Finalize(i, k)))
                .chain(std::iter::once(Slot::HistoryDefault(i)))
                .chain((0..transitions).flat_map(move |k| [Slot::Guard(i, k), Slot::Actions(i, k)]))
        })
        .chain(std::iter::once(Slot::Script))
}

/// Intern the guards, actions and invocations of `sources`, the source of
/// each state of `states` in the same order, and fill the reference fields
/// of `states` and of `transitions`, which hold the transitions of each
/// state in the order its source writes them. Each state's actions are
/// interned before those of the transitions it defines. Returns the guard,
/// action and invocation tables.
pub(super) fn intern(
    states: &mut [ResolvedState],
    transitions: &mut [ResolvedTransition],
    sources: &[&State],
    script: Option<&str>,
) -> (
    Vec<CompactString>,
    Vec<Action>,
    Vec<ResolvedInvoke>,
    Option<ActionId>,
) {
    let mut it = Interner::default();
    let mut table = Vec::new();
    let counts: Vec<(usize, usize)> = states
        .iter()
        .zip(sources)
        .map(|(s, source)| (source.invokes.len(), s.transitions.len()))
        .collect();
    let mut script_id = None;
    let at = |i: usize| sources.get(i).copied();
    for slot in walk(counts) {
        match slot {
            Slot::OnEntry(i) => {
                if let (Some(s), Some(source)) = (states.get_mut(i), at(i)) {
                    s.on_entry_ids = source.on_entry.iter().map(|a| it.action(a)).collect();
                }
            }
            Slot::InitialActions(i) => {
                if let (Some(s), Some(source)) = (states.get_mut(i), at(i)) {
                    s.initial_action_ids = source
                        .initial_actions
                        .iter()
                        .map(|a| it.action(a))
                        .collect();
                }
            }
            Slot::OnExit(i) => {
                if let (Some(s), Some(source)) = (states.get_mut(i), at(i)) {
                    s.on_exit_ids = source.on_exit.iter().map(|a| it.action(a)).collect();
                }
            }
            Slot::Finalize(i, k) => {
                let invoke = at(i).and_then(|source| source.invokes.get(k));
                if let (Some(s), Some(invoke)) = (states.get_mut(i), invoke) {
                    s.invoke_ids.push(InvokeId::new(index(table.len())));
                    let finalize_ids = invoke.finalize.iter().map(|a| it.action(a)).collect();
                    table.push(ResolvedInvoke {
                        id: invoke.id.clone(),
                        invoke_type: invoke.invoke_type.clone(),
                        source: invoke.source.clone(),
                        autoforward: invoke.autoforward,
                        data: invoke.data.clone(),
                        finalize_ids,
                    });
                }
            }
            Slot::HistoryDefault(i) => {
                let written = at(i).and_then(|source| source.transitions.first());
                let default = states.get_mut(i).and_then(|s| s.history_default.as_mut());
                if let (
                    Some(HistoryDefault {
                        targets: HistoryDefaultTargets::Written { action_ids, .. },
                        ..
                    }),
                    Some(t),
                ) = (default, written)
                {
                    *action_ids = t.actions.iter().map(|a| it.action(a)).collect();
                }
            }
            Slot::Guard(i, k) => {
                if let Some((row, t)) = own_row(states, transitions, sources, i, k) {
                    row.guard_id = t.guard.as_ref().and_then(trimmed).map(|g| it.guard(g));
                }
            }
            Slot::Actions(i, k) => {
                if let Some((row, t)) = own_row(states, transitions, sources, i, k) {
                    row.action_ids = t.actions.iter().map(|a| it.action(a)).collect();
                }
            }
            Slot::Script => {
                script_id = script.map(|content| it.action(&Action::script(content)));
            }
        }
    }
    (it.guards, it.actions, table, script_id)
}

/// The row of the own transition at `k` of the state at `i`, with the
/// transition its source writes there.
fn own_row<'t, 's>(
    states: &[ResolvedState],
    transitions: &'t mut [ResolvedTransition],
    sources: &[&'s State],
    i: usize,
    k: usize,
) -> Option<(&'t mut ResolvedTransition, &'s Transition)> {
    let id = states.get(i)?.transitions.get(k)?;
    let t = sources.get(i)?.transitions.get(k)?;
    Some((transitions.get_mut(id.index())?, t))
}

#[cfg(test)]
mod tests {
    use super::ACTION_INTERNS;
    use crate::model::{Action, ActionKind, State, Statechart, Transition};

    /// The chart `a -> b` whose entry action nests `<if>` `levels` levels.
    fn nested(levels: usize) -> Statechart {
        let mut action = Action::raise("deep");
        for _ in 0..levels {
            action = Action {
                kind: ActionKind::If {
                    cond: "c".into(),
                    actions: vec![action],
                    else_ifs: Vec::new(),
                    else_actions: None,
                },
            };
        }
        let mut a = State::atomic("a");
        a.on_entry.push(action);
        a.transitions.push(Transition::new("go", "b"));
        Statechart::new("a", vec![a, State::final_state("b")])
    }

    #[test]
    fn a_refused_action_nesting_interns_nothing() {
        let limit = crate::MAX_ACTION_DEPTH;

        ACTION_INTERNS.with(|n| n.set(0));
        let refused = crate::resolve(&nested(limit + 1)).is_err();
        assert_eq!(ACTION_INTERNS.with(std::cell::Cell::get), 0);
        assert!(refused);

        ACTION_INTERNS.with(|n| n.set(0));
        assert!(crate::resolve(&nested(limit)).is_ok());
        assert!(ACTION_INTERNS.with(std::cell::Cell::get) > 0);
    }
}
