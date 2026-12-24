//! Precomputed domains and entry sets: of every stored transition, of each
//! state's default entry, of each history state's default and of the chart's
//! initial entry.
//!
//! The computation follows the W3C SCXML algorithm (section 3.13 and appendix D:
//! `getTransitionDomain`, `computeExitSet`, `addDescendantStatesToEnter`,
//! `addAncestorStatesToEnter`) with the active configuration abstracted away:
//! everything that does not depend on which states are active is computed here,
//! and the rest is named in [`ExitEntry`].

use std::collections::{BTreeSet, HashSet};

use serde::{Deserialize, Serialize};

use super::{ActionId, IrIndex, ResolvedState, ResolvedTransition, StateId, default_entry_by};
use crate::model::state::{HistoryKind, StateKind};
use crate::model::transition::TransitionType;

/// The domain of an entry set: the state below which it enters states, and,
/// for a transition, whose descendants the transition exits and re-enters.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(
    tag = "kind",
    content = "state",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum Domain {
    /// The transition has no target: it exits and enters nothing.
    Targetless,
    /// The domain is the chart itself (the implicit root above all top-level
    /// states).
    Root,
    /// The domain is this state. For a transition it is a compound state. A
    /// state's [`default_entry`](super::ResolvedState::default_entry) is
    /// relative to the state itself and a history state's
    /// [`history_default`](super::ResolvedState::history_default) to the
    /// history state's parent, and in those two places the state may also
    /// be parallel.
    State(StateId),
    /// The domain depends on the configuration a history target restores: a
    /// target is a history state whose parent is a proper ancestor of the
    /// source. `upper` is the domain the targets as written give (`None`
    /// for the chart root), and the entry set is the one that domain gives.
    /// An engine takes the domain from the states the history state
    /// restores, or the targets of its default when it records nothing, as
    /// W3C `getTransitionDomain` takes it from the effective targets: `upper`
    /// or a state below it, since those states and the source lie below the
    /// history state's parent. It exits the active proper descendants of that
    /// domain and enters only the states of the entry set and of the
    /// substitution that are proper descendants of it.
    ThroughHistory {
        /// The domain the targets as written give, `None` for the root.
        upper: Option<StateId>,
    },
}

/// The targets of a [`HistoryDefault`](super::HistoryDefault): those its
/// history state writes, or its parent's default entry, which the IR holds
/// once, in the parent.
///
/// An engine reads the targets of [`ParentsDefault`](Self::ParentsDefault)
/// from the parent: a compound parent's [`initial`](super::ResolvedState::initial)
/// states, or, when that list names a history state, the parent's first
/// child that is not a history state; every child of a parallel parent that
/// is not a history state. The default runs no action.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum HistoryDefaultTargets {
    /// The history state's first transition.
    Written {
        /// The target states in document order, without repeats, at least
        /// one; `resolve` refuses a name that names no state of the chart,
        /// and a transition that names none.
        targets: Vec<StateId>,
        /// The transition's actions as indices into
        /// [`ResolvedChart::actions`](super::ResolvedChart::actions).
        action_ids: Vec<ActionId>,
    },
    /// The history state writes no transition: its default is its parent's
    /// default entry.
    ParentsDefault,
}

/// The entry set of a [`HistoryDefault`](super::HistoryDefault) below the
/// history state's parent: the set itself, or a reference to a default entry
/// the IR holds once, in another state.
///
/// Each case has the domain [`Domain::State`] of the parent (the root for a
/// history state at the top). An engine reads
/// [`ParentsDefault`](Self::ParentsDefault) as the parent's
/// [`default_entry`](super::ResolvedState::default_entry), and
/// [`SubstitutedChild`](Self::SubstitutedChild) as the parent's first child
/// that is not a history state, followed by that child's `default_entry`
/// (nothing for an atomic or a final child), whose history targets are the
/// history targets of the set. Either reads the set that the default's
/// targets give below the parent, by the rule of [`ExitEntry`]: that rule
/// enters a child by its default entry, and holds back the parallel states
/// at or below the parent of a history state a compound state's initial
/// names as it holds back those of a history state that is a target, so the
/// child's default entry holds the same states below the child.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(
    tag = "kind",
    content = "set",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum HistoryDefaultEntry {
    /// The entry set itself, for a default whose targets are neither those
    /// of its parent's default entry nor the substituted child.
    Stored(ExitEntry),
    /// The parent's default entry: the default's targets are the targets of
    /// that entry, a compound parent's
    /// [`initial`](super::ResolvedState::initial) states when they name no
    /// history state, or every region of a parallel parent.
    ParentsDefault,
    /// The default entry of the parent's first child that is not a history
    /// state, with that child: the parent is a compound state whose initial
    /// states name a history state, and the default's targets are that
    /// child, the parent's default of a history child that writes no
    /// transition. The parent's own default entry enters the history state,
    /// so it cannot be shared.
    SubstitutedChild,
}

/// A history pseudo-state that a transition enters.
///
/// The IR does not substitute the recorded configuration; it names the history
/// state and its kind, and an interpreter substitutes the stored states, or,
/// when nothing is stored yet, the history state's
/// [`history_default`](super::ResolvedState::history_default).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct HistoryTarget {
    /// The history state.
    pub state: StateId,
    /// Shallow or deep, as the document declares it.
    pub kind: HistoryKind,
}

/// The domain and the entry set of one transition, and so its exit set.
///
/// # Rule
///
/// Let the *source* be the state that defines the transition
/// ([`ResolvedTransition::source`]). Each transition is stored once, and its
/// sets are relative to its source.
///
/// * **Domain.** With no target the domain is [`Domain::Targetless`]: the
///   transition exits and enters nothing. A transition of type `internal`
///   whose source is a compound state and whose targets are all proper
///   descendants of it has the source as its domain, so the source is
///   neither exited nor entered. Every other transition has as its domain the
///   nearest *compound* proper ancestor of the source that is also a proper
///   ancestor of every target (the least common compound ancestor), or
///   [`Domain::Root`] when there is none. Parallel states are never a domain.
///   A transition with a target that is a history state, whose parent is a
///   proper ancestor of the source, has [`Domain::ThroughHistory`] with that
///   domain as its `upper`: the states the history restores may lie below
///   the source's ancestors, so the exit set is known only once they are.
///   An engine takes the domain those states give, `upper` or a state below
///   it, and enters below it only: a state of `entry` outside that domain is
///   active and was not exited.
/// * **The exit set** is not stored: it is every *active* proper descendant
///   of the domain, innermost first, which is reverse document order; none
///   for [`Domain::Targetless`]. Which states those are depends on the
///   configuration, and the chain from the state that takes the transition
///   (the source, or a descendant of it, see
///   [`ResolvedChart::effective_transitions`]) up to the domain is always
///   among them.
/// * **`entry`.** In document order: the proper ancestors of each target below
///   the domain; for every parallel state among them, all of its other regions
///   (each entered by the descendant rule below); and for each target its
///   descendants by default entry, where a compound state enters its initial
///   child (the declared one, else its first non-history child) and a parallel
///   state enters every non-history child. A history state, a target or one
///   a compound state's initial names on the way down, enters nothing below
///   itself: it appears in `entry` as the history state, and in `history`
///   with its [`HistoryKind`]. Every parallel state at or below the parent
///   of a history state the set enters, either way, is entered without
///   completing its other regions: the set holds what every record and
///   every default of the history state enters, and the engine completes the
///   regions once it has replaced the history state; this one rule holds
///   wherever an entry set is built.
///
/// `entry` is exact when `history` is empty. When it is not, a consumer
/// replaces every history state of the set at once, before it enters
/// anything below them (W3C SCXML 3.13's effective targets): by the states
/// the record holds, or else by the history state's
/// [`history_default`](super::ResolvedState::history_default), a history
/// state a default names replaced in turn. It enters the states of `entry`
/// that are not history states, then each state that replaced a history
/// state with its default descendants (a compound state's `initial`
/// replaced the same way, as a whole), then the ancestors of those below the
/// domain, entering each region of a parallel ancestor that holds no entered
/// state by default, as W3C `addAncestorStatesToEnter` does; then it enters
/// each region that holds no entered state of a parallel state of `entry`
/// the set holds back, and the default entry of a compound state of `entry`
/// with no entered child, which adds nothing for a chart `resolve` wrote.
/// For [`Domain::ThroughHistory`] the domain is the one the substituted
/// states give, and the consumer enters only its proper descendants: a
/// state of `entry`, or an ancestor met on the walk up to the history
/// state's parent, that lies outside it was not exited and is not entered
/// again.
///
/// The same rule gives the other entry sets of the IR, each with no source:
/// a state's [`default_entry`](super::ResolvedState::default_entry), whose
/// targets are its default states and whose domain is the state itself, a
/// compound or a parallel one; and the chart's
/// [`initial_entry`](super::ResolvedChart::initial_entry), whose targets are
/// the states the chart enters first and whose domain is the root.
///
/// [`ResolvedChart::effective_transitions`]: super::ResolvedChart::effective_transitions
///
/// ```rust
/// use scxml::{Domain, State, StateId, Statechart, Transition, resolve};
///
/// // `p` enters `a` by default, and `a` goes to `b` on `go`.
/// let mut a = State::atomic("a");
/// a.transitions.push(Transition::new("go", "b"));
/// let p = State::compound("p", "a", vec![a, State::atomic("b")]);
/// let ir = resolve(&Statechart::new("p", vec![p])).unwrap();
/// let names = |ids: &[StateId]| -> Vec<String> {
///     ids.iter().map(|s| ir.states[s.index()].id.to_string()).collect()
/// };
///
/// // The row's domain is `p`: it exits the active states below `p`, and
/// // enters `b`.
/// let go = &ir.transitions[0].exit_entry;
/// assert_eq!(go.domain, Domain::State(StateId::new(0)));
/// assert_eq!(names(&go.entry), ["b"]);
/// // The chart starts with `p` and its default `a`.
/// assert_eq!(ir.initial_entry.domain, Domain::Root);
/// assert_eq!(names(&ir.initial_entry.entry), ["p", "a"]);
/// // `p`'s default entry is relative to `p`, which it does not hold.
/// let default = ir.states[0].default_entry.as_ref().unwrap();
/// assert_eq!(default.domain, Domain::State(StateId::new(0)));
/// assert_eq!(names(&default.entry), ["a"]);
/// ```
///
/// Pinned by the tests `entry_exit_*` in `tests/ir_entry_exit.rs`
/// (external, internal, targetless, self-transition, LCCA across levels,
/// parallel regions, multiple targets, shallow and deep history).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct ExitEntry {
    /// The transition domain.
    pub domain: Domain,
    /// States entered, in document order.
    pub entry: Vec<StateId>,
    /// The history states among `entry`, in document order.
    pub history: Vec<HistoryTarget>,
}

impl ExitEntry {
    pub(super) fn none() -> Self {
        Self {
            domain: Domain::Targetless,
            entry: Vec::new(),
            history: Vec::new(),
        }
    }
}

/// The state ids the entry sets of one chart may list together, and those
/// they list so far.
struct Budget {
    limit: usize,
    used: usize,
}

impl Budget {
    /// The entry set of a transition with these targets and domain, as
    /// `enter` builds it, written with `domain`. It adds at most the ids
    /// the budget has left, and stops at the first id past them: `Err` with
    /// the limit plus one.
    fn entry_set(
        &mut self,
        index: &IrIndex<'_>,
        targets: &BTreeSet<usize>,
        upper: Option<usize>,
        domain: Domain,
    ) -> Result<ExitEntry, usize> {
        let enter = enter_within(index, targets, upper, self.limit - self.used);
        if enter.past_cap {
            return Err(self.limit.saturating_add(1));
        }
        self.used += enter.set.len();
        Ok(written(index, &enter, domain))
    }
}

/// Fill `exit_entry` on every transition of `transitions`, the `entry` of
/// every history default of `states`, below the history state's parent, and
/// the `default_entry` of every compound and parallel state, relative to the
/// state; return the entry set of `initial`, the states the chart enters
/// first. A history default whose targets are those of its parent's default
/// entry, or the substituted child, refers to that entry and lists no state
/// ([`entry_reference`]). Sources and targets are positions in `states`
/// (which must be in document order).
///
/// The entry sets list at most `budget` state ids together: the build stops
/// at the first id past it, and returns `Err` with `budget` plus one.
pub(super) fn compute(
    states: &mut [ResolvedState],
    transitions: &mut [ResolvedTransition],
    initial: &[StateId],
    budget: usize,
) -> Result<ExitEntry, usize> {
    let mut budget = Budget {
        limit: budget,
        used: 0,
    };
    let (defaults, entries, initial_entry) = {
        let index = IrIndex::new(states);
        for t in transitions.iter_mut() {
            t.exit_entry = match domain(&index, t.source, &t.targets, t.transition_type) {
                None => ExitEntry::none(),
                Some((targets, upper)) => {
                    let marked = transition_domain(&index, t.source, &targets, upper);
                    budget.entry_set(&index, &targets, upper, marked)?
                }
            };
        }
        // The targets of each state's default entry, read once, for the
        // history defaults that share it and for the default entries.
        let own: Vec<Option<Vec<usize>>> = (0..states.len())
            .map(|i| default_targets(&index, i))
            .collect();
        let shareable = shareable(&index, &own);
        let unshared = unshared_defaults(&index, &shareable);
        // A history state's default is entered below its parent: the
        // engine completes the parent's other regions after it substitutes
        // the default. A default that enters what the parent's default
        // entry enters, or what the substituted child's default entry enters
        // with that child, refers to that entry, and lists no state of its
        // own.
        let mut defaults = Vec::with_capacity(states.len());
        for (h, s) in states.iter().enumerate() {
            let entry = match &s.history_default {
                None => None,
                Some(d) => Some(
                    match entry_reference(&index, &own, &shareable, &unshared, h, &d.targets) {
                        Some(reference) => reference,
                        None => {
                            let upper = s.parent.map(StateId::index);
                            let targets: BTreeSet<usize> =
                                default_targets_of(&index, &unshared, h, &d.targets)
                                    .into_iter()
                                    .filter(|&x| x < states.len())
                                    .collect();
                            HistoryDefaultEntry::Stored(budget.entry_set(
                                &index,
                                &targets,
                                upper,
                                root_or(upper),
                            )?)
                        }
                    },
                ),
            };
            defaults.push(entry);
        }
        // The default entry of a compound state enters its initial states,
        // that of a parallel state its regions, below the state.
        let mut entries = Vec::with_capacity(states.len());
        for (i, targets) in own.iter().enumerate() {
            let Some(targets) = targets else {
                entries.push(None);
                continue;
            };
            let targets: BTreeSet<usize> = targets.iter().copied().collect();
            let relative = Domain::State(id_at(i));
            entries.push(Some(budget.entry_set(
                &index,
                &targets,
                Some(i),
                relative,
            )?));
        }
        let targets: BTreeSet<usize> = initial
            .iter()
            .map(|s| s.index())
            .filter(|&x| x < states.len())
            .collect();
        let initial_entry = budget.entry_set(&index, &targets, None, Domain::Root)?;
        (defaults, entries, initial_entry)
    };
    for ((s, default), entry) in states.iter_mut().zip(defaults).zip(entries) {
        if let (Some(history), Some(default)) = (s.history_default.as_mut(), default) {
            history.entry = default;
        }
        s.default_entry = entry;
    }
    Ok(initial_entry)
}

/// The targets of the default entry of the state at `i`: a compound
/// state's initial states, by [`initial_of`], and a parallel state's
/// regions, by [`real_kids`]; `None` for every other kind.
pub(super) fn default_targets(index: &IrIndex<'_>, i: usize) -> Option<Vec<usize>> {
    match index.states().get(i).map(|s| s.kind) {
        Some(StateKind::Compound) => Some(initial_of(index, i)),
        Some(StateKind::Parallel) => Some(real_kids(index, i).collect()),
        _ => None,
    }
}

/// Whether the default entry of each state, whose targets `own` holds by
/// [`default_targets`], can be shared by a history child's default: it has
/// targets and none of them is a history state. One pass over the targets,
/// no longer than the default entries it reads them for, so that each
/// history default then asks in one step.
pub(super) fn shareable(index: &IrIndex<'_>, own: &[Option<Vec<usize>>]) -> Vec<bool> {
    own.iter()
        .map(|targets| {
            targets.as_ref().is_some_and(|targets| {
                !targets.is_empty() && targets.iter().all(|&x| !is_history(index, x))
            })
        })
        .collect()
}

/// Whether the default of the history state at `h`, whose targets are
/// `targets`, enters what its parent's default entry enters: whether the
/// parent's default entry can be shared ([`shareable`]), and the targets are
/// the parent's default ([`HistoryDefaultTargets::ParentsDefault`]) or
/// written in document order as the targets of that entry, as `own` holds
/// them for each state by [`default_targets`]. Its entry set below the
/// parent is then the parent's default entry, to which the default refers
/// ([`HistoryDefaultEntry::ParentsDefault`]). A written default is compared
/// in at most as many steps as it writes targets.
pub(super) fn shares_parents_default(
    index: &IrIndex<'_>,
    own: &[Option<Vec<usize>>],
    shareable: &[bool],
    h: usize,
    targets: &HistoryDefaultTargets,
) -> bool {
    let Some(parent) = index.parent(id_at(h)) else {
        return false;
    };
    if !shareable.get(parent.index()).copied().unwrap_or(false) {
        return false;
    }
    match targets {
        HistoryDefaultTargets::ParentsDefault => true,
        HistoryDefaultTargets::Written { targets, .. } => {
            let Some(Some(of_parent)) = own.get(parent.index()) else {
                return false;
            };
            of_parent.len() == targets.len()
                && of_parent.iter().zip(targets).all(|(&p, t)| {
                    note_enter_step();
                    p == t.index()
                })
        }
    }
}

/// The parent's default of each state whose default entry cannot be shared
/// ([`shareable`]), by [`default_of_parent`], for the defaults of its
/// history children that write no transition; `None` for every other state.
/// Each list is built once, for all the history children of its state.
pub(super) fn unshared_defaults(
    index: &IrIndex<'_>,
    shareable: &[bool],
) -> Vec<Option<Vec<usize>>> {
    (0..index.states().len())
        .map(|p| {
            let kind = index.states().get(p).map(|s| s.kind);
            let composite = matches!(kind, Some(StateKind::Compound | StateKind::Parallel));
            (composite && !shareable.get(p).copied().unwrap_or(false))
                .then(|| default_of_parent(index, p))
        })
        .collect()
}

/// The targets of the default of the history state at `h`, whose targets
/// are `targets`, as positions: those it writes, or its parent's default,
/// read from `unshared` ([`unshared_defaults`]) when the parent's default
/// entry cannot be shared, and by [`parents_default`] otherwise.
pub(super) fn default_targets_of(
    index: &IrIndex<'_>,
    unshared: &[Option<Vec<usize>>],
    h: usize,
    targets: &HistoryDefaultTargets,
) -> Vec<usize> {
    match targets {
        HistoryDefaultTargets::Written { targets, .. } => {
            targets.iter().map(|x| x.index()).collect()
        }
        HistoryDefaultTargets::ParentsDefault => index
            .parent(id_at(h))
            .and_then(|p| unshared.get(p.index()).cloned().flatten())
            .unwrap_or_else(|| parents_default(index, h)),
    }
}

/// The states the default of the history state at `h` enters when it writes
/// no transition, as positions: its parent's default entry
/// ([`default_of_parent`]); nothing for a history state at the top.
pub(crate) fn parents_default(index: &IrIndex<'_>, h: usize) -> Vec<usize> {
    index
        .parent(id_at(h))
        .map_or_else(Vec::new, |p| default_of_parent(index, p.index()))
}

/// Whether some records may put one of the states that replace `targets`
/// below another, so that an engine compares them at each microstep that
/// takes the row. What replaces a history state lies below its parent, so a
/// list is safe when the subtrees of its states, that of the parent for a
/// history state, are apart; and so must be the lists of the defaults the
/// history states write, each read once.
#[cfg(any(feature = "codegen", feature = "interpret"))]
pub(crate) fn may_overlap(index: &IrIndex<'_>, targets: &[StateId]) -> bool {
    let mut seen = HashSet::new();
    let mut lists = vec![targets];
    while let Some(list) = lists.pop() {
        let mut spans = Vec::new();
        for &t in list {
            let Some(state) = index.states().get(t.index()) else {
                continue;
            };
            let top = if matches!(state.kind, StateKind::History(_)) {
                if seen.insert(t.index())
                    && let Some(HistoryDefaultTargets::Written { targets, .. }) =
                        state.history_default.as_ref().map(|d| &d.targets)
                {
                    lists.push(targets);
                }
                index.parent(t).unwrap_or(t)
            } else {
                t
            };
            spans.push((top.index(), index.subtree_end(top).unwrap_or(0)));
        }
        spans.sort_unstable();
        if spans.windows(2).any(|w| w[1].0 < w[0].1) {
            return true;
        }
    }
    false
}

/// The states a history child of the state at `p` enters by default when it
/// writes no transition: a compound state's initial states ([`initial_of`]),
/// or, when they name a history state, its first child that is not a history
/// state, so that the default never names a history state; every region of a
/// parallel state ([`real_kids`]); nothing for a state of another kind.
fn default_of_parent(index: &IrIndex<'_>, p: usize) -> Vec<usize> {
    match index.states().get(p).map(|s| s.kind) {
        Some(StateKind::Compound) => {
            let initial = initial_of(index, p);
            if initial.iter().any(|&x| is_history(index, x)) {
                real_kids(index, p).take(1).collect()
            } else {
                initial
            }
        }
        Some(StateKind::Parallel) => real_kids(index, p).collect(),
        _ => Vec::new(),
    }
}

/// The child that a history child of the parent of the state at `h`
/// enters by default when it writes no transition, when that parent is a
/// compound state whose initial states name a history state: its first child
/// that is not a history state, read from `unshared`
/// ([`unshared_defaults`]), in one step. `None` for every other parent, and
/// for a compound parent without such a child.
pub(super) fn substituted_child(
    index: &IrIndex<'_>,
    unshared: &[Option<Vec<usize>>],
    h: usize,
) -> Option<usize> {
    let p = index.parent(id_at(h))?.index();
    if index.states().get(p).map(|s| s.kind) != Some(StateKind::Compound) {
        return None;
    }
    // A compound state's default cannot be shared when its initial states
    // are empty or name a history state; only the second gives one child.
    match unshared.get(p)?.as_deref()? {
        [child] => Some(*child),
        _ => None,
    }
}

/// The reference the entry of the default of the history state at `h`,
/// whose targets are `targets`, holds instead of its set, `None` when it
/// stores the set ([`HistoryDefaultEntry::Stored`]):
/// [`HistoryDefaultEntry::ParentsDefault`] when its parent's default entry
/// can be shared and the targets are that entry's
/// ([`shares_parents_default`]), and
/// [`HistoryDefaultEntry::SubstitutedChild`] when the parent's default
/// substitutes a child ([`substituted_child`]) and the targets are the
/// parent's default or that one child written. `own`, `shareable` and
/// `unshared` are those of [`default_targets`], [`shareable`] and
/// [`unshared_defaults`]. A written default is compared in at most as many
/// steps as it writes targets, so `resolve` and the check ask it of every
/// history state in steps linear in the chart.
pub(super) fn entry_reference(
    index: &IrIndex<'_>,
    own: &[Option<Vec<usize>>],
    shareable: &[bool],
    unshared: &[Option<Vec<usize>>],
    h: usize,
    targets: &HistoryDefaultTargets,
) -> Option<HistoryDefaultEntry> {
    if shares_parents_default(index, own, shareable, h, targets) {
        return Some(HistoryDefaultEntry::ParentsDefault);
    }
    let child = substituted_child(index, unshared, h)?;
    let substituted = match targets {
        HistoryDefaultTargets::ParentsDefault => true,
        HistoryDefaultTargets::Written { targets, .. } => match targets.as_slice() {
            [only] => {
                note_enter_step();
                only.index() == child
            }
            _ => false,
        },
    };
    substituted.then_some(HistoryDefaultEntry::SubstitutedChild)
}

/// The targets of a transition from `source` to `targets` of type
/// `transition_type`, as positions, and its domain (`None` for the root),
/// or `None` when its source is out of range or no target is in range.
pub(crate) fn domain(
    index: &IrIndex<'_>,
    source: StateId,
    targets: &[StateId],
    transition_type: TransitionType,
) -> Option<(BTreeSet<usize>, Option<usize>)> {
    let states = index.states();
    let from = states.get(source.index())?;
    let targets: BTreeSet<usize> = targets
        .iter()
        .map(|id| id.index())
        .filter(|&x| x < states.len())
        .collect();
    if targets.is_empty() {
        return None;
    }
    let inside = |a: StateId| targets.iter().all(|&x| index.is_descendant(id_at(x), a));

    let internal = transition_type == TransitionType::Internal
        && from.kind == StateKind::Compound
        && inside(source);
    let domain: Option<usize> = if internal {
        Some(source.index())
    } else {
        index
            .ancestors(source)
            .find(|&a| {
                states
                    .get(a.index())
                    .is_some_and(|s| s.kind == StateKind::Compound)
                    && inside(a)
            })
            .map(StateId::index)
    };
    Some((targets, domain))
}

/// The entry set of a transition with these targets and this domain, as
/// positions, with no bound. A parallel state whose history child is among
/// the targets, or is named by the initial states of a compound state the
/// set enters by default, is entered without completing its regions, which
/// the substitution of the history state decides; a caller that substitutes
/// the history state completes every parallel ancestor after it. The unit
/// tests build entry sets with it; `resolve` and the check build them within
/// a bound.
#[cfg(test)]
pub(crate) fn enter<'t, 'a>(
    index: &'t IrIndex<'a>,
    targets: &BTreeSet<usize>,
    domain: Option<usize>,
) -> Enter<'t, 'a> {
    enter_within(index, targets, domain, usize::MAX)
}

/// The entry set `enter` builds for `targets` below `domain`, written with
/// `written_domain`, when it holds at most `cap` states, else `None`; and the
/// states the build added, which are at most `cap`.
pub(super) fn built_within(
    index: &IrIndex<'_>,
    targets: &BTreeSet<usize>,
    domain: Option<usize>,
    written_domain: Domain,
    cap: usize,
) -> (Option<ExitEntry>, usize) {
    let enter = enter_within(index, targets, domain, cap);
    let added = enter.set.len();
    if enter.past_cap {
        return (None, added);
    }
    (Some(written(index, &enter, written_domain)), added)
}

/// The entry set `enter` builds, adding at most `cap` states: it stops at
/// the first state past them, and marks the set as past its cap.
fn enter_within<'t, 'a>(
    index: &'t IrIndex<'a>,
    targets: &BTreeSet<usize>,
    domain: Option<usize>,
    cap: usize,
) -> Enter<'t, 'a> {
    let mut enter = Enter::new(index);
    enter.cap = cap;
    // Every parallel state at or below the parent of a history state among
    // the targets is entered without completing its regions: every record
    // and default of the history state enters the compound states the set
    // holds, and the engine completes the regions once it has replaced the
    // history state. The same holds for a history state that a compound
    // state's initial names on the way down.
    for &x in targets {
        enter.hold_below_parent(x);
    }
    enter.holds_initial_history = true;
    for &x in targets {
        enter.descendants(x);
    }
    for &x in targets {
        enter.ancestors(x, domain);
    }
    enter
}

/// The domain written for a set whose domain is `upper`: the state, or the
/// root for `None`.
fn root_or(upper: Option<usize>) -> Domain {
    match upper {
        Some(d) => Domain::State(id_at(d)),
        None => Domain::Root,
    }
}

/// The entry set `enter` holds, with `domain`: its states, and the history
/// states among them, in document order.
fn written(index: &IrIndex<'_>, enter: &Enter<'_, '_>, domain: Domain) -> ExitEntry {
    let states = index.states();
    let entry = enter.set.iter().map(|&i| id_at(i)).collect();
    let history = enter
        .history
        .iter()
        .filter_map(|&i| match states.get(i).map(|s| s.kind) {
            Some(StateKind::History(kind)) => Some(HistoryTarget {
                state: id_at(i),
                kind,
            }),
            _ => None,
        })
        .collect();
    ExitEntry {
        domain,
        entry,
        history,
    }
}

/// The domain and entry set of a transition from `source` to `targets` of
/// type `transition_type`, with no bound, for the unit tests; `resolve` and
/// the check build them within a bound.
#[cfg(test)]
pub(crate) fn exit_entry(
    index: &IrIndex<'_>,
    source: StateId,
    targets: &[StateId],
    transition_type: TransitionType,
) -> ExitEntry {
    let Some((targets, upper)) = domain(index, source, targets, transition_type) else {
        return ExitEntry::none();
    };
    let enter = enter(index, &targets, upper);
    written(
        index,
        &enter,
        transition_domain(index, source, &targets, upper),
    )
}

/// The domain written for a transition from `source` whose targets give the
/// domain `upper`: [`Domain::ThroughHistory`] when a target is a history
/// state whose parent is a proper ancestor of `source`, otherwise the state
/// or the root.
pub(super) fn transition_domain(
    index: &IrIndex<'_>,
    source: StateId,
    targets: &BTreeSet<usize>,
    upper: Option<usize>,
) -> Domain {
    let through_history = targets.iter().any(|&x| {
        is_history(index, x)
            && index
                .parent(id_at(x))
                .is_some_and(|p| index.is_descendant(source, p))
    });
    if through_history {
        Domain::ThroughHistory {
            upper: upper.map(id_at),
        }
    } else {
        root_or(upper)
    }
}

/// The children of state `i` that count as regions or substates: those it
/// lists that lie inside its subtree, without the history pseudo-states.
pub(crate) fn real_kids<'t>(index: &'t IrIndex<'_>, i: usize) -> impl Iterator<Item = usize> + 't {
    let at = id_at(i);
    index
        .children(at)
        .iter()
        .copied()
        .filter(move |&k| index.is_descendant(k, at))
        .map(StateId::index)
        .filter(move |&k| !is_history(index, k))
}

/// The states `i` enters by default, by the crate's one default-entry
/// rule ([`default_entry_by`]): those of its `initial` list that are
/// proper descendants of it, when there is one, otherwise its first
/// child inside its subtree that is not a history state.
pub(crate) fn initial_of(index: &IrIndex<'_>, i: usize) -> Vec<usize> {
    let Some(state) = index.states().get(i) else {
        return Vec::new();
    };
    let at = id_at(i);
    let declared: Vec<StateId> = state
        .initial
        .iter()
        .copied()
        .filter(|&c| index.is_descendant(c, at))
        .collect();
    let children = index
        .children(at)
        .iter()
        .filter(|&&k| index.is_descendant(k, at))
        .map(|k| (k, is_history(index, k.index())));
    default_entry_by(state.kind, &declared, children)
        .iter()
        .map(|k| k.index())
        .collect()
}

/// Whether the state at position `i` is a history pseudo-state.
fn is_history(index: &IrIndex<'_>, i: usize) -> bool {
    index
        .states()
        .get(i)
        .is_some_and(|s| matches!(s.kind, StateKind::History(_)))
}

/// The id of the state at position `i`.
fn id_at(i: usize) -> StateId {
    StateId::new(u32::try_from(i).unwrap_or(u32::MAX))
}

/// Accumulator for the entry set.
pub(crate) struct Enter<'t, 'a> {
    index: &'t IrIndex<'a>,
    set: BTreeSet<usize>,
    history: BTreeSet<usize>,
    /// Every proper ancestor of a state in `set`, so that [`Self::covered`]
    /// is one lookup rather than a scan of the set.
    above: HashSet<usize>,
    /// The most states the set may hold; no bound for an accumulator built
    /// by [`Self::new`].
    cap: usize,
    /// Whether a state past `cap` was refused, after which nothing more is
    /// added.
    past_cap: bool,
    /// The parents of the history states the set enters, none inside
    /// another: [`Self::ancestors`] enters every parallel state at or below
    /// one of them without completing its regions.
    held: Vec<usize>,
    /// Whether a compound state entered by default adds to `held` the
    /// parent of each history state its initial states name, as the static
    /// builder does; an accumulator built by [`Self::new`] adds none.
    holds_initial_history: bool,
    /// The parallel states whose regions [`Self::complete`] has completed.
    completed: HashSet<usize>,
}

impl<'t, 'a> Enter<'t, 'a> {
    /// An empty accumulator over `index`.
    pub(crate) fn new(index: &'t IrIndex<'a>) -> Self {
        Self {
            index,
            set: BTreeSet::new(),
            history: BTreeSet::new(),
            above: HashSet::new(),
            cap: usize::MAX,
            past_cap: false,
            held: Vec::new(),
            holds_initial_history: false,
            completed: HashSet::new(),
        }
    }

    /// Add `i` to the set, and its proper ancestors to `above`. The walk up
    /// stops at the first ancestor already there, whose own ancestors are
    /// there too, so each state joins `above` once. A state the set does not
    /// hold, met when the set holds `cap` states already, is refused and
    /// marks the set as past its cap.
    pub(crate) fn insert(&mut self, i: usize) {
        if self.set.contains(&i) {
            return;
        }
        if self.set.len() >= self.cap {
            self.past_cap = true;
            return;
        }
        self.set.insert(i);
        for a in self.index.ancestors(id_at(i)) {
            note_enter_step();
            if !self.above.insert(a.index()) {
                break;
            }
        }
    }

    /// The states entered, in document order.
    #[cfg(feature = "interpret")]
    pub(crate) fn into_set(self) -> BTreeSet<usize> {
        self.set
    }

    /// Whether a proper descendant of `i` is in the set.
    #[cfg(feature = "interpret")]
    pub(crate) fn holds_below(&self, i: usize) -> bool {
        note_enter_step();
        self.above.contains(&i)
    }

    /// Whether `i` or a descendant of `i` is in the set.
    pub(crate) fn covered(&self, i: usize) -> bool {
        note_enter_step();
        self.set.contains(&i) || self.above.contains(&i)
    }

    /// When the state at `x` is a history state, hold back every parallel
    /// state at or below its parent: keep the parent among `held`, unless it
    /// lies inside one kept there already, and drop those inside it.
    fn hold_below_parent(&mut self, x: usize) {
        if !is_history(self.index, x) {
            return;
        }
        let Some(p) = self.index.parent(id_at(x)).map(StateId::index) else {
            return;
        };
        let index = self.index;
        let inside = |a: usize, b: usize| a == b || index.is_descendant(id_at(a), id_at(b));
        if self.held.iter().any(|&h| inside(p, h)) {
            return;
        }
        self.held.retain(|&h| !inside(h, p));
        self.held.push(p);
    }

    /// Whether [`Self::ancestors`] enters the parallel state at `a` without
    /// completing its regions: it lies at or below a parent in `held`.
    fn is_held(&self, a: usize) -> bool {
        let index = self.index;
        self.held
            .iter()
            .any(|&h| a == h || index.is_descendant(id_at(a), id_at(h)))
    }

    /// The kind of the state at position `i`, `None` out of range.
    fn kind(&self, i: usize) -> Option<StateKind> {
        self.index.states().get(i).map(|s| s.kind)
    }

    /// W3C `addDescendantStatesToEnter`, history kept as the history state.
    /// Nothing is added once the set is past its cap. In the static builder
    /// a compound state holds back every parallel state at or below the
    /// parent of each history state its initial states name before its
    /// ancestor walk, so that the walk enters those parallel states without
    /// completing their regions, which the engine completes once it has
    /// replaced the history state.
    pub(crate) fn descendants(&mut self, i: usize) {
        self.insert(i);
        if self.past_cap {
            return;
        }
        match self.kind(i) {
            Some(StateKind::History(_)) => {
                self.history.insert(i);
            }
            Some(StateKind::Compound) => {
                let initial = initial_of(self.index, i);
                if self.holds_initial_history {
                    for &x in &initial {
                        self.hold_below_parent(x);
                    }
                }
                for &init in &initial {
                    self.descendants(init);
                }
                for &init in &initial {
                    self.ancestors(init, Some(i));
                }
            }
            Some(StateKind::Parallel) => self.complete(i),
            Some(StateKind::Atomic | StateKind::Final) | None => {}
        }
    }

    /// W3C `addAncestorStatesToEnter`: ancestors of `i` below `stop`.
    /// Nothing is added once the set is past its cap. A parallel state that
    /// the static builder holds back, at or below the parent of a history
    /// state that is a target or that a compound state's initial names on the
    /// way down, is entered without completing its regions; an accumulator
    /// built by [`Self::new`] holds back none.
    pub(crate) fn ancestors(&mut self, i: usize, stop: Option<usize>) {
        if self.past_cap {
            return;
        }
        let chain: Vec<usize> = self
            .index
            .ancestors(id_at(i))
            .map(StateId::index)
            .take_while(|&a| Some(a) != stop)
            .collect();
        for a in chain {
            self.insert(a);
            if self.past_cap {
                return;
            }
            if self.kind(a) == Some(StateKind::Parallel) && !self.is_held(a) {
                self.complete(a);
            }
        }
    }

    /// Enter each region of the parallel state at `p` that the set does not
    /// cover, by [`Self::descendants`], the first time the build completes
    /// `p`, and nothing after: a region once covered stays covered, so a
    /// second pass would add nothing. The regions of each parallel state are
    /// tested once per build, however many targets lie below it, so that a
    /// list naming a state in each of `n` regions is entered in steps linear
    /// in `n`. Nothing is added once the set is past its cap.
    fn complete(&mut self, p: usize) {
        if !self.completed.insert(p) {
            return;
        }
        let regions: Vec<usize> = real_kids(self.index, p).collect();
        for r in regions {
            if self.past_cap {
                return;
            }
            if !self.covered(r) {
                self.descendants(r);
            }
        }
    }
}

/// Count the steps of [`Enter`] in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_enter_step() {}

#[cfg(test)]
thread_local! {
    /// Ancestor steps and cover checks of [`Enter`] on this thread.
    pub(crate) static ENTER_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_enter_step() {
    ENTER_STEPS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::ENTER_STEPS;
    use crate::model::{State, Statechart, Transition};
    use crate::resolve::resolve;

    /// A parallel state of `n` atomic regions with one transition, into
    /// itself, that every region inherits.
    fn wide(n: usize) -> Statechart {
        let regions = (0..n).map(|i| State::atomic(format!("r{i}"))).collect();
        let p = {
            let mut s = State::parallel("p", regions);
            s.transitions = vec![Transition::new("go", "p")];
            s
        };
        Statechart::new("p", vec![p])
    }

    #[test]
    fn a_transition_every_region_inherits_is_entered_once_in_linear_steps() {
        for n in [1_000, 2_000] {
            let ir = resolve(&wide(n)).unwrap();
            assert_eq!(ir.transitions.len(), 1, "{n} regions: stored once");
            // The steps of the one entry set, built again as resolve builds
            // it.
            let t = &ir.transitions[0];
            let index = ir.index();
            ENTER_STEPS.with(|v| v.set(0));
            let again = super::exit_entry(&index, t.source, &t.targets, t.transition_type);
            let steps = ENTER_STEPS.with(std::cell::Cell::get);
            assert_eq!(again, t.exit_entry, "{n} regions");
            let stored: usize = ir
                .transitions
                .iter()
                .map(|t| t.exit_entry.entry.len())
                .sum();
            assert_eq!(
                stored,
                n + 1,
                "{n} regions: one entry set, p and its regions"
            );
            // One cover check and one step up to `p` per region.
            assert_eq!(steps, 2 * n as u64, "{n} regions");
        }
    }

    /// `s`, with one transition into the parallel state `p` of `n` regions
    /// of two states each.
    fn wide_regions(n: usize) -> Statechart {
        let regions = (0..n)
            .map(|i| {
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![
                        State::atomic(format!("r{i}a")),
                        State::atomic(format!("r{i}b")),
                    ],
                )
            })
            .collect();
        let mut s = State::atomic("s");
        s.transitions.push(Transition::new("go", "p"));
        Statechart::new("s", vec![s, State::parallel("p", regions)])
    }

    /// The state ids every entry set of `ir` lists, together.
    fn stored(ir: &crate::resolve::ResolvedChart) -> usize {
        let sets = ir
            .transitions
            .iter()
            .map(|t| &t.exit_entry)
            .chain(ir.states.iter().filter_map(|s| s.default_entry.as_ref()))
            .chain(ir.states.iter().filter_map(|s| {
                match s.history_default.as_ref().map(|d| &d.entry) {
                    Some(super::HistoryDefaultEntry::Stored(stored)) => Some(stored),
                    _ => None,
                }
            }))
            .chain(std::iter::once(&ir.initial_entry));
        sets.map(|set| set.entry.len()).sum()
    }

    #[test]
    fn the_entry_budget_stops_the_build_at_the_first_id_past_it() {
        use crate::error::{Limit, ScxmlError};
        use crate::resolve::{ResolveLimits, resolve_with};

        let chart = wide_regions(5_000);
        let limit = 100;
        ENTER_STEPS.with(|v| v.set(0));
        let refused = resolve_with(&chart, &ResolveLimits::default().with_max_entry_ids(limit));
        let steps = ENTER_STEPS.with(std::cell::Cell::get);
        assert_eq!(
            refused,
            Err(ScxmlError::LimitExceeded {
                what: Limit::EntryIds,
                limit,
                actual: limit + 1,
            })
        );
        // Each id added costs a cover check and the steps up to its first
        // ancestor already above the set, two here; the build stops at the
        // id past the bound.
        println!("{steps} steps for a budget of {limit}");
        assert!(steps <= 4 * (limit as u64 + 1), "{steps} steps");

        // At exactly the ids the resolved chart stores, it resolves; one
        // fewer is refused at the last of them.
        let total = stored(&crate::resolve::resolve(&chart).unwrap());
        assert!(total > 10_000, "population: {total} ids");
        let at =
            |budget| resolve_with(&chart, &ResolveLimits::default().with_max_entry_ids(budget));
        assert!(at(total).is_ok(), "{total} ids");
        assert_eq!(
            at(total - 1),
            Err(ScxmlError::LimitExceeded {
                what: Limit::EntryIds,
                limit: total - 1,
                actual: total,
            })
        );
    }

    /// `s`, with one transition whose targets name the second state
    /// `r{i}b` of each of the first `named` of the `n` regions of the
    /// parallel state `p`, each region a compound of `r{i}a` and `r{i}b`.
    fn spread(n: usize, named: usize) -> Statechart {
        let regions = (0..n)
            .map(|i| {
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![
                        State::atomic(format!("r{i}a")),
                        State::atomic(format!("r{i}b")),
                    ],
                )
            })
            .collect();
        let mut go = Transition::new("go", "r0b");
        go.targets = (0..named).map(|i| format!("r{i}b").into()).collect();
        let mut s = State::atomic("s");
        s.transitions.push(go);
        Statechart::new("s", vec![s, State::parallel("p", regions)])
    }

    #[test]
    fn a_row_naming_a_state_in_each_region_is_entered_in_linear_steps() {
        // Each target walks up through `p`, whose regions the build
        // completes at the first walk only, so the steps stay within a
        // bound per id stored, where testing every region again at each
        // target would take the square of the regions.
        let [narrow, broad] = [1_000, 8_000].map(|n| {
            ENTER_STEPS.with(|v| v.set(0));
            let ir = resolve(&spread(n, n)).unwrap();
            let steps = ENTER_STEPS.with(std::cell::Cell::get);
            let total = stored(&ir) as u64;
            println!("{n} regions: {steps} steps for entry sets of {total} ids");
            assert!(
                steps <= 4 * total,
                "{n} regions: {steps} steps for {total} ids"
            );
            steps
        });
        assert!(broad <= 8 * narrow + 64, "{narrow} then {broad}");
    }

    #[test]
    fn the_entry_set_of_a_spread_row_is_the_one_the_list_gives() {
        // Four of the five regions are named: the set holds `p`, each
        // region, the state named in each of the four and the default
        // `r4a` of the fifth, which the build enters when it completes the
        // regions of `p`, and nothing else.
        let ir = resolve(&spread(5, 4)).unwrap();
        let id = |s: &super::StateId| ir.states[s.index()].id.to_string();
        let entered: BTreeSet<String> = ir.transitions[0].exit_entry.entry.iter().map(id).collect();
        let expected: BTreeSet<String> = ["p", "r0", "r1", "r2", "r3", "r4"]
            .into_iter()
            .map(String::from)
            .chain((0..4).map(|i| format!("r{i}b")))
            .chain(std::iter::once("r4a".to_string()))
            .collect();
        assert_eq!(entered, expected);
    }

    #[test]
    fn entry_sets_of_a_wide_parallel_resolve() {
        // One transition into a parallel state of 5,000 regions of two
        // states each.
        let n = 5_000;
        let chart = wide_regions(n);
        ENTER_STEPS.with(|v| v.set(0));
        let ir = resolve(&chart).unwrap();
        let steps = ENTER_STEPS.with(std::cell::Cell::get);
        assert_eq!(ir.transitions.len(), 1);
        let entry = ir.transitions[0].exit_entry.entry.len();
        assert_eq!(entry, 2 * n + 1, "p, each region and its initial child");
        // Every entry set resolve stores, together, in at most two steps an
        // id.
        let total = stored(&ir);
        assert!(
            steps <= 2 * total as u64,
            "{steps} steps for entry sets of {total} ids"
        );
    }
}
