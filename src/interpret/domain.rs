//! The domain of a transition into a history state from inside that state's
//! parent, as the W3C algorithm's Appendix D takes it.
//!
//! Such a transition stores [`Domain::ThroughHistory`], whose `upper` is the
//! domain the targets as written give. Appendix D's `getTransitionDomain`
//! takes the domain from the effective targets instead
//! (`getEffectiveTargetStates`): each history target replaced by the states
//! its record holds, or, when it holds none, by the effective targets of its
//! default. A history state's record and the targets of its default lie
//! below its parent, and so does the source, since the parent is a proper
//! ancestor of it; `upper` is that parent, or the nearest compound state
//! above a parallel one. So the domain the effective targets give is `upper`
//! or a state below it, and the search for it ends at `upper`, which bounds
//! it also on a record a caller wrote.
//!
//! [`Domain::ThroughHistory`]: crate::resolve::Domain::ThroughHistory

use std::collections::{BTreeMap, BTreeSet, HashSet};

use super::StepError;
use super::machine::{Holder, out_of_range};
use crate::model::StateKind;
use crate::model::transition::TransitionType;
use crate::resolve::entry_exit::parents_default;
use crate::resolve::{
    ActionId, HistoryDefaultTargets, IrIndex, IrTable, ResolvedTransition, StateId, TransitionId,
};

/// What one history state of a list stands for, as [`substitute`] meets it.
pub(super) enum Taken<'h, 'i> {
    /// A state that is not a history state, which stands for itself.
    State(usize),
    /// The states the record of a history state holds, in document order.
    Record(&'h BTreeSet<usize>),
    /// A history state that holds no record and takes its written default:
    /// the history state and the actions of its default. Its targets are
    /// substituted in turn.
    Default(usize, &'i [ActionId]),
}

/// W3C SCXML 3.13's replacement of the history states of a list: each
/// history state of `targets` stands for the states its record in `history`
/// holds, or, when it holds none, for its default, the targets it writes
/// (whose actions are noted) or else its parent's default entry, each of
/// those replaced in turn. `take` is told each state, record and default
/// taken, in the order of the list as the recursive procedure meets them.
///
/// The interpreter's entry and the effective domain share it, each with the
/// records it reads: the entry those after the exits of its microstep, the
/// domain those before. Each history state is replaced once per call, on an
/// explicit worklist, so a default that names a history state already
/// replaced adds nothing, and a cycle of defaults, which `resolve` refuses,
/// ends on an IR edited to hold one.
pub(super) fn substitute<'h, 'i>(
    index: &IrIndex<'i>,
    history: &'h BTreeMap<usize, BTreeSet<usize>>,
    targets: &[StateId],
    holder: Holder,
    mut take: impl FnMut(Taken<'h, 'i>),
) -> Result<(), StepError> {
    let mut replaced: HashSet<usize> = HashSet::new();
    // The states to visit, the next one last, in the order the recursive
    // procedure visits them, so that a refusal names the entry it would.
    let mut work: Vec<(usize, Holder)> =
        targets.iter().rev().map(|t| (t.index(), holder)).collect();
    let states = index.states();
    while let Some((s, holder)) = work.pop() {
        note_domain_step();
        let state = states
            .get(s)
            .ok_or_else(|| out_of_range(IrTable::States, s, holder))?;
        if !matches!(state.kind, StateKind::History(_)) {
            take(Taken::State(s));
            continue;
        }
        if !replaced.insert(s) {
            continue;
        }
        if let Some(record) = history.get(&s).filter(|r| !r.is_empty()) {
            take(Taken::Record(record));
            continue;
        }
        match state.history_default.as_ref().map(|d| &d.targets) {
            Some(HistoryDefaultTargets::Written {
                targets,
                action_ids,
            }) => {
                take(Taken::Default(s, action_ids));
                work.extend(targets.iter().rev().map(|t| (t.index(), Holder::State(s))));
            }
            // A chart the full tier of the check refuses may hold no
            // default; it takes the parent's default entry too.
            Some(HistoryDefaultTargets::ParentsDefault) | None => {
                work.extend(
                    parents_default(index, s)
                        .into_iter()
                        .rev()
                        .map(|t| (t, Holder::State(s))),
                );
            }
        }
    }
    Ok(())
}

/// The first and the last, in document order, of the states that Appendix
/// D's `getEffectiveTargetStates` gives for `targets`, the targets of
/// `transition`, by [`substitute`]; `None` when it gives none. A record is
/// a set in document order, so it gives its first and its last state in one
/// read each, whatever its size, and the list of the effective targets is
/// never written.
///
/// The record read is the one the caller passes: for a microstep, the
/// record before its exits.
fn effective_span(
    index: &IrIndex<'_>,
    history: &BTreeMap<usize, BTreeSet<usize>>,
    targets: &[StateId],
    transition: TransitionId,
) -> Result<Option<(usize, usize)>, StepError> {
    let mut span: Option<(usize, usize)> = None;
    let mut widen = |first: usize, last: usize| {
        span = Some(span.map_or((first, last), |(a, b)| (a.min(first), b.max(last))));
    };
    substitute(
        index,
        history,
        targets,
        Holder::Transition(transition),
        |taken| match taken {
            Taken::State(s) => widen(s, s),
            Taken::Record(record) => {
                if let (Some(&first), Some(&last)) = (record.first(), record.last()) {
                    widen(first, last);
                }
            }
            Taken::Default(..) => {}
        },
    )?;
    Ok(span)
}

/// Appendix D's `getTransitionDomain` for `row`, the row of `transition`,
/// whose stored domain is [`ThroughHistory`] with `upper` (`None` for the
/// root): `None` for the root, else the position of the domain.
///
/// With the effective targets read from `history`: when the row is
/// internal, its source a compound state, and every effective target a
/// proper descendant of the source, the source; else the nearest compound
/// proper ancestor of the source that is a proper ancestor of every
/// effective target (`findLCCA`), the search ending at `upper`, which it
/// returns when no state below it qualifies. With no effective target (a
/// cycle of defaults), `upper`.
///
/// Whether a state holds every effective target is one test on the first
/// and the last of them in document order, since a subtree is a range of
/// positions, and [`effective_span`] gives those two without the others, so
/// the work is linear in the targets written, the defaults followed and the
/// depth of the source, whatever the records hold.
///
/// [`ThroughHistory`]: crate::resolve::Domain::ThroughHistory
pub(super) fn effective_domain(
    index: &IrIndex<'_>,
    history: &BTreeMap<usize, BTreeSet<usize>>,
    row: &ResolvedTransition,
    transition: TransitionId,
    upper: Option<usize>,
) -> Result<Option<usize>, StepError> {
    let Some((first, last)) = effective_span(index, history, &row.targets, transition)? else {
        return Ok(upper);
    };
    let (first, last) = (state_id(first), state_id(last));
    let holds_all = |a: StateId| index.is_descendant(first, a) && index.is_descendant(last, a);
    let compound = |a: StateId| {
        index
            .states()
            .get(a.index())
            .is_some_and(|s| s.kind == StateKind::Compound)
    };
    if row.transition_type == TransitionType::Internal
        && compound(row.source)
        && holds_all(row.source)
    {
        return Ok(Some(row.source.index()));
    }
    for a in index.ancestors(row.source) {
        note_domain_step();
        if Some(a.index()) == upper || (compound(a) && holds_all(a)) {
            return Ok(Some(a.index()));
        }
    }
    Ok(None)
}

/// The id of the state at position `i`.
fn state_id(i: usize) -> StateId {
    StateId::new(u32::try_from(i).unwrap_or(u32::MAX))
}

/// Count the work of the effective domain in unit tests; nothing outside
/// them.
#[cfg(not(test))]
#[inline(always)]
fn note_domain_step() {}

#[cfg(test)]
thread_local! {
    /// States visited and ancestor steps of the effective domains on this
    /// thread.
    static DOMAIN_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_domain_step() {
    DOMAIN_STEPS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use super::DOMAIN_STEPS;
    use crate::interpret::{Env, Event, Machine, guards_by_text};
    use crate::model::{HistoryKind, State, Statechart, Transition};
    use crate::resolve::resolve;

    /// The compound state `w`, whose initial names the parallel state `q` of
    /// `n` regions of two states each, every region moving to its second
    /// state on `go`, beside `w`'s deep history child `hw`; the first
    /// region's first state goes to `hw` on `back`, from inside `w`, and so
    /// does every region's when `every` is set; `out` leaves `w` for `x`,
    /// whose `in` enters `w` again.
    fn restore_from_inside(n: usize, every: bool) -> crate::resolve::ResolvedChart {
        let regions = (0..n)
            .map(|i| {
                let mut a = State::atomic(format!("r{i}a"));
                a.transitions.push(Transition::new("go", format!("r{i}b")));
                if i == 0 || every {
                    a.transitions.push(Transition::new("back", "hw"));
                }
                State::compound(
                    format!("r{i}"),
                    format!("r{i}a"),
                    vec![a, State::atomic(format!("r{i}b"))],
                )
            })
            .collect();
        let mut w = State::compound(
            "w",
            "q",
            vec![
                State::history("hw", HistoryKind::Deep),
                State::parallel("q", regions),
            ],
        );
        w.transitions.push(Transition::new("out", "x"));
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("in", "w"));
        resolve(&Statechart::new("w", vec![w, x])).expect("resolves")
    }

    /// The work of the effective domains of `back` on
    /// `restore_from_inside(n, every)`, after `go`, `out` and `in`, when the
    /// record of `hw` holds one leaf of each of the `n` regions.
    fn work_of_a_restore_from_inside(n: usize, every: bool) -> u64 {
        let ir = restore_from_inside(n, every);
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let mut cfg = machine.initial(&env).expect("initial").configuration;
        for event in ["go", "out", "in"] {
            cfg = machine
                .step(&cfg, &Event::new(event), &env)
                .expect("step")
                .configuration;
        }
        assert_eq!(cfg.history.get("hw").map(Vec::len), Some(n));
        DOMAIN_STEPS.with(|v| v.set(0));
        let back = machine.step(&cfg, &Event::new("back"), &env).expect("step");
        assert!((0..n).all(|i| back.configuration.is_active(&format!("r{i}b"))));
        DOMAIN_STEPS.with(std::cell::Cell::get)
    }

    #[test]
    fn the_effective_domain_is_linear_in_the_restored_states() {
        // The history state is visited once and its record read at its first
        // and its last leaf; the search walks the source's ancestors up to
        // `w`. Twice the regions cost at most twice the work, and a constant.
        let small = work_of_a_restore_from_inside(500, false);
        let large = work_of_a_restore_from_inside(1_000, false);
        println!("visits: {small} at 500 regions, {large} at 1,000");
        assert!(small >= 2, "{small} visits for 500 recorded leaves");
        assert!(
            large <= 2 * small + 4,
            "{large} at 1,000 against {small} at 500"
        );
    }

    /// The states read to replace the history states of `targets` in one
    /// microstep, by a row outside their parents and after each left a record.
    fn replacements_of(targets: &[&str]) -> u64 {
        let history = |id: &str| State::history(id, HistoryKind::Deep);
        let region = |i: usize| {
            let children = vec![history(&format!("h{i}")), State::atomic(format!("a{i}"))];
            State::compound(format!("r{i}"), format!("a{i}"), children)
        };
        let mut hw = history("hw");
        hw.transitions.push(Transition::eventless("a0"));
        let mut w = State::parallel("w", vec![hw, region(0), region(1)]);
        w.transitions.push(Transition::new("out", "x"));
        let mut x = State::atomic("x");
        let mut back = Transition::new("back", "");
        back.targets = targets.iter().map(|&t| t.into()).collect();
        x.transitions.push(back);
        let ir = resolve(&Statechart::new("w", vec![w, x])).expect("resolves");
        let machine = Machine::try_new(&ir).expect("admitted");
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let cfg = machine.initial(&env).expect("initial").configuration;
        let step = |cfg, event| machine.step(cfg, &Event::new(event), &env).expect("step");
        let outside = step(&cfg, "out").configuration;
        DOMAIN_STEPS.with(|v| v.set(0));
        let back = step(&outside, "back").configuration;
        assert!(back.is_active("a0") && back.is_active("a1"));
        DOMAIN_STEPS.with(std::cell::Cell::get)
    }

    #[test]
    fn the_history_states_of_a_row_are_replaced_once_when_what_they_stand_for_is_apart() {
        // The entry replaces them. The check for a target below another one
        // replaces them again only on a row where some record can give one:
        // `h0` and `hw` can, since the parent of one holds that of the other.
        assert_eq!(replacements_of(&["hw"]), 1);
        assert_eq!(replacements_of(&["h0", "h1"]), 2);
        assert_eq!(replacements_of(&["h0", "a1"]), 1);
        assert_eq!(replacements_of(&["h0", "hw"]), 4);
    }

    #[test]
    fn the_effective_domains_of_rows_through_one_history_state_are_linear_in_the_rows() {
        // Every region's first state has a row on `back` into `hw`, whose
        // record holds one leaf of each region, so the selection takes the
        // effective domain of `n` rows over a record of `n` leaves. Each
        // domain reads the first and the last recorded leaf, not the whole
        // record, so twice the regions cost at most twice the work, and a
        // constant, where a copy of the record for each row is quadratic.
        let small = work_of_a_restore_from_inside(500, true);
        let large = work_of_a_restore_from_inside(1_000, true);
        println!("visits: {small} at 500 regions, {large} at 1,000");
        assert!(small >= 500, "{small} visits for 500 rows");
        assert!(
            large <= 2 * small + 4,
            "{large} at 1,000 against {small} at 500"
        );
    }
}
