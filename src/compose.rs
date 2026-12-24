//! Charts placed side by side as the regions of one parallel state.
//!
//! [`compose`] builds one chart from several: a top-level parallel state
//! with one compound region per chart. Each region takes its part's name,
//! and each state of the part becomes `<name>.<id>`. A protocol of
//! independent parts thus becomes one chart.
//!
//! ```rust
//! use scxml::compose::compose;
//! use scxml::{State, Statechart, Transition, resolve};
//!
//! let mut idle = State::atomic("idle");
//! idle.transitions.push(Transition::new("start", "done"));
//! let part = Statechart::new("idle", vec![idle, State::final_state("done")]);
//!
//! let both = compose("protocol", &[("buyer", &part), ("seller", &part)]).unwrap();
//! # #[cfg(feature = "validate")]
//! scxml::validate(&both).unwrap();
//! let ir = resolve(&both).unwrap();
//! assert!(ir.state_id("buyer.idle").is_some());
//! assert!(ir.state_id("seller.done").is_some());
//! ```

use std::collections::{BTreeSet, HashSet};

use compact_str::{CompactString, format_compact};

use crate::model::action::{nested_lists, state_action_lists};
use crate::model::{Action, ActionKind, DataModel, State, Statechart, ValueOrExpr};

/// Why [`compose`] refused its parts. A part is counted from 0 in the order
/// given.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ComposeError {
    /// No part was given: a parallel state needs a region.
    #[error("no chart to compose")]
    NoParts,
    /// Two states of the composed chart (the parallel state, a region or a
    /// prefixed state) would carry this id; the first repeat in document
    /// order is reported.
    #[error("the composed chart would hold the id {id:?} twice")]
    Collision {
        /// The id held twice.
        id: CompactString,
    },
    /// The part has a `<script>` of its own, run when its document is
    /// loaded, which no state of the composed chart can hold.
    #[error("part {part} has a chart script, which a region cannot hold")]
    Script {
        /// The part.
        part: usize,
    },
    /// Two data items of the composed chart would carry this id. Data ids
    /// are global to a document, and `compose` does not rename them, because
    /// the expressions that read them are opaque to the crate. The items are
    /// read part by part, each part in document order, and the second one
    /// is named.
    #[error("the composed chart would hold the data id {id:?} twice")]
    DataCollision {
        /// The id held twice.
        id: CompactString,
    },
    /// Two sends of the composed chart would carry this id, written as a
    /// value. Send ids are global to a document, and `compose` does not
    /// rename them, because the caller owns the `<cancel>` elements and
    /// expressions that name them. The sends are read part by part, each part
    /// in document order, and the second one is named.
    #[error("the composed chart would hold the send id {id:?} twice")]
    SendCollision {
        /// The id held twice.
        id: CompactString,
    },
    /// Two invokes of the composed chart would carry this id, written as a
    /// value. The reason and the order are those of
    /// [`SendCollision`](Self::SendCollision).
    #[error("the composed chart would hold the invoke id {id:?} twice")]
    InvokeCollision {
        /// The id held twice.
        id: CompactString,
    },
    /// The part's binding is not the first part's.
    #[error("part {part} binds its data otherwise than the first part")]
    Binding {
        /// The part.
        part: usize,
    },
    /// The part's data model language is not the first part's.
    #[error("part {part} names another data model language than the first part")]
    DatamodelLanguage {
        /// The part.
        part: usize,
    },
}

/// Builds a chart whose one top-level state is the parallel state `id`,
/// with one region per part, in the order given.
///
/// For a part `(name, chart)`:
///
/// - the region is a compound state `name` that holds the chart's top-level
///   states and enters the chart's initial list, or its first state when
///   the list is empty;
/// - every state id becomes `name.id`, in states, transition targets and
///   initial lists;
/// - a transition's event descriptor `done.state.<id>`, alone or followed
///   by `.` or `.*`, that matches the done event of a state of the chart
///   becomes `done.state.<name>.<id>` with the same ending;
/// - the chart's data model and extension attributes move to the region,
///   so its data binds as before under either binding.
///
/// Guard texts, action content and other event names are not rewritten: an
/// `In()` guard or a raised `done.state.<id>` keeps the name written. A
/// part's top-level final state completes its region instead of halting.
/// When every region completes, the parallel state raises
/// `done.state.<id>`; the composed chart halts only if the caller adds a
/// transition on that event to a top-level final state.
///
/// The result takes the first part's binding and data model language and
/// has no name or data model of its own. `compose` does not validate the
/// result; validate it as any other chart.
///
/// # Errors
///
/// [`ComposeError`] when `parts` is empty, a part has a chart script, a
/// part's binding or data model language differs from the first part's, or
/// two states, data items, sends or invokes would carry the same id, in
/// one part or across parts. Ids written as expressions are not checked.
pub fn compose(id: &str, parts: &[(&str, &Statechart)]) -> Result<Statechart, ComposeError> {
    let Some((_, first)) = parts.first() else {
        return Err(ComposeError::NoParts);
    };
    let mut seen: HashSet<CompactString> = HashSet::new();
    let mut note = |id: &CompactString| {
        if seen.insert(id.clone()) {
            Ok(())
        } else {
            Err(ComposeError::Collision { id: id.clone() })
        }
    };
    let id = CompactString::from(id);
    note(&id)?;
    let mut data: HashSet<&str> = HashSet::new();
    let mut sends: HashSet<&str> = HashSet::new();
    let mut invokes: HashSet<&str> = HashSet::new();
    let mut actions: Vec<std::slice::Iter<'_, Action>> = Vec::new();
    let mut regions = Vec::with_capacity(parts.len());
    for (at, (name, chart)) in parts.iter().enumerate() {
        if chart.script.is_some() {
            return Err(ComposeError::Script { part: at });
        }
        if chart.binding != first.binding {
            return Err(ComposeError::Binding { part: at });
        }
        if chart.datamodel_language != first.datamodel_language {
            return Err(ComposeError::DatamodelLanguage { part: at });
        }
        let models =
            std::iter::once(&chart.datamodel).chain(chart.iter_all_states().map(|s| &s.datamodel));
        for item in models.flat_map(|m: &DataModel| m.items.iter()) {
            if !data.insert(item.id.as_str()) {
                return Err(ComposeError::DataCollision {
                    id: item.id.clone(),
                });
            }
        }
        for state in chart.iter_all_states() {
            note_sends(state, &mut sends, &mut actions)?;
            for invoke in &state.invokes {
                if let Some(ValueOrExpr::Value(id)) = &invoke.id
                    && !invokes.insert(id.as_str())
                {
                    return Err(ComposeError::InvokeCollision { id: id.clone() });
                }
            }
        }
        let region = region(name, chart);
        note(&region.id)?;
        let mut stack: Vec<&State> = region.children.iter().rev().collect();
        while let Some(state) = stack.pop() {
            note(&state.id)?;
            stack.extend(state.children.iter().rev());
        }
        regions.push(region);
    }
    let mut composed = Statechart::new(id.clone(), vec![State::parallel(id, regions)]);
    composed.binding = first.binding;
    composed.datamodel_language = first.datamodel_language.clone();
    Ok(composed)
}

/// Notes in `sends` the id of each send of `state` written as a value, in
/// document order, and refuses the first one already noted. The walk keeps
/// its own stack of action lists, `stack`, and leaves it empty, so a deep
/// tree of actions costs no call depth.
fn note_sends<'a>(
    state: &'a State,
    sends: &mut HashSet<&'a str>,
    stack: &mut Vec<std::slice::Iter<'a, Action>>,
) -> Result<(), ComposeError> {
    for list in state_action_lists(state) {
        stack.push(list.iter());
        while let Some(iter) = stack.last_mut() {
            let Some(action) = iter.next() else {
                stack.pop();
                continue;
            };
            if let ActionKind::Send {
                id: Some(ValueOrExpr::Value(id)),
                ..
            } = &action.kind
                && !sends.insert(id.as_str())
            {
                stack.clear();
                return Err(ComposeError::SendCollision { id: id.clone() });
            }
            // Reversed once pushed, so the lists are walked in order.
            let at = stack.len();
            stack.extend(nested_lists(action).map(<[Action]>::iter));
            stack[at..].reverse();
        }
    }
    Ok(())
}

/// The region of the part `name`: the chart's states, prefixed, in a
/// compound state named `name` that holds the chart's data model and
/// extension attributes.
fn region(name: &str, chart: &Statechart) -> State {
    let prefixed = |id: &str| format_compact!("{name}.{id}");
    let own: BTreeSet<&str> = chart.iter_all_states().map(|s| s.id.as_str()).collect();
    let mut children = chart.states.clone();
    let mut stack: Vec<&mut State> = children.iter_mut().collect();
    while let Some(state) = stack.pop() {
        state.id = prefixed(&state.id);
        for target in &mut state.initial {
            *target = prefixed(target);
        }
        for transition in &mut state.transitions {
            for target in &mut transition.targets {
                *target = prefixed(target);
            }
            if let Some(event) = transition
                .event
                .as_deref()
                .and_then(|e| done_events(e, &own, name))
            {
                transition.event = Some(event);
            }
        }
        stack.extend(state.children.iter_mut());
    }
    let mut region = State::compound(name, "", children);
    region.initial = chart.initial.iter().map(|i| prefixed(i)).collect();
    region.datamodel = chart.datamodel.clone();
    region.extensions = chart.extensions.clone();
    region
}

/// The event attribute `event` with each token `done.state.<id>` that
/// matches the done event of a state of `own` renamed to
/// `done.state.<name>.<id>`. A token may end in `.*` or `.`, as
/// `EventDescriptor::parse` reads it, and keeps that ending. Returns `None`
/// when no token matches, so the attribute stays as written. Tokens are
/// split on XML white space and joined by one space, which the descriptors
/// read alike.
fn done_events(event: &str, own: &BTreeSet<&str>, name: &str) -> Option<CompactString> {
    let mut out = CompactString::default();
    let mut changed = false;
    for (i, token) in event
        .split([' ', '\t', '\n', '\r'])
        .filter(|t| !t.is_empty())
        .enumerate()
    {
        if i > 0 {
            out.push(' ');
        }
        let (body, wild) = token
            .strip_suffix(".*")
            .map(|body| (body, ".*"))
            .or_else(|| token.strip_suffix('.').map(|body| (body, ".")))
            .unwrap_or((token, ""));
        match body.strip_prefix("done.state.") {
            Some(state) if matches_own(state, own) => {
                changed = true;
                out.push_str("done.state.");
                out.push_str(name);
                out.push('.');
                out.push_str(state);
                out.push_str(wild);
            }
            _ => out.push_str(token),
        }
    }
    changed.then_some(out)
}

/// Whether the descriptor `done.state.<state>` matches the done event of a
/// state of `own`: one whose id is `state` or continues it after a `.`.
/// The ids that continue it stand together in the order of `own`, so each
/// question is one look-up.
fn matches_own(state: &str, own: &BTreeSet<&str>) -> bool {
    let dotted = format_compact!("{state}.");
    own.contains(state)
        || own
            .range(dotted.as_str()..)
            .next()
            .is_some_and(|id| id.starts_with(dotted.as_str()))
}
