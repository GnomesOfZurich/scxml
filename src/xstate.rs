//! XState v5 JSON import and export.
//!
//! This module converts between XState v5 machine configuration JSON and the
//! crate's canonical [`Statechart`](crate::model::statechart::Statechart) model.
//!
//! Requires the `xstate` feature flag.
//!
//! # The entries
//!
//! - [`parse_xstate`] and [`parse_xstate_value`] read leniently: they read
//!   what the table below maps, drop every key they do not keep (an unknown
//!   key, a key not read where it stands, `description`), and refuse a form
//!   the chart cannot hold or that XState and SCXML run apart.
//!   [`parse_xstate_with_warnings`] and [`parse_xstate_value_with_warnings`]
//!   read the same way and return each key dropped as a
//!   [`Warning::DroppedKey`](crate::Warning::DroppedKey), with its JSON
//!   Pointer, in the order of the document, then each target dropped as a
//!   [`Warning::RedundantTarget`](crate::Warning::RedundantTarget) (see
//!   below). [`parse_xstate_with`] reads as [`parse_xstate_with_warnings`]
//!   does under the byte bound and the depth limit of an `InputLimits`, and
//!   [`parse_xstate_value_with`] as [`parse_xstate_value_with_warnings`]
//!   does under its depth limit (a value has no bytes to bound).
//! - [`parse_xstate_untrusted`] is the entry for input from an untrusted
//!   source: it applies `InputLimits`, refuses every key the lenient
//!   readers drop and every form the two formats run apart, and runs the
//!   checks of `sanitize::check` on the result.
//! - [`to_xstate`] writes a chart as text and [`to_xstate_value`] as a
//!   `serde_json::Value`; both refuse the same charts with the same error.
//!
//! There is one refusal path: every refusal is a variant of
//! [`ScxmlError`](crate::ScxmlError), never a text, except for a text that
//! is not JSON or repeats a key in one object, and a machine serde_json
//! could not write (`XState`). A reader's refusal carries the JSON Pointer
//! (RFC 6901) of the input where it stands: `UnexpectedKey`, `MissingKey` and
//! `InvalidValue` that of their object or value, `XStateMismatch` as
//! `pointer: Some(..)`, with `state` and `transition` naming what the
//! reading would have built; a chart variant reused on import
//! (`DuplicateStateId`, `ChildrenNotAllowed`, `HistoryTargetOutsideParent`
//! and the others) names the state by its id in the chart. A writer's
//! refusal locates the place by `state` and `transition`, with
//! `pointer: None`. Each entry's rustdoc lists its refusals.
//!
//! # Mapping summary
//!
//! | XState | SCXML model |
//! |--------|-------------|
//! | `states: { name: { ... } }` | `Vec<State>` with `id` |
//! | `on: { "a.*": "#id" }`, `"*"` | `Transition { event: "a" / "*", targets }`; an exact key `a` is read as the descriptor `a`, which also matches `a.b` |
//! | `onDone` | a transition on `done.state.<id>` |
//! | `always` | `Transition { event: None }` |
//! | `after: { ms: target }` | `Transition { delay }` (ISO 8601); the lenient entries keep a delay name as written |
//! | `type: "final"` | `StateKind::Final` |
//! | `type: "parallel"` | `StateKind::Parallel` |
//! | `type: "history"`, or `history` on a node without states | `StateKind::History` |
//! | `target` of a history node | its default transition (eventless) |
//! | `guard` | `Transition.guard` |
//! | `entry` / `exit` | `on_entry` / `on_exit` |
//! | `initial: { target, actions }` | `initial` and `initial_actions` |
//! | `{ type: "scxml.<kind>", params }` | the SCXML action of that kind |
//! | `context` | `DataModel` |
//!
//! An `initial` object's actions run, in XState, on the default entry of
//! the state only, after its entry actions and before the child's (the
//! oracle's case `core/initial-object-form`), as SCXML runs the content of
//! `<initial>`. A history node without a `target` gets its parent's initial
//! as its default; under a state whose `initial` holds actions it is
//! refused (see below).
//!
//! Targets are written as `#id`, delays as whole milliseconds, and a state
//! of the chart's own keys at the top of a machine (see below) as one more
//! state. A machine read and written back is not the text it was read
//! from: an exact key `a` comes back as `a.*`, every target as `#id`, a
//! compound state gets its `initial`, an empty initial list of the chart is
//! filled in with its default entry, and a machine with keys of its own
//! comes back with the state the reading made of them.
//!
//! # The machine's own keys
//!
//! A machine with `entry`, `exit`, `on`, `always` or `after`, with
//! `type: "parallel"`, or with an `initial` object holding actions, is read
//! as a chart with one top-level state whose id is the machine's id
//! (`(machine)` when it has none), which holds those keys (parallel for
//! `type: "parallel"`, else compound, with the machine's initial), whose
//! children are the machine's states, and which is the chart's initial. The
//! chart then has no name. `#<machine id>` names that state; a bare target
//! of the machine's own transitions is refused, as XState refuses it, and
//! `.path` names a path below it. Such a machine is refused when a final
//! state lies at its top (or, for a parallel machine, in one of its
//! regions): XState finishes the machine when it enters one, and runs the
//! machine's `exit` then, where the chart's state only raises its
//! completion (the oracle's case `core/root-keys`, which also shows
//! XState running the machine's `exit` and `entry` for a transition of the
//! machine with `reenter: true`, as the chart does for its state).
//! `history`, a bare `target` and `onDone` on the machine are refused, and
//! so is a machine `type` other than compound and parallel.
//!
//! # The reserved form
//!
//! An SCXML action is written as `{ "type": "scxml.<kind>", "params": .. }`.
//! Each key of `params` is the SCXML attribute or child it carries; values
//! are strings unless said, and an absent key is the field's `None`, an
//! empty list or `false`:
//!
//! | Kind | `params` |
//! |------|----------|
//! | `scxml.raise` | `event` |
//! | `scxml.send` | `event` or `eventexpr`, with `namelist` (strings) and `params` (`{"name", "expr"}` or `{"name", "location"}` objects), or `content` (`{"expr"}` or `{"text"}`); `target` or `targetexpr`; `type` or `typeexpr`; `id` or `idlocation`; `delay` or `delayexpr` |
//! | `scxml.assign` | `location`; `expr` or `content` (the inline text) |
//! | `scxml.log` | `label`, `expr` |
//! | `scxml.cancel` | `sendid` or `sendidexpr` |
//! | `scxml.script` | `content` |
//! | `scxml.foreach` | `array`, `item`, `index`, `actions` (actions in this form) |
//! | `scxml.if` | `branches`: `{"cond", "actions"}` objects, the if's own first, then each elseif, then the else as the last without `cond` |
//! | `scxml.invoke` | `type` or `typeexpr`; `src` or `srcexpr`, or `content`; `id` or `idlocation`; `autoforward` (a boolean); `namelist` or `params`; `finalize` (actions), in a state's `entry` list only, after its actions |
//!
//! Every entry reads the form strictly: an unknown kind, a key the kind
//! does not have, both arms of a pair, a missing key and a value of the
//! wrong type are refused, and so is an if without a branch. XState runs a
//! reserved action as one action of that name, through an implementation;
//! it never runs the actions the form holds.
//!
//! # Bounds
//!
//! The readers refuse a state deeper than their depth limit
//! ([`crate::DEFAULT_MAX_DEPTH`] for [`parse_xstate`],
//! [`parse_xstate_with_warnings`], [`parse_xstate_value`] and
//! [`parse_xstate_value_with_warnings`], the `InputLimits` depth, up to
//! [`crate::Depth::CEILING`], for the lenient [`parse_xstate_with`] and
//! [`parse_xstate_value_with`] and the strict entry), an action nested
//! deeper than [`crate::MAX_ACTION_DEPTH`], and a text or value nested
//! deeper than twice the depth limit plus 172 levels of arrays and objects,
//! the deepest the exporter writes: 300 levels at the default depth of 64,
//! and 212 at the strict entry's default depth of 20. Both refusals come
//! before the machine is read, and nothing of the bridge recurses once per
//! level of its input but the reading and the writing of nested actions,
//! once per level of action nesting. The writers refuse a state deeper than
//! [`crate::DEFAULT_MAX_DEPTH`] ([`to_xstate`], [`to_xstate_value`]) or
//! than the depth limit they are given ([`to_xstate_with`],
//! [`to_xstate_value_with`], whose machines [`parse_xstate_with`] reads
//! back under an `InputLimits` of that depth whose byte bound admits the
//! text) and an action nested deeper
//! than [`crate::MAX_ACTION_DEPTH`] before anything else.
//!
//! # Where the two formats differ
//!
//! The readers refuse these machines, which XState runs, because the chart
//! would run them otherwise or cannot hold them:
//! - a shallow history default that is not a child of its parent, and any
//!   default outside the parent (`HistoryTargetOutsideParent`): SCXML
//!   requires a shallow history's default to name children of the parent,
//!   where XState enters any path below it;
//! - an exact event key that another key of the machine extends by a token,
//!   or that a wildcard key on a state active together with it can share
//!   events with, and on the strict entry a descriptor below a parallel
//!   state that can match an event one on it or above it matches
//!   (`XStateMismatch::MatchOrder`): as SCXML, the exact key would also take
//!   those events, and SCXML selects for each region where XState asks the
//!   parallel state only when no region selected;
//! - a wildcard key below a state with a delay that can take the delay's
//!   event `xstate.after.<delay>.<id>` (`XStateMismatch::WildcardBelowDelay`):
//!   XState hands that event to the child first, so the delay never fires,
//!   and SCXML raises no event for a delay;
//! - an event key with white space, an empty token or a misplaced `*`
//!   (`XStateMismatch::EventKey`), which no SCXML descriptor matches alike,
//!   and on the strict entry a key in the namespace of platform events
//!   (`XStateMismatch::PlatformEvent`);
//! - a completion transition of a parallel state or of a state in one,
//!   refused whatever the chart's shape and so wider than the difference it
//!   guards against: XState counts a final child of a parallel state as a
//!   complete region, which SCXML does not have; one that would also take
//!   the completion of a state whose id extends its own, which XState's
//!   exact key does not; and on the strict entry a final state in a
//!   parallel state (each `XStateMismatch::Completion`); and a `*` key on a
//!   state active together with a parallel state that has a final child
//!   (`XStateMismatch::Completion`): the chart raises that parallel state's
//!   completion when the final child is entered, XState when its other
//!   regions complete. Both formats raise a parallel state's completion
//!   when its last region completes, a parallel region included, and then
//!   that of each parallel ancestor that is then complete, innermost first;
//! - a transition whose domain in XState is a parallel state
//!   (`XStateMismatch::Domain`), one that stays inside its source without
//!   `reenter` in a way SCXML cannot express (`XStateMismatch::NoReenter`),
//!   targets XState does not enter as one configuration, two states in
//!   one compound state among them, on every entry
//!   (`XStateMismatch::TargetSet`), and a history default that names a
//!   history state (`XStateMismatch::HistoryDefault`); and on the strict
//!   entry targets one of which lies below another, which XState enters as
//!   one configuration when a parallel state is listed after the states
//!   below it, and which the Recommendation does not allow in one list
//!   (`XStateMismatch::TargetSet`); the lenient entries drop instead a
//!   parallel state listed after every target below it, the one such list
//!   XState enters as the configuration the rest names, with a
//!   `Warning::RedundantTarget`, and refuse every other such list. That
//!   leniency may be withdrawn in a later minor release, once the formats'
//!   maintainers have answered how such a list is meant to run;
//! - a history node without a `target` under a state whose `initial` holds
//!   actions (`XStateMismatch::HistoryDefault`): XState enters it, before a
//!   record exists, through the parent's initial with its actions, and the
//!   chart's default entry of a history state without a default runs no
//!   initial content; and a history node that enters directly a state whose
//!   `initial` holds actions, as a target of its default or as its parent's
//!   initial child (`XStateMismatch::HistoryDefault`): XState enters a
//!   history node's targets without their initial's actions, and SCXML
//!   enters them by default and runs them;
//! - on the strict entry, the three forms below that the lenient entries
//!   read, where XState departs from the Recommendation
//!   (`XStateMismatch::EventlessOrder`, `XStateMismatch::RegionInitial` and
//!   `XStateMismatch::RestoredInitial`);
//! - two `after` keys XState reads as one number of milliseconds
//!   (`XStateMismatch::DelayCollision`), a key XState may read as another
//!   number, and on the strict entry a delay name (`XStateMismatch::Delay`),
//!   since its check reads a delay as a duration;
//! - two states that the chart's ids would name alike (`DuplicateStateId`),
//!   a state key `__proto__` or one that starts with `#`, and on the strict
//!   entry an id XState reads as a wildcard or a history id that is a
//!   property name of `Object.prototype` (`XStateMismatch::UnusableId`);
//! - states under a final or history state (`ChildrenNotAllowed`), which
//!   XState builds and enters only through a target that names one by id;
//! - a machine `type` of `final` (`InvalidValue`), a machine with keys of
//!   its own that can finish, and on the strict entry `description`
//!   (`UnexpectedKey`).
//!
//! These the readers read, and the chart runs otherwise:
//! - XState stops selecting eventless transitions once a microstep returns
//!   the same snapshot, so a targetless or atomic self `always` whose guard
//!   stays true runs once per macrostep in XState where SCXML takes it again
//!   at once (the oracle's case `core/eventless-once-per-macrostep`);
//! - XState runs the actions of a microstep's eventless transitions in the
//!   order the active atomic states selected them, as Appendix D's
//!   pseudocode does. The chart runs them in document order (section
//!   3.13). A state node holds its `always` apart from its `states`, so the
//!   readers place every transition before the state's children
//!   ([`Transition::children_before`](crate::Transition::children_before)
//!   0), and the writers write no place. When a state's eventless
//!   transition is taken with one of a state below it, in a region of a
//!   parallel state, the chart therefore runs the outer transition's
//!   actions first, and XState those of the state that selected first. On
//!   an event the two never run together: XState asks a state's
//!   transitions only when no state below it selected one;
//! - a bare target that names no sibling of the source is read by the
//!   lenient entries as the id of a state of the chart, which XState does
//!   not do;
//! - a `*` key on a delayed state or above it whose delay's transitions all
//!   have guards, or in another region of a parallel state, can take the
//!   delay's event in XState; the exporter refuses such a chart
//!   (`XStateMismatch::WildcardTakesDelay`), and the lenient readers read
//!   it.
//!
//! These the lenient readers read and the writers write, where XState
//! departs from the Recommendation and the chart runs as the Recommendation
//! says; the strict entry refuses each form, which is wider than the runs
//! that differ, since it asks nothing of guards or of which configurations
//! are reached:
//! - XState selects eventless transitions over the active atomic states in
//!   the order they were entered, where SCXML selects in document order, so
//!   once one region of a parallel state has moved and another has not,
//!   XState runs the actions of eventless transitions in two regions in
//!   another order, and of two that conflict takes the other (the oracle's
//!   case `w3/eventless-order-parallel-regions`); the strict entry refuses a
//!   parallel state with eventless transitions in two regions that both
//!   have actions, or that both have targets with one leaving its region
//!   (`XStateMismatch::EventlessOrder`);
//! - XState runs the actions of a compound state's `initial` only for a
//!   state it enters as a target or as its parent's default, so a region of
//!   a parallel state that a transition enters beside a target in another
//!   region runs none, where SCXML enters the region by default and runs
//!   them; the strict entry refuses such a region of a parallel state that a
//!   transition can enter so (`XStateMismatch::RegionInitial`);
//! - for the same reason XState restores a shallow history's record without
//!   running the restored state's initial actions, where SCXML enters it by
//!   default and runs them; the strict entry refuses a shallow history state
//!   beside a compound state whose `initial` holds actions
//!   (`XStateMismatch::RestoredInitial`).
//!
//! XState takes an action or a guard as a string or as `{ type, params }`.
//! It skips an action that has no implementation (the oracle's case
//! `core/action-shape`), and stops the machine with an error when it
//! evaluates a guard that has none (`core/guard-shape`). An `after` key that
//! is not a number is a delay name, and a delay name with no implementation
//! fires at once, in the macrostep that entered its state
//! (`w1/unknown-delay-name-fires-at-once`); the lenient readers keep it as
//! the transition's delay, as written. A custom action's params are kept as
//! text, a string as written and any other value as its JSON text (params
//! that are not an object become one param named `params`; the strict entry
//! refuses them).

mod departures;
pub mod export;
pub mod import;
pub(crate) mod json;
pub(crate) mod types;

pub use export::{to_xstate, to_xstate_value, to_xstate_value_with, to_xstate_with};
pub use import::{
    parse_xstate, parse_xstate_untrusted, parse_xstate_value, parse_xstate_value_with,
    parse_xstate_value_with_warnings, parse_xstate_with, parse_xstate_with_warnings,
};
