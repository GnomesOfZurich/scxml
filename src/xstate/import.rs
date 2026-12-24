//! Convert XState v5 machine JSON into a [`Statechart`].
//!
//! What the readers read, what they refuse and how a machine maps onto a
//! chart is told in the documentation of [`crate::xstate`]; this module
//! holds the readers.
//!
//! The text is read into a tree of the bridge's own, which keeps the order
//! of every object's keys, refuses a key repeated in one object and keeps
//! its nesting in a stack of its own. Every pass over the tree keeps its own
//! stack too: none calls itself once per level of the input. Only the
//! reading of nested actions recurses, once per level of action nesting,
//! after the walk that bounds that nesting has passed.

use std::collections::{HashMap, HashSet};

use compact_str::CompactString;

use crate::error::{
    Field, Limit, Result, ScxmlError, TextFault, Warning, XStateGap, serde_message,
};
use crate::model::action::{Action, ActionKind, ElseIf, MAX_ACTION_DEPTH, SendMessage};
use crate::model::datamodel::{DataItem, DataModel, DataValue};
use crate::model::state::{HistoryKind, State, StateKind};
use crate::model::statechart::Statechart;
use crate::model::transition::{Transition, TransitionType};
use crate::model::{Content, Invoke, InvokeData, InvokeSource, Param, ParamValue, ValueOrExpr};
use crate::parse::sanitize::{Events, InputLimits, check_input_bytes, check_with};
use crate::validate::IdRule;

use super::export::step;
use super::json::{Json, Object};

/// Parse an XState v5 machine JSON string into a [`Statechart`].
///
/// The reading is lenient: it reads what the documentation of
/// [`crate::xstate`] says a machine maps to, drops every key it does not
/// keep (an unknown key, a key it does not read where it stands,
/// `description`), and refuses a form the chart cannot hold or that XState
/// and SCXML run apart. [`parse_xstate_with_warnings`] reads as this
/// function does and returns the keys it dropped.
///
/// A parallel state that a transition or a history default lists after
/// every target below it is dropped: XState enters the targets below it as
/// one configuration, and entering them enters the parallel state. The
/// chart's list is then one in which no state is an ancestor of another, as
/// the Recommendation requires; the strict entry refuses such a list, and every
/// entry refuses any other list with a state and a state below it. This
/// leniency may be withdrawn in a later minor release, once the formats'
/// maintainers have answered how such a list is meant to run.
///
/// The text's nesting of arrays and objects is bounded by twice the depth
/// limit plus 172, the deepest the exporter writes (see [`crate::xstate`]):
/// 300 levels at [`crate::DEFAULT_MAX_DEPTH`], within which every text
/// [`crate::xstate::to_xstate`] writes stays; a state deeper than
/// [`crate::DEFAULT_MAX_DEPTH`] (a top-level state is at depth 0) and an
/// action nested deeper than [`crate::MAX_ACTION_DEPTH`] are refused before
/// the machine is read.
///
/// When serde_json is built with its `arbitrary_precision` feature, which
/// any crate of a build can turn on, it hands a number over as an object
/// with the one key `$serde_json::private::Number`. The readers read that
/// object as the number, so a hand-written object with that one key and a
/// number's text is then read as a number as well, as serde_json's own
/// value reads it.
///
/// ```rust
/// use scxml::xstate::parse_xstate;
///
/// let json = r#"{
///   "id": "traffic",
///   "initial": "green",
///   "states": {
///     "green":  { "on": { "TIMER": "yellow" } },
///     "yellow": { "on": { "TIMER": "red" } },
///     "red":    { "on": { "TIMER": "green" } }
///   }
/// }"#;
///
/// let chart = parse_xstate(json).unwrap();
/// assert_eq!(chart.initial, ["green"]);
/// assert_eq!(chart.states.len(), 3);
/// ```
///
/// # Refusals
///
/// In this order: the nesting of the text, its reading as JSON, the depth of
/// its states and the nesting of its actions (one walk), then the reading of
/// the machine. Every refusal of the reading carries the JSON Pointer of the
/// input where it stands (`XStateMismatch` as `pointer: Some(..)`), but a
/// chart variant reused on import, which names the state by its id in the
/// chart.
///
/// - `XState`: a text that is not JSON, or that repeats a key in one object.
/// - `LimitExceeded::JsonNesting`: arrays and objects nested past the bound.
/// - `DepthLimitExceeded`: a state nested deeper than the depth limit.
/// - `LimitExceeded::ActionNesting`: actions nested past the action bound.
/// - `InvalidValue`: a value its key does not take: a machine or a state that is not an object, an unknown `type` or `history`, a machine `type` other than compound and parallel, a transition, target, guard, action, `initial` or `params` of the wrong JSON type, a history default with no target, a reserved action of an unknown kind or with a value of the wrong type, an invocation outside a state's entry list, and an action after an invocation in an entry list.
/// - `UnexpectedKey`: `history`, a bare `target` and `onDone` on the machine, the first key of the machine's own beside a final state at its top (or in a region of a parallel machine), with which XState finishes the machine where the chart does not, and a key a reserved action does not have or that repeats the other arm of a pair.
/// - `MissingKey`: a machine without `initial`, an action or guard object without `type`, an `initial` object without `target`, a reserved action without a key it needs, or without the `params` that would hold it, and a branch of an if without `cond` that is not the last.
/// - `DuplicateStateId`: two nodes with one XState id, or two states with one id in the chart.
/// - `ChildrenNotAllowed`: states under a final or history state, or under one whose `type` is `atomic`.
/// - `CompoundNoInitial`: a state whose `type` is `compound` without child states.
/// - `UnknownTarget`: a target written with `#` or `.` that names no state, the machine itself, or, as a bare name read as a chart id, more than one state. A bare name that is no state's is kept, for [`crate::validate()`] to refuse; the strict entry refuses it.
/// - `HistoryTargetOutsideParent`: a history default outside the history state's parent, or not a child of it for a shallow history.
/// - `XStateMismatch::MachineId`: a node whose id is the machine's id.
/// - `XStateMismatch::UnusableId`: a state key `__proto__` or one that starts with `#`.
/// - `XStateMismatch::EventKey`: an event key that is empty, holds white space, has an empty token or a misplaced `*`.
/// - `XStateMismatch::MatchOrder`: an exact event key that another key of the machine extends, or that can be active together with a wildcard key matching what it takes as SCXML.
/// - `XStateMismatch::WildcardBelowDelay`: a wildcard key below a state with a delay, whose event it can take.
/// - `XStateMismatch::Delay`: an `after` key that is neither whole milliseconds XState holds exactly nor a delay name.
/// - `XStateMismatch::DelayCollision`: two `after` keys of one state that are one number of milliseconds.
/// - `XStateMismatch::Completion`: a completion transition of a parallel state or of a state in one, one that also takes the completion of another state, or that the chart id cannot name, and a `*` key active together with a parallel state that has a final child.
/// - `XStateMismatch::HistoryDefault`: a history default that names a history state, a history state without a target under a compound state whose `initial` holds actions, and a history state that enters directly a compound state whose `initial` holds actions.
/// - `XStateMismatch::TargetSet`: targets XState does not enter as one configuration, two states in one compound state included, and a state with a state below it but for a parallel state listed after every target below it, which is dropped; a list the Recommendation does not allow either way.
/// - `XStateMismatch::NoReenter`: a transition that stays inside its source without `reenter`, which SCXML cannot express.
/// - `XStateMismatch::Domain`: a transition whose domain in XState is a parallel state.
pub fn parse_xstate(json: &str) -> Result<Statechart> {
    parse_xstate_with_warnings(json).map(|(chart, _)| chart)
}

/// Parse an XState v5 machine JSON string as [`parse_xstate`] does, and
/// return the keys the reading dropped as [`Warning::DroppedKey`], in the
/// order of the document, then the targets it dropped as
/// [`Warning::RedundantTarget`], in the order read.
///
/// There is at most one warning for each key of the input, and one for
/// each target dropped.
///
/// # Refusals
///
/// The refusals of [`parse_xstate`].
pub fn parse_xstate_with_warnings(json: &str) -> Result<(Statechart, Vec<Warning>)> {
    let limit = crate::DEFAULT_MAX_DEPTH;
    let tree = read_text(json, limit)?;
    convert(&tree, Mode::Lenient, limit)
}

/// Parse an XState v5 machine JSON string as [`parse_xstate_with_warnings`]
/// does, under the byte bound and the depth limit of `limits`, and return
/// the keys the reading dropped.
///
/// A text longer than [`InputLimits::max_input_bytes`] is refused before it
/// is read, as [`ScxmlError::LimitExceeded`] of [`Limit::InputBytes`]. The
/// depth limit is [`InputLimits::max_depth`], which may lie anywhere up to
/// [`crate::Depth::CEILING`], in place of [`crate::DEFAULT_MAX_DEPTH`]: a
/// state deeper than it is `DepthLimitExceeded`, and the text's nesting is
/// bounded by twice it plus 172. The reading is the lenient one of
/// [`parse_xstate`]; the other bounds of `limits`, the counts and the length
/// of a text, are applied to the chart by
/// [`check`](crate::parse::sanitize::check) and
/// [`check_draft`](crate::parse::sanitize::check_draft).
/// [`parse_xstate_untrusted`] is the strict reading under every bound.
///
/// ```rust
/// use scxml::sanitize::InputLimits;
/// use scxml::xstate::{parse_xstate_with, parse_xstate_with_warnings};
/// use scxml::{Depth, ScxmlError, stats};
///
/// // A chain of 81 states, the innermost at depth 80.
/// let levels = 81;
/// let mut json = String::from(r#"{"id":"m","initial":"s0","states":{"s0":{"#);
/// for level in 1..levels {
///     json.push_str(&format!(r#""initial":"s{level}","states":{{"s{level}":{{"#));
/// }
/// json.push_str(&"}}".repeat(levels - 1));
/// json.push_str("}}}");
///
/// assert!(matches!(
///     parse_xstate_with_warnings(&json),
///     Err(ScxmlError::DepthLimitExceeded { limit: 64, .. })
/// ));
/// let deep = InputLimits::default().with_max_depth(Depth::new(100).unwrap());
/// let (chart, warnings) = parse_xstate_with(&json, &deep).unwrap();
/// assert_eq!(stats(&chart).max_depth, 80);
/// assert!(warnings.is_empty());
/// ```
///
/// # Refusals
///
/// `LimitExceeded::InputBytes`, then the refusals of [`parse_xstate`] with
/// the depth limit of `limits`.
pub fn parse_xstate_with(json: &str, limits: &InputLimits) -> Result<(Statechart, Vec<Warning>)> {
    check_input_bytes(json.len(), limits)?;
    let limit = limits.max_depth().get();
    let tree = read_text(json, limit)?;
    convert(&tree, Mode::Lenient, limit)
}

/// Parse an XState v5 machine from a [`serde_json::Value`].
///
/// Reads as [`parse_xstate`] does, in the order the value gives: a
/// `serde_json::Value` built without serde_json's `preserve_order` feature
/// holds the keys of an object in sorted order, so the events of `on` and
/// the child states are read in that order. The value is taken apart with a
/// stack of its own, and its whole nesting is checked against the bound of
/// [`parse_xstate`] (300 levels) before it is read,
/// so a value nested past the bound is refused, and dropped, without
/// recursion. [`parse_xstate_value_with_warnings`] returns the keys the
/// reading drops.
///
/// # Refusals
///
/// The refusals of [`parse_xstate`] but `XState`, which no value gives.
pub fn parse_xstate_value(value: serde_json::Value) -> Result<Statechart> {
    parse_xstate_value_with_warnings(value).map(|(chart, _)| chart)
}

/// Parse an XState v5 machine from a [`serde_json::Value`] as
/// [`parse_xstate_value`] does, and return the keys the reading dropped as
/// [`Warning::DroppedKey`], in the order of the value, then the targets it
/// dropped as [`Warning::RedundantTarget`].
///
/// # Refusals
///
/// The refusals of [`parse_xstate_value`].
pub fn parse_xstate_value_with_warnings(
    value: serde_json::Value,
) -> Result<(Statechart, Vec<Warning>)> {
    read_value(value, crate::DEFAULT_MAX_DEPTH)
}

/// Parse an XState v5 machine from a [`serde_json::Value`] as
/// [`parse_xstate_value_with_warnings`] does, under the depth limit of
/// `limits`, and return the keys and the targets the reading dropped.
///
/// The depth limit is [`InputLimits::max_depth`], which may lie anywhere up
/// to [`crate::Depth::CEILING`], in place of [`crate::DEFAULT_MAX_DEPTH`]: a
/// state deeper than it is `DepthLimitExceeded`, and the value's nesting is
/// bounded by twice it plus 172. The byte bound of `limits`
/// ([`InputLimits::max_input_bytes`]) does not apply: the value is already
/// parsed, and its size was the caller's to bound when it was. The reading
/// is the lenient one of [`parse_xstate`]; the other bounds of `limits`, the
/// counts and the length of a text, are applied to the chart by
/// [`check`](crate::parse::sanitize::check) and
/// [`check_draft`](crate::parse::sanitize::check_draft).
/// [`parse_xstate_with`] is the text form.
///
/// ```rust
/// use scxml::sanitize::InputLimits;
/// use scxml::xstate::{parse_xstate_value_with, parse_xstate_value_with_warnings};
/// use scxml::{Depth, ScxmlError, stats};
///
/// // A chain of 81 states, the innermost at depth 80.
/// let mut machine = serde_json::json!({ "id": "s80" });
/// for level in (0..80).rev() {
///     let child = format!("s{}", level + 1);
///     machine = serde_json::json!({ "initial": child.clone(), "states": { child: machine } });
/// }
/// let machine = serde_json::json!({ "id": "m", "initial": "s0", "states": { "s0": machine } });
///
/// assert!(matches!(
///     parse_xstate_value_with_warnings(machine.clone()),
///     Err(ScxmlError::DepthLimitExceeded { limit: 64, .. })
/// ));
/// let deep = InputLimits::default().with_max_depth(Depth::new(100).unwrap());
/// let (chart, warnings) = parse_xstate_value_with(machine, &deep).unwrap();
/// assert_eq!(stats(&chart).max_depth, 80);
/// assert!(warnings.is_empty());
/// ```
///
/// # Refusals
///
/// The refusals of [`parse_xstate_value`] with the depth limit of `limits`.
pub fn parse_xstate_value_with(
    value: serde_json::Value,
    limits: &InputLimits,
) -> Result<(Statechart, Vec<Warning>)> {
    read_value(value, limits.max_depth().get())
}

/// Read a machine from a value leniently under the depth limit `limit`.
fn read_value(value: serde_json::Value, limit: usize) -> Result<(Statechart, Vec<Warning>)> {
    // The value is taken apart whole before its nesting is weighed, so that
    // no part of it is dropped by serde_json's recursive drop; then its
    // nesting is refused first, as the text readers' scan refuses it.
    let (tree, deepest) = Json::from_value(value);
    let bound = json_nesting_bound(limit);
    if deepest > bound {
        return Err(too_deep(bound));
    }
    check_nesting(&tree, limit)?;
    convert(&tree, Mode::Lenient, limit)
}

/// Parse and check XState v5 machine JSON from an untrusted source with
/// input limits.
///
/// ```rust
/// use scxml::parse::sanitize::InputLimits;
/// use scxml::xstate::parse_xstate_untrusted;
///
/// let json = r#"{
///   "id": "light",
///   "initial": "green",
///   "states": {
///     "green": { "on": { "TIMER": "red" } },
///     "red":   { "on": { "TIMER": "green" } }
///   }
/// }"#;
/// let chart = parse_xstate_untrusted(json, &InputLimits::default()).unwrap();
/// assert_eq!(chart.initial, ["green"]);
/// ```
///
/// Reads what [`parse_xstate`] reads, the same way, and refuses every key
/// the lenient reading drops and every form the two formats run apart. It
/// gives no warnings: what the lenient reading drops, it refuses. Checks, in
/// this order:
/// 1. the input size against `max_input_bytes`;
/// 2. the nesting of the JSON text against twice the depth limit plus 172,
///    the depth limit being `max_depth`, at most [`crate::Depth::CEILING`]
///    (212 levels at the default limits, whose depth is 20, and 428 at the
///    ceiling);
/// 3. the reading of the text as JSON;
/// 4. the depth of the states against the depth limit and the nesting of the
///    actions against [`crate::MAX_ACTION_DEPTH`], in one walk;
/// 5. every limit, in one pass over the JSON that copies nothing, before
///    the machine is read: the number of states against `max_states`; the
///    transitions (each item under `on`, `after`, `onDone` and `always`, and
///    a history state's default), the transitions effective on every state
///    (its own and its ancestors') and their targets, a history state
///    without a default counting one target per region of a parallel parent,
///    against `max_transitions`; the actions, counted through the branches
///    of an if, the body of a foreach and the `finalize` of an invocation,
///    and those of the effective transitions, against `max_actions`; and a
///    text longer than the limit: 256 bytes for the machine id, a state key
///    or id, an `initial`, an `on` or `after` key, a guard or action name, a
///    param or context key, and 4096 bytes for a string value of a param of
///    a custom action or of `context`. Every later pass is bounded by these
///    limits;
/// 6. the strict reading: what [`parse_xstate`] refuses, every key it would
///    drop (an unknown key, `description` anywhere, a key not read where it
///    stands, a node `id` that is not a string), and a form XState runs
///    otherwise than the chart would: a state key or id XState reads as a
///    wildcard, a history id that is a property name of `Object.prototype`
///    (or the key that becomes such an id in the chart), a final state in a
///    parallel state, a history state directly under the machine, a compound
///    state without `initial`, the empty state key, an empty `initial`, a
///    delay name, a null `target` or `actions`, a string inside an `after`
///    array, `params` of a custom action that are not an object of strings
///    with an entry, a key in a namespace of platform events, and a
///    transition into a history state that can restore its own source
///    without `reenter: true`;
/// 7. a descriptor below a parallel state that can match an event a
///    descriptor on the parallel state or an ancestor matches, refused as
///    [`crate::xstate::to_xstate`] refuses it;
/// 8. the checks of [`check`](crate::parse::sanitize::check) on the converted
///    chart: the limits, validation, identifiers and text, with an event
///    read as one identifier and not as a list of descriptors, and without
///    validation's NCName rule. A state key is a JavaScript property name,
///    such as `0` or `10`, which the entry keeps as the state's id, as
///    [`parse_xstate`] does; `validate` and `to_xml` refuse such an id. The
///    identifier check allows only ASCII letters, digits, `_`, `-`, `.` and
///    `:` in an event name, so the key `*` is refused there, and with it
///    every `*` transition; a wildcard key `a.*` is read as the descriptor
///    `a` and passes.
///
/// # Refusals
///
/// The refusals of [`parse_xstate`] up to the strict reading, those listed
/// here, and then [`check`](crate::parse::sanitize::check)'s own.
///
/// - `LimitExceeded::InputBytes`: an input longer than `max_input_bytes`.
/// - `LimitExceeded::States`: more states than `max_states`.
/// - `LimitExceeded::Transitions`: more transitions than `max_transitions`.
/// - `LimitExceeded::EffectiveTransitions`: more effective transitions than `max_transitions`.
/// - `LimitExceeded::Actions`: more actions than `max_actions`.
/// - `LimitExceeded::InheritedActions`: more inherited actions than `max_actions`.
/// - `LimitExceeded::InheritedTargets`: more inherited targets than `max_transitions`.
/// - `UnsafeIdentifier`: an identifier longer than 256 bytes, a chart id made of the keys of a path included.
/// - `UnsafeText`: a free text longer than 4096 bytes.
/// - `UnexpectedKey`: an unknown key, `description`, a key not read where it stands, and the empty state key.
/// - `InvalidValue`: a node `id` that is not a string, a null `target` or `actions`, a string inside an `after` array, an empty `initial`, and `params` of a custom action the chart cannot hold.
/// - `MissingKey`: a compound state without `initial`.
/// - `InitialNotAllowed`: an `initial` on a state that is not compound.
/// - `HistoryHasActions`: `entry` or `exit` on a history state.
/// - `OrphanHistory`: a history state directly under the machine.
/// - `UnknownInitial`: an `initial` that names no child.
/// - `InvalidInitial`: a machine `initial` that names no top-level state.
/// - `XStateMismatch::UnusableId`: a node id or key XState reads as a wildcard, and a history id that is a property name of `Object.prototype`.
/// - `XStateMismatch::Completion`: a final state in a parallel state.
/// - `XStateMismatch::Delay`: a delay name.
/// - `XStateMismatch::PlatformEvent`: an event key whose first token is `xstate`, `done` or `error`, other than XState's completion event of a node.
/// - `XStateMismatch::NoReenter`: a transition into a history state that can restore its source, without `reenter: true`.
/// - `XStateMismatch::MatchOrder`: a descriptor below a parallel state that can match an event one on it or above it matches.
/// - `XStateMismatch::TargetSet`: targets XState does not enter as one configuration, two in one compound state or a state and a state below it in either order, which the Recommendation does not allow in one list.
/// - `XStateMismatch::EventlessOrder`: a parallel state with eventless transitions in two regions that both have actions, or that both have targets with one leaving its region, which XState can select in another order.
/// - `XStateMismatch::RegionInitial`: a compound state in a region of a parallel state whose `initial` holds actions, which a transition can enter through a target in another region.
/// - `XStateMismatch::RestoredInitial`: a shallow history state beside a compound state whose `initial` holds actions.
pub fn parse_xstate_untrusted(json: &str, limits: &InputLimits) -> Result<Statechart> {
    if json.len() > limits.max_input_bytes() {
        return Err(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit: limits.max_input_bytes(),
            actual: json.len(),
        });
    }
    let limit = limits.max_depth().get();
    let tree = read_text(json, limit)?;
    limits_first(&tree, limits)?;
    let (chart, _) = convert(&tree, Mode::Strict, limit)?;
    check_with(&chart, limits, Events::Identifier, IdRule::Key)?;
    Ok(chart)
}

// ── Reading the JSON ───────────────────────────────────────────────────

/// The deepest nesting of arrays and objects in the JSON of a machine whose
/// states nest `depth` levels below the top level (a top-level state is at
/// depth 0), with actions nested to [`crate::MAX_ACTION_DEPTH`] in the
/// deepest form the exporter writes: `2 * depth + 172`.
///
/// A state at depth `d` is an object at nesting `3 + 2d` (the machine, its
/// `states`, and an object and a `states` for each level). Its deepest
/// top-level action is five levels below it: `on`, the array of a key, a
/// transition, its `actions` and the action; an invocation's `finalize`
/// reaches as deep (`entry`, the invocation, its `params`, `finalize` and
/// the action). Each of the [`crate::MAX_ACTION_DEPTH`] levels below a
/// top-level action adds five by the deepest way: an if's `params`,
/// `branches`, a branch, its `actions` and the inner action (a foreach's
/// body takes three). The deepest action holds four more: an if's `params`,
/// `branches`, a branch and its empty `actions` (a send's `params`, its
/// array and a param take three). So `3 + 2d + 5 + 5 * 32 + 4`: 212 at the
/// depth of `InputLimits::default()`, 300 at [`crate::DEFAULT_MAX_DEPTH`]
/// and 428 at [`crate::Depth::CEILING`]. `context` lies at nesting 2, so its
/// values have the rest of the bound as room; the params of a custom action
/// are strings.
pub(crate) fn json_nesting_bound(depth: usize) -> usize {
    depth
        .saturating_mul(2)
        .saturating_add(3 + 5 + 5 * MAX_ACTION_DEPTH + 4)
}

fn too_deep(bound: usize) -> ScxmlError {
    ScxmlError::LimitExceeded {
        what: Limit::JsonNesting,
        limit: bound,
        actual: bound + 1,
    }
}

/// Read `json` into the tree: its nesting checked against
/// [`json_nesting_bound`] for `limit` by a counter before it is read, then
/// read, then the depth of its states and the nesting of its actions.
fn read_text(json: &str, limit: usize) -> Result<Json> {
    let bound = json_nesting_bound(limit);
    if super::json::nesting_past(json, bound).is_some() {
        return Err(too_deep(bound));
    }
    let tree = super::json::read(json).map_err(|e| ScxmlError::XState(serde_message(&e)))?;
    check_nesting(&tree, limit)?;
    Ok(tree)
}

/// Whether the machine object holds keys of its own that the reading
/// carries through a state of their own: `entry`, `exit`, `on`, `after` or
/// `always` that hold something, `type: "parallel"`, or an `initial` object
/// with actions.
fn own_keys(machine: &Object) -> bool {
    machine.iter().any(|(key, _)| own_key(machine, key))
}

/// Whether `key` of the machine object is one of its own keys that the
/// reading carries through a state of their own (see [`own_keys`]).
fn own_key(machine: &Object, key: &str) -> bool {
    match key {
        "entry" | "exit" | "on" | "after" => present(machine, key).is_some_and(|v| !v.is_empty()),
        "always" => truthy(machine, key).is_some_and(|v| !v.is_empty()),
        "type" => matches!(present(machine, key), Some(Json::String(t)) if t == "parallel"),
        "initial" => matches!(
            present(machine, key),
            Some(Json::Object(initial)) if present(initial, "actions").is_some_and(|a| !a.is_empty())
        ),
        _ => false,
    }
}

/// Refuse a tree whose arrays and objects nest deeper than
/// [`json_nesting_bound`] for `limit`, whose states nest deeper than
/// `limit`, or whose actions nest deeper than [`crate::MAX_ACTION_DEPTH`].
/// The walk keeps its own stack.
///
/// The states of a machine with keys of its own are a level deeper in the
/// chart, below the state the reading makes of those keys. An action list
/// is the value of `entry` or `exit` of a node or the machine, of `actions`
/// of a transition or an `initial` object, and, in the reserved form, of
/// `actions` of a branch of an if and of a foreach, a level below the action
/// that holds it, and of `finalize` of an invocation, at the level of the
/// invocation (the chart holds those as top-level actions).
fn check_nesting(tree: &Json, limit: usize) -> Result<()> {
    #[derive(Clone, Copy)]
    enum Role {
        /// The machine (`None`) or a state node at its depth.
        Node(Option<usize>),
        /// A `states` object, whose entries are nodes at this depth.
        States(usize),
        /// The value of `on` or `after`: keys whose values are transitions.
        Keys,
        /// The value of a key, of `always` or of `onDone`.
        Transitions,
        /// A transition, or an `initial` object.
        Transition,
        /// A list of actions at this level, or one action.
        Actions(usize),
        Action(usize),
        /// The `params` of a reserved action at this level.
        Params(usize),
        Branches(usize),
        Branch(usize),
        Data,
    }
    let bound = json_nesting_bound(limit);
    let top = match tree {
        Json::Object(machine) if own_keys(machine) => 1,
        _ => 0,
    };
    let mut stack: Vec<(&Json, usize, Role)> = vec![(tree, 1, Role::Node(None))];
    while let Some((value, depth, role)) = stack.pop() {
        if matches!(value, Json::Array(_) | Json::Object(_)) && depth > bound {
            return Err(too_deep(bound));
        }
        let role = match (role, value) {
            (Role::Actions(level), Json::Object(_) | Json::String(_)) => Role::Action(level),
            (Role::Transitions, Json::Object(_)) => Role::Transition,
            (role, _) => role,
        };
        if let Role::Action(level) = role
            && level > MAX_ACTION_DEPTH
        {
            return Err(ScxmlError::LimitExceeded {
                what: Limit::ActionNesting,
                limit: MAX_ACTION_DEPTH,
                actual: MAX_ACTION_DEPTH + 1,
            });
        }
        match value {
            Json::Array(items) => {
                let inner = match role {
                    Role::Actions(level) => Role::Action(level),
                    Role::Transitions => Role::Transitions,
                    Role::Branches(level) => Role::Branch(level),
                    _ => Role::Data,
                };
                stack.extend(items.iter().map(|v| (v, depth + 1, inner)));
            }
            Json::Object(entries) => {
                let reserved = matches!(
                    (role, get(entries, "type")),
                    (Role::Action(_), Some(Json::String(t))) if t.starts_with("scxml.")
                );
                for (key, v) in entries {
                    let inner = match role {
                        Role::Node(at) => match key.as_str() {
                            "states" => Role::States(at.map_or(top, |d| d + 1)),
                            "on" | "after" => Role::Keys,
                            "always" | "onDone" => Role::Transitions,
                            "entry" | "exit" => Role::Actions(0),
                            "initial" => Role::Transition,
                            _ => Role::Data,
                        },
                        Role::States(d) => {
                            if d > limit {
                                return Err(ScxmlError::DepthLimitExceeded {
                                    state: key.clone(),
                                    limit,
                                });
                            }
                            Role::Node(Some(d))
                        }
                        Role::Keys => Role::Transitions,
                        Role::Transition if key == "actions" => Role::Actions(0),
                        Role::Action(level) if reserved && key == "params" => Role::Params(level),
                        Role::Params(level) => match key.as_str() {
                            "branches" => Role::Branches(level),
                            "actions" => Role::Actions(level + 1),
                            "finalize" => Role::Actions(level),
                            _ => Role::Data,
                        },
                        Role::Branch(level) if key == "actions" => Role::Actions(level + 1),
                        _ => Role::Data,
                    };
                    stack.push((v, depth + 1, inner));
                }
            }
            _ => {}
        }
    }
    Ok(())
}

// ── Places in the input ────────────────────────────────────────────────

/// One step of a JSON Pointer.
#[derive(Clone, Copy)]
enum Step<'p> {
    Key(&'p str),
    Index(usize),
}

/// Where a value of the input stands: the object of the machine or of a
/// node, and the steps below it. A place is built on the call stack and
/// becomes a JSON Pointer only when a refusal or a warning is made, so a
/// reading that refuses nothing builds no pointer, and no node keeps one.
#[derive(Clone, Copy)]
enum Loc<'p> {
    At(At),
    Below(&'p Loc<'p>, Step<'p>),
}

impl<'p> Loc<'p> {
    fn key(&'p self, key: &'p str) -> Loc<'p> {
        Loc::Below(self, Step::Key(key))
    }

    fn index(&'p self, index: usize) -> Loc<'p> {
        Loc::Below(self, Step::Index(index))
    }
}

/// `key` as a token of a JSON Pointer (RFC 6901): `~` as `~0`, `/` as `~1`.
fn escape(key: &str) -> String {
    key.replace('~', "~0").replace('/', "~1")
}

/// The steps from the machine to node `at`, last first: its key and
/// `states` for each level, up to the machine or to the state the reading
/// makes of the machine's own keys, whose object is the machine's.
fn node_steps(nodes: &[Node<'_>], at: At, steps: &mut Vec<String>) {
    let mut at = at;
    while let At::Node(i) = at {
        let Some(node) = nodes.get(i) else {
            break;
        };
        if node.synthetic {
            break;
        }
        steps.push(escape(node.key.0));
        steps.push("states".to_string());
        at = node.parent;
    }
}

/// The JSON Pointer of the steps `steps`, last first.
fn joined(steps: &[String]) -> String {
    let mut out = String::new();
    for step in steps.iter().rev() {
        out.push('/');
        out.push_str(step);
    }
    out
}

/// The JSON Pointer of `loc`.
fn render(nodes: &[Node<'_>], loc: &Loc<'_>) -> String {
    let mut steps: Vec<String> = Vec::new();
    let mut at = loc;
    loop {
        match at {
            Loc::Below(up, step) => {
                steps.push(match step {
                    Step::Key(key) => escape(key),
                    Step::Index(index) => index.to_string(),
                });
                at = up;
            }
            Loc::At(place) => {
                node_steps(nodes, *place, &mut steps);
                break;
            }
        }
    }
    joined(&steps)
}

// ── Limits first, on the strict entry ──────────────────────────────────

/// The longest text in an identifier position that [`check`] accepts, in
/// bytes: an id, a state key, an event key, a delay, a guard or an action
/// name.
const IDENTIFIER_BYTES: usize = 256;

/// The longest free text [`check`] accepts, in bytes.
const FREE_TEXT_BYTES: usize = 4096;

/// What a state inherits from its ancestors: the transitions effective on
/// it, their actions and their targets, as [`check`] counts them.
#[derive(Clone, Copy, Default)]
struct Above {
    rows: usize,
    actions: usize,
    targets: usize,
}

/// The counts the limit pass keeps.
#[derive(Default)]
struct Counts {
    states: usize,
    transitions: usize,
    actions: usize,
    rows: usize,
    inherited_actions: usize,
    inherited_targets: usize,
}

fn too_many(what: Limit, count: usize, limit: usize) -> ScxmlError {
    ScxmlError::LimitExceeded {
        what,
        limit,
        actual: count,
    }
}

/// Refuse an identifier longer than the limit. `state` is the key of the
/// state that holds it, `None` for the machine.
fn identifier(context: Field, text: &str, state: Option<&str>) -> Result<()> {
    if text.len() > IDENTIFIER_BYTES {
        return Err(ScxmlError::UnsafeIdentifier {
            context,
            state: state.map(str::to_string),
            transition: None,
            id: text.to_string(),
            fault: TextFault::TooLong {
                limit: IDENTIFIER_BYTES,
                actual: text.len(),
            },
        });
    }
    Ok(())
}

/// Refuse a free text longer than the limit.
fn free_text(context: Field, text: &str, state: Option<&str>) -> Result<()> {
    if text.len() > FREE_TEXT_BYTES {
        return Err(ScxmlError::UnsafeText {
            context,
            state: state.map(str::to_string),
            transition: None,
            text: text.to_string(),
            fault: TextFault::TooLong {
                limit: FREE_TEXT_BYTES,
                actual: text.len(),
            },
        });
    }
    Ok(())
}

/// The items of a value that may be one item or an array of them.
fn items(value: &Json) -> &[Json] {
    match value {
        Json::Array(items) => items,
        other => std::slice::from_ref(other),
    }
}

/// Whether a node object is a history state as [`node_kind`] reads it, for
/// counting: an explicit `type` of `history`, or a `history` key without a
/// type and without child states.
fn history_shaped(object: &Object) -> bool {
    match present(object, "type") {
        Some(Json::String(t)) => t == "history",
        Some(_) => false,
        None => {
            present(object, "history").is_some()
                && present(object, "states").is_none_or(|states| states.is_empty())
        }
    }
}

/// The strict entry's first pass over the machine read from the text: it
/// counts states, transitions, actions and transition targets, the
/// transitions, actions and targets effective on each state (its own and
/// its ancestors', as [`check`] counts them), and the generated defaults of
/// history states, and it measures every text that becomes an id, a state
/// key, an event key, a delay, a name or free text. It refuses at the first
/// count or length past the limit and copies, joins and indexes nothing, so
/// it takes time linear in the tree and every later pass is bounded by the
/// limits. Values it does not recognise are left to the strict reading,
/// which refuses them by name.
fn limits_first(tree: &Json, limits: &InputLimits) -> Result<()> {
    let Json::Object(machine) = tree else {
        return Ok(());
    };
    if let Some(Json::String(id)) = present(machine, "id") {
        identifier(Field::ChartName, id, None)?;
    }
    initial_text(machine, Field::ChartInitial, None)?;
    if let Some(Json::Object(context)) = present(machine, "context") {
        for (key, value) in context {
            identifier(Field::DataId, key, None)?;
            if let Json::String(text) = value {
                free_text(Field::DataExpr, text, None)?;
            }
        }
    }
    let mut counts = Counts::default();
    // The machine's own keys are those of the state the reading makes of
    // them, above every other.
    let root = if own_keys(machine) {
        counts.states += 1;
        node_counts(machine, None, 1, &mut counts, limits, Above::default())?
    } else {
        Above::default()
    };
    let Some(Json::Object(top)) = present(machine, "states") else {
        return Ok(());
    };
    // Each frame is one `states` object, whether its owner is parallel, and
    // what its states inherit.
    let parallel = matches!(present(machine, "type"), Some(Json::String(t)) if t == "parallel");
    let mut frames: Vec<(&Object, bool, Above)> = vec![(top, parallel, root)];
    while let Some((states, parallel, above)) = frames.pop() {
        // A history state without a default under a parallel state gets
        // every region that is not a history state as its targets.
        let regions = states
            .iter()
            .filter(|(_, v)| !matches!(v, Json::Object(o) if history_shaped(o)))
            .count();
        let generated = if parallel { regions } else { 1 };
        for (key, value) in states {
            identifier(Field::StateId, key, Some(key))?;
            counts.states += 1;
            if counts.states > limits.max_states() {
                return Err(too_many(Limit::States, counts.states, limits.max_states()));
            }
            let Json::Object(object) = value else {
                continue;
            };
            let here = node_counts(object, Some(key), generated, &mut counts, limits, above)?;
            if let Some(Json::Object(children)) = present(object, "states")
                && !children.is_empty()
            {
                let is_parallel =
                    matches!(present(object, "type"), Some(Json::String(t)) if t == "parallel");
                frames.push((children, is_parallel, here));
            }
        }
    }
    Ok(())
}

/// The `initial` of a machine or a node, measured.
fn initial_text(object: &Object, field: Field, state: Option<&str>) -> Result<()> {
    match present(object, "initial") {
        Some(Json::String(key)) => identifier(field, key, state),
        Some(Json::Object(initial)) => match present(initial, "target") {
            Some(Json::String(key)) => identifier(field, key, state),
            _ => Ok(()),
        },
        _ => Ok(()),
    }
}

/// Count one node's transitions, actions and targets into `counts`, refuse
/// past a limit, and return what the node's children inherit. `generated`
/// is the number of targets a history state without a default gets;
/// `state` is the node's key, `None` for the machine's own keys.
fn node_counts(
    object: &Object,
    state: Option<&str>,
    generated: usize,
    counts: &mut Counts,
    limits: &InputLimits,
    above: Above,
) -> Result<Above> {
    if state.is_some() {
        if let Some(Json::String(id)) = present(object, "id") {
            identifier(Field::StateId, id, state)?;
        }
        initial_text(object, Field::StateInitial, state)?;
    }
    let mut rows = 0usize;
    let mut own_actions = 0usize;
    let mut own_targets = 0usize;
    let mut transition = |item: &Json| -> Result<()> {
        let (actions, targets) = transition_counts(item, state)?;
        rows += 1;
        own_actions += actions;
        own_targets += targets;
        Ok(())
    };
    for (key, field) in [
        ("on", Field::TransitionEvent),
        ("after", Field::TransitionDelay),
    ] {
        if let Some(Json::Object(entries)) = present(object, key) {
            for (name, value) in entries {
                identifier(field, name, state)?;
                items(value).iter().try_for_each(&mut transition)?;
            }
        }
    }
    for key in ["onDone", "always"] {
        if let Some(value) = present(object, key) {
            items(value).iter().try_for_each(&mut transition)?;
        }
    }
    if state.is_some() && history_shaped(object) {
        rows += 1;
        own_targets += match present(object, "target") {
            None => generated,
            Some(Json::String(t)) if t.is_empty() => generated,
            Some(Json::Array(targets)) => targets.len(),
            Some(_) => 1,
        };
    }
    let mut entry_exit = 0usize;
    for key in ["entry", "exit"] {
        if let Some(value) = present(object, key) {
            for action in items(value) {
                entry_exit += action_count(action, state)?;
            }
        }
    }
    if let Some(Json::Object(initial)) = present(object, "initial")
        && let Some(value) = present(initial, "actions")
    {
        for action in items(value) {
            entry_exit += action_count(action, state)?;
        }
    }
    counts.transitions += rows;
    if counts.transitions > limits.max_transitions() {
        return Err(too_many(
            Limit::Transitions,
            counts.transitions,
            limits.max_transitions(),
        ));
    }
    counts.actions += own_actions + entry_exit;
    if counts.actions > limits.max_actions() {
        return Err(too_many(
            Limit::Actions,
            counts.actions,
            limits.max_actions(),
        ));
    }
    let here = Above {
        rows: above.rows + rows,
        actions: above.actions + own_actions,
        targets: above.targets + own_targets,
    };
    counts.rows += here.rows;
    if counts.rows > limits.max_transitions() {
        return Err(too_many(
            Limit::EffectiveTransitions,
            counts.rows,
            limits.max_transitions(),
        ));
    }
    counts.inherited_actions += here.actions;
    if counts.inherited_actions > limits.max_actions() {
        return Err(too_many(
            Limit::InheritedActions,
            counts.inherited_actions,
            limits.max_actions(),
        ));
    }
    counts.inherited_targets += here.targets;
    if counts.inherited_targets > limits.max_transitions() {
        return Err(too_many(
            Limit::InheritedTargets,
            counts.inherited_targets,
            limits.max_transitions(),
        ));
    }
    Ok(here)
}

/// The actions and targets of one transition as written, its texts
/// measured.
fn transition_counts(item: &Json, state: Option<&str>) -> Result<(usize, usize)> {
    match item {
        Json::String(target) => Ok((0, usize::from(!target.is_empty()))),
        Json::Object(object) => {
            let targets = match present(object, "target") {
                Some(Json::String(t)) => usize::from(!t.is_empty()),
                Some(Json::Array(targets)) => targets.len(),
                _ => 0,
            };
            match present(object, "guard") {
                Some(Json::String(guard)) => identifier(Field::TransitionCond, guard, state)?,
                Some(Json::Object(guard)) => {
                    if let Some(Json::String(name)) = present(guard, "type") {
                        identifier(Field::TransitionCond, name, state)?;
                    }
                }
                _ => {}
            }
            let mut actions = 0usize;
            if let Some(value) = present(object, "actions") {
                for action in items(value) {
                    actions += action_count(action, state)?;
                }
            }
            Ok((actions, targets))
        }
        _ => Ok((0, 0)),
    }
}

/// The actions one action as written stands for, counted through the
/// branches of an if, the body of a foreach and the `finalize` of an
/// invocation in the reserved form, with the names and params of the
/// custom actions measured. The walk keeps its own stack.
fn action_count(action: &Json, state: Option<&str>) -> Result<usize> {
    let mut count = 0usize;
    let mut stack: Vec<&Json> = vec![action];
    while let Some(action) = stack.pop() {
        count += 1;
        let object = match action {
            Json::String(name) => {
                identifier(Field::CustomActionName, name, state)?;
                continue;
            }
            Json::Object(object) => object,
            _ => continue,
        };
        let name = match present(object, "type") {
            Some(Json::String(name)) => name.as_str(),
            _ => "",
        };
        identifier(Field::CustomActionName, name, state)?;
        match present(object, "params") {
            Some(Json::Object(params)) if name.starts_with("scxml.") => {
                for key in ["actions", "finalize"] {
                    if let Some(list) = present(params, key) {
                        stack.extend(items(list));
                    }
                }
                if let Some(Json::Array(branches)) = present(params, "branches") {
                    for branch in branches {
                        if let Json::Object(branch) = branch
                            && let Some(list) = present(branch, "actions")
                        {
                            stack.extend(items(list));
                        }
                    }
                }
            }
            Some(Json::Object(params)) => {
                for (key, value) in params {
                    identifier(Field::CustomActionParamName, key, state)?;
                    if let Json::String(text) = value {
                        free_text(Field::CustomActionParamValue, text, state)?;
                    }
                }
            }
            _ => {}
        }
    }
    Ok(count)
}

// ── Converting the tree ────────────────────────────────────────────────

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Lenient,
    Strict,
}

fn get<'a>(object: &'a Object, key: &str) -> Option<&'a Json> {
    object.iter().find(|(k, _)| k == key).map(|(_, v)| v)
}

/// A key's value unless it is null or the empty string, which a JavaScript
/// truth test reads as absent.
fn truthy<'a>(object: &'a Object, key: &str) -> Option<&'a Json> {
    present(object, key).filter(|v| !matches!(v, Json::String(t) if t.is_empty()))
}

/// The value of `key`, or `None` when it is absent or null.
fn present<'a>(object: &'a Object, key: &str) -> Option<&'a Json> {
    get(object, key).filter(|v| !matches!(v, Json::Null))
}

/// The greatest whole number of milliseconds a JavaScript number holds
/// exactly (2^53 - 1).
const MAX_EXACT_MS: u64 = 9_007_199_254_740_991;

/// The targets of a transition whose `target` is the one string `text`.
///
/// XState 5's `normalizeTarget` reads the whole value `""` (its
/// `TARGETLESS_KEY`) as no target; inside an array the empty string is a
/// path, which ends at once and names the source's parent.
fn whole_target(text: &str) -> Vec<&str> {
    if text.is_empty() {
        Vec::new()
    } else {
        vec![text]
    }
}

/// The segments of a state path as XState 5's `toStatePath` splits it: at
/// every `.`, a `\` taking the next character literally (and, at the end of
/// the text, the text `undefined`, as JavaScript reads the missing
/// character).
fn state_path(text: &str) -> Vec<String> {
    let mut segments = Vec::new();
    let mut segment = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => match chars.next() {
                Some(next) => segment.push(next),
                None => segment.push_str("undefined"),
            },
            '.' => segments.push(std::mem::take(&mut segment)),
            other => segment.push(other),
        }
    }
    segments.push(segment);
    segments
}

/// Where a node sits: the machine, or a state node.
#[derive(Clone, Copy, PartialEq, Eq)]
enum At {
    Machine,
    Node(usize),
}

/// The key of a state node. Its comparisons with a text are counted as work,
/// so that a child found by a search of its siblings shows in the count
/// where the index of the children finds it at once.
#[derive(Clone, Copy)]
struct Key<'a>(&'a str);

impl PartialEq<&str> for Key<'_> {
    fn eq(&self, other: &&str) -> bool {
        step(1);
        self.0 == *other
    }
}

/// A fault of a node's shape found while the tree is built, refused once
/// the states have their ids in the chart.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fault {
    /// Child states the node's kind does not allow.
    Children,
    /// A `type` of `compound` without child states.
    NoChildren,
}

/// A state node of the machine, with what the reading found out about it.
struct Node<'a> {
    /// The children by key.
    child_index: HashMap<&'a str, usize>,
    key: Key<'a>,
    parent: At,
    object: &'a Object,
    kind: StateKind,
    children: Vec<usize>,
    /// The id in the chart.
    id: CompactString,
    /// The node of the id trie its XState id ends at.
    id_node: usize,
    /// Its `id`, when it has one of its own.
    explicit: Option<&'a str>,
    fault: Option<Fault>,
    /// Whether it is the state the reading makes of the machine's own keys.
    synthetic: bool,
}

/// A resolved target: a state of the machine, or, on the lenient entry, a
/// name kept as the id of a state of the chart.
#[derive(Clone)]
enum Target {
    State(usize),
    Name(CompactString),
}

/// A transition as written, before its targets are resolved.
struct Raw<'a> {
    targets: Vec<&'a str>,
    guard: Option<&'a str>,
    actions: Vec<Action>,
    reenter: bool,
}

/// Why the lenient reading drops a key, which names the strict refusal.
enum Dropped {
    /// A key the object does not keep: `UnexpectedKey`.
    Key,
    /// An `initial` on a state that is not compound.
    Initial(usize),
    /// `entry` or `exit` on a history state.
    HistoryActions(usize),
    /// A node `id` that is not a string, with its value.
    Id,
}

struct Machine<'a> {
    mode: Mode,
    /// The depth limit the machine was read under: no state lies deeper,
    /// and the chart is at most one level deeper, when the machine is read
    /// as a state of its own.
    limit: usize,
    root_id: &'a str,
    machine: &'a Object,
    nodes: Vec<Node<'a>>,
    top: Vec<usize>,
    top_index: HashMap<&'a str, usize>,
    /// The XState ids by token, and the node each one names. A default id
    /// is the machine id and the keys of the path, so it is reached by
    /// walking the keys' tokens from the parent's path, never built as one
    /// text.
    ids: super::export::TokenTrie,
    id_at: HashMap<usize, At>,
    /// The states by chart id, and how many states have each key.
    by_chart: HashMap<CompactString, usize>,
    key_count: HashMap<&'a str, usize>,
    /// The top-level state the machine's `initial` names.
    initial_top: Option<usize>,
    /// The chart ids of the compound and parallel states, which raise
    /// completion events, by token.
    chart_ids: super::export::TokenTrie,
    /// The chart ids a history state's default names, by history state,
    /// kept from the first time a transition into it asks.
    defaults: std::cell::RefCell<HashMap<usize, HashSet<CompactString>>>,
    warnings: Vec<Warning>,
    /// The targets the lenient reading dropped (see
    /// `drop_redundant_ancestors`), in the order read.
    redundant: std::cell::RefCell<Vec<Warning>>,
}

/// Read the machine `tree`, read under the depth limit `limit`, into a
/// chart, with the keys the lenient reading dropped.
fn convert(tree: &Json, mode: Mode, limit: usize) -> Result<(Statechart, Vec<Warning>)> {
    let Json::Object(machine) = tree else {
        return Err(ScxmlError::InvalidValue {
            pointer: String::new(),
            value: tree.text(),
        });
    };
    // XState's `config.id || ...` takes an empty id as absent.
    let name = match present(machine, "id") {
        Some(Json::String(id)) if id.is_empty() => None,
        Some(Json::String(id)) => Some(id.as_str()),
        Some(other) => {
            return Err(ScxmlError::InvalidValue {
                pointer: "/id".to_string(),
                value: other.text(),
            });
        }
        None => None,
    };
    let root_id = name.unwrap_or("(machine)");
    let mut m = Machine {
        mode,
        limit,
        root_id,
        machine,
        nodes: Vec::new(),
        top: Vec::new(),
        top_index: HashMap::new(),
        ids: super::export::TokenTrie::default(),
        id_at: HashMap::new(),
        by_chart: HashMap::new(),
        key_count: HashMap::new(),
        chart_ids: super::export::TokenTrie::default(),
        initial_top: None,
        defaults: std::cell::RefCell::new(HashMap::new()),
        warnings: Vec::new(),
        redundant: std::cell::RefCell::new(Vec::new()),
    };
    let root = Loc::At(At::Machine);
    let synthetic = m.machine_keys()?;
    // A parallel machine enters every region and has no initial.
    let initial = match (m.initial_key(machine, &root)?, synthetic) {
        (_, Some(StateKind::Parallel)) => None,
        (Some(initial), _) => Some(initial),
        (None, _) => return Err(m.missing(&root, "initial")),
    };
    let root_node = m.ids.insert(root_id);
    if let Some(kind) = synthetic {
        m.nodes.push(Node {
            child_index: HashMap::new(),
            key: Key(root_id),
            parent: At::Machine,
            object: machine,
            kind,
            children: Vec::new(),
            id: CompactString::from(root_id),
            id_node: root_node,
            explicit: name,
            fault: None,
            synthetic: true,
        });
    }
    if let Some(states) = present(machine, "states") {
        let Json::Object(states) = states else {
            return Err(m.invalid(&root.key("states"), states));
        };
        let parent = if synthetic.is_some() {
            At::Node(0)
        } else {
            At::Machine
        };
        m.top = m.add_states(states, parent, root_node)?;
        m.top_index = m.top.iter().map(|&i| (m.nodes[i].key.0, i)).collect();
        if synthetic.is_some() {
            m.nodes[0].child_index = m.top_index.clone();
            m.nodes[0].children = m.top.clone();
        }
    }
    m.initial_top = initial.and_then(|key| m.top.iter().copied().find(|&i| m.nodes[i].key == key));
    m.assign_ids()?;
    m.register()?;
    m.refuse_repeated_chart_ids()?;
    m.check_nodes()?;
    m.dropped_keys()?;
    // Only a compound or a parallel state raises a completion event.
    let ids: Vec<CompactString> = m
        .nodes
        .iter()
        .filter(|n| matches!(n.kind, StateKind::Compound | StateKind::Parallel))
        .map(|n| n.id.clone())
        .collect();
    for id in &ids {
        m.chart_ids.insert(id);
    }
    m.refuse_wildcards_below_delays()?;
    m.refuse_wildcards_beside_final_children()?;
    m.refuse_event_keys_read_otherwise()?;

    let states = m.states()?;
    m.refuse_history_into_initial_content(&states)?;
    if mode == Mode::Strict {
        m.refuse_departures(&states)?;
    }
    let initial = if synthetic.is_some() {
        CompactString::from(root_id)
    } else {
        let key = initial.unwrap_or_default();
        match m.initial_top {
            Some(i) => m.nodes[i].id.clone(),
            None if mode == Mode::Strict => {
                return Err(ScxmlError::InvalidInitial(key.to_string()));
            }
            None => CompactString::from(key),
        }
    };

    let datamodel = match present(machine, "context") {
        Some(Json::Object(entries)) => DataModel {
            items: entries
                .iter()
                .map(|(k, v)| DataItem {
                    id: CompactString::from(k.as_str()),
                    value: match v {
                        Json::Null => None,
                        other => Some(DataValue::Expr(CompactString::from(other.text()))),
                    },
                })
                .collect(),
        },
        None => DataModel::default(),
        Some(other) => return Err(m.invalid(&root.key("context"), other)),
    };

    let mut chart = Statechart::new(initial, states).with_datamodel(datamodel);
    // A machine read through a state of its own keeps its id on that state,
    // so the chart has no name the exporter would also write as the id of
    // the machine.
    if let (Some(id), None) = (name, synthetic) {
        chart = chart.with_name(id);
    }
    // The walk covers every level of the chart, which is one deeper than
    // the machine when the machine is read as a state of its own.
    if mode == Mode::Strict
        && let Some(found) = super::export::parallel_selection(&chart, limit + 1)
    {
        let here = match m.by_chart.get(found.state.as_str()) {
            Some(&i) => Loc::At(At::Node(i)),
            None => Loc::At(At::Machine),
        };
        return Err(m.mismatch(
            &here,
            Some(found.state.as_str()),
            Some(found.transition),
            XStateGap::MatchOrder {
                first: found.first,
                second: found.second,
            },
        ));
    }
    let mut warnings = std::mem::take(&mut m.warnings);
    warnings.append(&mut m.redundant.borrow_mut());
    Ok((chart, warnings))
}

/// The kind of a node, read from its `type` and its shape, and a fault of
/// the shape the reading refuses once the states have their ids.
fn node_kind(
    m: &Machine<'_>,
    object: &Object,
    here: &Loc<'_>,
) -> Result<(StateKind, Option<Fault>)> {
    let has_children = match present(object, "states") {
        None => false,
        Some(Json::Object(entries)) => !entries.is_empty(),
        Some(other) => return Err(m.invalid(&here.key("states"), other)),
    };
    let history = |default_shallow: bool| -> Result<Option<HistoryKind>> {
        match present(object, "history") {
            None | Some(Json::Bool(false)) if default_shallow => Ok(Some(HistoryKind::Shallow)),
            None | Some(Json::Bool(false)) => Ok(None),
            Some(Json::String(h)) if h.is_empty() && !default_shallow => Ok(None),
            Some(Json::Bool(true)) => Ok(Some(HistoryKind::Shallow)),
            Some(Json::String(h)) if h == "shallow" => Ok(Some(HistoryKind::Shallow)),
            Some(Json::String(h)) if h == "deep" => Ok(Some(HistoryKind::Deep)),
            Some(other) => Err(m.invalid(&here.key("history"), other)),
        }
    };
    let children = has_children.then_some(Fault::Children);
    // XState 5 takes an explicit type as it is, and otherwise reads the
    // shape: compound with children, history with a truthy `history`,
    // atomic else.
    match present(object, "type") {
        None if has_children => Ok((StateKind::Compound, None)),
        None => Ok((
            history(false)?.map_or(StateKind::Atomic, StateKind::History),
            None,
        )),
        Some(Json::String(t)) if t == "atomic" => Ok((StateKind::Atomic, children)),
        Some(Json::String(t)) if t == "compound" && has_children => Ok((StateKind::Compound, None)),
        Some(Json::String(t)) if t == "compound" => {
            Ok((StateKind::Compound, Some(Fault::NoChildren)))
        }
        Some(Json::String(t)) if t == "final" => Ok((StateKind::Final, children)),
        Some(Json::String(t)) if t == "parallel" => Ok((StateKind::Parallel, None)),
        Some(Json::String(t)) if t == "history" => Ok((
            StateKind::History(history(true)?.unwrap_or(HistoryKind::Shallow)),
            children,
        )),
        Some(other) => Err(m.invalid(&here.key("type"), other)),
    }
}

impl<'a> Machine<'a> {
    fn strict(&self) -> bool {
        self.mode == Mode::Strict
    }

    // ── Refusals ───────────────────────────────────────────────────────

    fn pointer(&self, loc: &Loc<'_>) -> String {
        render(&self.nodes, loc)
    }

    fn invalid(&self, loc: &Loc<'_>, value: &Json) -> ScxmlError {
        ScxmlError::InvalidValue {
            pointer: self.pointer(loc),
            value: value.text(),
        }
    }

    fn unexpected(&self, object: &Loc<'_>, key: &str) -> ScxmlError {
        ScxmlError::UnexpectedKey {
            pointer: self.pointer(object),
            key: key.to_string(),
        }
    }

    fn missing(&self, object: &Loc<'_>, key: &'static str) -> ScxmlError {
        ScxmlError::MissingKey {
            pointer: self.pointer(object),
            key,
        }
    }

    fn mismatch(
        &self,
        loc: &Loc<'_>,
        state: Option<&str>,
        transition: Option<usize>,
        gap: XStateGap,
    ) -> ScxmlError {
        ScxmlError::XStateMismatch {
            state: state.map(str::to_string),
            transition,
            pointer: Some(self.pointer(loc)),
            gap,
        }
    }

    /// The id of node `i` in the chart.
    fn chart_id(&self, i: usize) -> String {
        self.nodes[i].id.to_string()
    }

    // ── The machine's own keys ─────────────────────────────────────────

    /// Refuse the machine keys no form carries, and say whether the
    /// machine's own keys make a state of their own, and of which kind.
    ///
    /// `entry`, `exit`, `on`, `always`, `after`, `type: "parallel"` and an
    /// `initial` object with actions are read through one state above the
    /// machine's states (see [`crate::xstate`]). `history`, a bare `target`
    /// and `onDone` are refused; a `type` other than compound and parallel
    /// is a value no form carries.
    fn machine_keys(&self) -> Result<Option<StateKind>> {
        let machine = self.machine;
        let root = Loc::At(At::Machine);
        for key in ["history", "target"] {
            if present(machine, key).is_some() {
                return Err(self.unexpected(&root, key));
            }
        }
        let on_done = if self.strict() {
            get(machine, "onDone")
        } else {
            truthy(machine, "onDone").filter(|v| !v.is_empty())
        };
        if on_done.is_some() {
            return Err(self.unexpected(&root, "onDone"));
        }
        let kind = match present(machine, "type") {
            None => StateKind::Compound,
            Some(Json::String(t)) if t == "compound" => StateKind::Compound,
            Some(Json::String(t)) if t == "parallel" => StateKind::Parallel,
            Some(other) => return Err(self.invalid(&root.key("type"), other)),
        };
        Ok(own_keys(machine).then_some(kind))
    }

    // ── Building the tree of nodes ─────────────────────────────────────

    /// Read the states below `parent` from its `states` object `top`, and
    /// every level below, with a stack of frames. XState gives a node
    /// without an `id` the machine id and the keys of its path joined by
    /// `.`, and the nodes are numbered in the order XState builds them: a
    /// node before its children, the children of one node in the order
    /// JavaScript lists an object's keys (integer-like keys first,
    /// ascending, then the others as written).
    ///
    /// Bound on the strict entry at the default limits: each key is walked
    /// once by token into the id trie, at most 10,000 keys of 256 bytes
    /// (2.6e6 bytes); no default id is built.
    fn add_states(&mut self, top: &'a Object, parent: At, path_node: usize) -> Result<Vec<usize>> {
        struct Frame<'a> {
            parent: At,
            states: &'a Object,
            order: std::vec::IntoIter<usize>,
            path_node: usize,
        }
        fn order(states: &Object) -> std::vec::IntoIter<usize> {
            let keys: Vec<&str> = states.iter().map(|(k, _)| k.as_str()).collect();
            super::export::javascript_order_indices(&keys).into_iter()
        }
        let mut out = Vec::new();
        let mut frames = vec![Frame {
            parent,
            states: top,
            order: order(top),
            path_node,
        }];
        while let Some(frame) = frames.last_mut() {
            let Some(index) = frame.order.next() else {
                frames.pop();
                continue;
            };
            let (parent, parent_path, states) = (frame.parent, frame.path_node, frame.states);
            let (key, value) = &states[index];
            step(1);
            let base = Loc::At(parent);
            let in_states = base.key("states");
            let here = in_states.key(key);
            let Json::Object(object) = value else {
                return Err(self.invalid(&here, value));
            };
            let (kind, fault) = node_kind(self, object, &here)?;
            let explicit = match present(object, "id") {
                Some(Json::String(id)) if !id.is_empty() => Some(id.as_str()),
                _ => None,
            };
            let path_node = key
                .split('.')
                .fold(parent_path, |at, token| self.ids.node(at, token));
            let id_node = match explicit {
                Some(id) => self.ids.insert(id),
                None => path_node,
            };
            let node = self.nodes.len();
            self.nodes.push(Node {
                child_index: HashMap::new(),
                key: Key(key),
                parent,
                object,
                kind,
                children: Vec::new(),
                id: CompactString::default(),
                id_node,
                explicit,
                fault,
                synthetic: false,
            });
            match parent {
                At::Node(p) if !self.nodes[p].synthetic => {
                    self.nodes[p].children.push(node);
                    self.nodes[p].child_index.insert(key, node);
                }
                _ => out.push(node),
            }
            if matches!(kind, StateKind::Compound | StateKind::Parallel)
                && let Some(Json::Object(children)) = present(object, "states")
                && !children.is_empty()
            {
                frames.push(Frame {
                    parent: At::Node(node),
                    states: children,
                    order: order(children),
                    path_node,
                });
            }
        }
        Ok(out)
    }

    /// The keys of the path of node `i`, from the top.
    fn path(&self, i: usize) -> Vec<&'a str> {
        let mut keys = Vec::new();
        let mut at = At::Node(i);
        while let At::Node(n) = at {
            if self.nodes[n].synthetic {
                break;
            }
            keys.push(self.nodes[n].key.0);
            at = self.nodes[n].parent;
        }
        keys.reverse();
        keys
    }

    /// Give every state its id in the chart: its key, or, when the key names
    /// more than one state, the keys of its path joined by `.`. The state
    /// the reading makes of the machine's own keys has the machine's id.
    fn assign_ids(&mut self) -> Result<()> {
        let mut count: HashMap<&'a str, usize> = HashMap::new();
        for node in self.nodes.iter().filter(|n| !n.synthetic) {
            *count.entry(node.key.0).or_default() += 1;
        }
        let strict = self.strict();
        for index in 0..self.nodes.len() {
            let node = &self.nodes[index];
            if node.synthetic {
                continue;
            }
            let id = if count.get(node.key.0).copied() == Some(1) {
                CompactString::from(node.key.0)
            } else {
                let path = self.path(index);
                // The joined id is measured before it is built: the strict
                // entry holds every chart id to the identifier limit.
                let length = path.iter().map(|k| k.len() + 1).sum::<usize>() - 1;
                if strict && length > IDENTIFIER_BYTES {
                    return Err(ScxmlError::UnsafeIdentifier {
                        context: Field::StateId,
                        state: None,
                        transition: None,
                        id: path.join("."),
                        fault: TextFault::TooLong {
                            limit: IDENTIFIER_BYTES,
                            actual: length,
                        },
                    });
                }
                CompactString::from(path.join("."))
            };
            self.nodes[index].id = id;
        }
        self.key_count = count;
        Ok(())
    }

    /// The XState id of node `i`: its own `id`, or the machine id and the
    /// keys of its path joined by `.`.
    fn xstate_id(&self, i: usize) -> String {
        match self.nodes[i].explicit {
            Some(id) => id.to_string(),
            None if self.nodes[i].synthetic => self.root_id.to_string(),
            None => std::iter::once(self.root_id)
                .chain(self.path(i))
                .collect::<Vec<_>>()
                .join("."),
        }
    }

    /// Register every node under its XState id, the machine first and each
    /// node before its children. XState keeps no check: a later node takes
    /// the id and shares its place in the entry and exit order, so two nodes
    /// with one id are refused, and so is a node with the machine's id.
    ///
    /// Bound on the strict entry at the default limits: one map insert per
    /// state, at most 10,000.
    fn register(&mut self) -> Result<()> {
        let root = self.ids.find(self.root_id).unwrap_or(0);
        let synthetic = self.nodes.first().is_some_and(|n| n.synthetic);
        self.id_at
            .insert(root, if synthetic { At::Node(0) } else { At::Machine });
        for i in 0..self.nodes.len() {
            if self.nodes[i].synthetic {
                continue;
            }
            let Some(other) = self.id_at.insert(self.nodes[i].id_node, At::Node(i)) else {
                continue;
            };
            let machine = match other {
                At::Machine => true,
                At::Node(n) => self.nodes[n].synthetic,
            };
            if machine {
                return Err(self.mismatch(
                    &Loc::At(At::Node(i)),
                    Some(self.chart_id(i).as_str()),
                    None,
                    XStateGap::MachineId {
                        id: self.root_id.to_string(),
                    },
                ));
            }
            return Err(ScxmlError::DuplicateStateId {
                id: self.xstate_id(i),
                index: i,
            });
        }
        Ok(())
    }

    /// Refuse two states with one id in the chart: a state whose key names
    /// more than one state gets the keys of its path as its id, which can be
    /// the key of another state (`"p"` and `"q"` each with a child `"a"`,
    /// beside a top-level `"p.a"`, give two states the id `p.a`).
    fn refuse_repeated_chart_ids(&mut self) -> Result<()> {
        let mut taken: HashMap<CompactString, usize> = HashMap::new();
        for (index, node) in self.nodes.iter().enumerate() {
            if taken.insert(node.id.clone(), index).is_some() {
                return Err(ScxmlError::DuplicateStateId {
                    id: node.id.to_string(),
                    index,
                });
            }
        }
        self.by_chart = taken;
        Ok(())
    }

    /// The checks of each node that name it by its id in the chart, in the
    /// order of the nodes.
    fn check_nodes(&self) -> Result<()> {
        self.refuse_synthetic_completion()?;
        for (i, node) in self.nodes.iter().enumerate() {
            if node.synthetic {
                continue;
            }
            let here = Loc::At(At::Node(i));
            let id = node.id.as_str();
            match node.fault {
                Some(Fault::Children) => {
                    return Err(ScxmlError::ChildrenNotAllowed(id.to_string()));
                }
                Some(Fault::NoChildren) => {
                    return Err(ScxmlError::CompoundNoInitial(id.to_string()));
                }
                None => {}
            }
            let key = node.key.0;
            // XState builds the states object with `result[key] = ...`
            // (`mapValues`), which for the key __proto__ sets the object's
            // prototype: the state is built but never entered. A key that
            // starts with `#` is read as an id reference in the state value
            // when XState selects transitions (getStateNode).
            if super::export::prototype_name_misuse(key, false).is_some() || key.starts_with('#') {
                return Err(self.mismatch(
                    &here,
                    Some(id),
                    None,
                    XStateGap::UnusableId {
                        id: key.to_string(),
                    },
                ));
            }
            if !self.strict() {
                continue;
            }
            // XState enters and runs a state with the empty key, except as
            // the active child of a region beside another region, which it
            // then asks for no transition; and the chart has no id for such
            // a state.
            if key.is_empty() {
                let parent = Loc::At(node.parent);
                return Err(self.unexpected(&parent.key("states"), ""));
            }
            // SCXML has no history state as a child of the chart. XState
            // takes the machine's initial state as its default, and no state
            // above it tells what a transition into it exits.
            if node.parent == At::Machine && matches!(node.kind, StateKind::History(_)) {
                return Err(ScxmlError::OrphanHistory(id.to_string()));
            }
            // SCXML has no final state in a parallel state, and XState
            // counts one as a complete region.
            if let At::Node(p) = node.parent
                && self.nodes[p].kind == StateKind::Parallel
                && node.kind == StateKind::Final
            {
                let parallel = self.nodes[p].id.as_str();
                return Err(self.mismatch(
                    &here,
                    Some(parallel),
                    None,
                    XStateGap::Completion {
                        state: parallel.to_string(),
                    },
                ));
            }
            // XState reads a node id that is `*` or ends in `.*` as a
            // wildcard in the node's own delay and completion events. A node
            // without an id of its own has the machine id and the keys of
            // its path, which ends as its key does.
            let own = node.explicit.unwrap_or(key);
            if super::export::wildcard_id(own) {
                return Err(self.mismatch(
                    &here,
                    Some(id),
                    None,
                    XStateGap::UnusableId {
                        id: own.to_string(),
                    },
                ));
            }
            // With a property name of Object.prototype as the id of a
            // history node XState fails when the history state is entered;
            // the exporter writes the chart id as the id of the node, so the
            // chart id is held to the same rule. A default id always holds
            // a `.`.
            if matches!(node.kind, StateKind::History(_)) {
                for text in node.explicit.into_iter().chain([id]) {
                    if super::export::prototype_name_misuse(text, true).is_some() {
                        return Err(self.mismatch(
                            &here,
                            Some(id),
                            None,
                            XStateGap::UnusableId {
                                id: text.to_string(),
                            },
                        ));
                    }
                }
            }
            // XState's StateNode throws "No initial state specified for
            // compound state node" when a compound node has no `initial`.
            if node.kind == StateKind::Compound && present(node.object, "initial").is_none() {
                return Err(self.missing(&here, "initial"));
            }
        }
        Ok(())
    }

    /// Refuse a machine with keys of its own that can finish: XState
    /// finishes the machine when it enters a final state at its top, or,
    /// for a parallel machine, when every region has entered a final state,
    /// where the chart's state of the machine's keys only raises its
    /// completion event. The refusal names the first key of the machine's
    /// own.
    fn refuse_synthetic_completion(&self) -> Result<()> {
        let Some(root) = self.nodes.first().filter(|n| n.synthetic) else {
            return Ok(());
        };
        let final_child = |n: &Node<'_>| {
            n.children
                .iter()
                .any(|&c| self.nodes[c].kind == StateKind::Final)
        };
        let finishes = match root.kind {
            StateKind::Parallel => root
                .children
                .iter()
                .any(|&c| self.nodes[c].kind == StateKind::Final || final_child(&self.nodes[c])),
            _ => final_child(root),
        };
        if !finishes {
            return Ok(());
        }
        let key = self
            .machine
            .iter()
            .map(|(k, _)| k.as_str())
            .find(|k| own_key(self.machine, k))
            .unwrap_or("type");
        Err(self.unexpected(&Loc::At(At::Machine), key))
    }

    // ── The keys the reading drops ─────────────────────────────────────

    /// Walk the machine in the order of the document and drop every key
    /// the reading does not keep: a [`Warning::DroppedKey`] on the lenient
    /// entries, a refusal by the first such key on the strict entry. The
    /// walk keeps its own stack, and its places are kept in an arena of
    /// steps, one for each object it visits, joined only for a warning.
    ///
    /// Kept are: on the machine, `id`, `initial`, `states`, `context`,
    /// `type` and the keys read through the state of its own; on a node,
    /// `id`, `type` and `states`, `initial` on a compound state, `on`,
    /// `after`, `always`, `entry` and `exit` on a state that is not a
    /// history state, `onDone` on a compound or parallel state, `history`
    /// and `target` on a history state; on a transition, `target`, `guard`,
    /// `actions` and `reenter`; on a guard object, `type`; on an `initial`
    /// object, `target` and `actions`; on an action, `type` and `params`.
    fn dropped_keys(&mut self) -> Result<()> {
        #[derive(Clone, Copy)]
        enum Role {
            Machine,
            Node(usize),
            Transition,
            Guard,
            Initial,
            Action,
        }
        /// What a kept key holds for the walk: one object of a role, the
        /// value of a key or of `always` or `onDone` (a transition, or an
        /// array of them), the value of `on` or `after` (keys whose values
        /// are those), or an action list.
        #[derive(Clone, Copy)]
        enum Holds {
            One(Role),
            Transitions,
            Keys,
            Actions,
        }
        struct Frame<'a> {
            object: &'a Object,
            next: usize,
            at: Option<usize>,
            role: Role,
        }
        fn place<'a>(
            arena: &mut Vec<(Option<usize>, Step<'a>)>,
            up: Option<usize>,
            step: Step<'a>,
        ) -> Option<usize> {
            arena.push((up, step));
            Some(arena.len() - 1)
        }
        fn pointer(arena: &[(Option<usize>, Step<'_>)], at: Option<usize>) -> String {
            let mut steps = Vec::new();
            let mut at = at;
            while let Some(i) = at {
                let (up, step) = arena[i];
                steps.push(match step {
                    Step::Key(key) => escape(key),
                    Step::Index(index) => index.to_string(),
                });
                at = up;
            }
            joined(&steps)
        }

        /// The objects of a value that is one object of `role` or an array
        /// of them, as frames of the walk.
        fn open<'a>(
            arena: &mut Vec<(Option<usize>, Step<'a>)>,
            below: &mut Vec<Frame<'a>>,
            value: &'a Json,
            at: Option<usize>,
            role: Role,
        ) {
            match value {
                Json::Object(object) => below.push(Frame {
                    object,
                    next: 0,
                    at,
                    role,
                }),
                Json::Array(items) => {
                    for (n, item) in items.iter().enumerate() {
                        if let Json::Object(object) = item {
                            below.push(Frame {
                                object,
                                next: 0,
                                at: place(arena, at, Step::Index(n)),
                                role,
                            });
                        }
                    }
                }
                _ => {}
            }
        }
        let parallel_machine = matches!(
            present(self.machine, "type"),
            Some(Json::String(t)) if t == "parallel"
        );
        // One arena entry per place the walk passes: the place above it and
        // the step from there.
        let mut arena: Vec<(Option<usize>, Step<'a>)> = Vec::new();
        let mut stack: Vec<Frame<'a>> = vec![Frame {
            object: self.machine,
            next: 0,
            at: None,
            role: Role::Machine,
        }];
        while let Some(frame) = stack.last_mut() {
            let object = frame.object;
            let Some((key, value)) = object.get(frame.next) else {
                stack.pop();
                continue;
            };
            frame.next += 1;
            let (at, role) = (frame.at, frame.role);
            let key = key.as_str();
            let here = place(&mut arena, at, Step::Key(key));
            let mut holds: Option<Holds> = None;
            let mut states: Option<&HashMap<&'a str, usize>> = None;
            let dropped: Option<Dropped> = match role {
                Role::Machine => match key {
                    "id" | "context" | "type" => None,
                    "initial" if parallel_machine => Some(Dropped::Key),
                    "initial" => {
                        holds = Some(Holds::One(Role::Initial));
                        None
                    }
                    "states" => {
                        states = Some(&self.top_index);
                        None
                    }
                    "on" | "after" => {
                        holds = Some(Holds::Keys);
                        None
                    }
                    "always" => {
                        holds = Some(Holds::Transitions);
                        None
                    }
                    "entry" | "exit" => {
                        holds = Some(Holds::Actions);
                        None
                    }
                    _ => Some(Dropped::Key),
                },
                Role::Node(i) => {
                    let kind = self.nodes[i].kind;
                    let history = matches!(kind, StateKind::History(_));
                    let nested = matches!(kind, StateKind::Compound | StateKind::Parallel);
                    match key {
                        "id" if !matches!(value, Json::String(_) | Json::Null) => Some(Dropped::Id),
                        "id" | "type" => None,
                        "states" => {
                            if nested {
                                states = Some(&self.nodes[i].child_index);
                            }
                            None
                        }
                        "initial" if kind == StateKind::Compound => {
                            holds = Some(Holds::One(Role::Initial));
                            None
                        }
                        "initial" => Some(Dropped::Initial(i)),
                        "on" | "after" if !history => {
                            holds = Some(Holds::Keys);
                            None
                        }
                        "always" if !history => {
                            holds = Some(Holds::Transitions);
                            None
                        }
                        "onDone" if nested => {
                            holds = Some(Holds::Transitions);
                            None
                        }
                        "entry" | "exit" if !history => {
                            holds = Some(Holds::Actions);
                            None
                        }
                        "entry" | "exit" => Some(Dropped::HistoryActions(i)),
                        "history" | "target" if history => None,
                        _ => Some(Dropped::Key),
                    }
                }
                Role::Transition => match key {
                    "target" | "reenter" => None,
                    "guard" => {
                        holds = Some(Holds::One(Role::Guard));
                        None
                    }
                    "actions" => {
                        holds = Some(Holds::Actions);
                        None
                    }
                    _ => Some(Dropped::Key),
                },
                Role::Guard => (key != "type").then_some(Dropped::Key),
                Role::Initial => match key {
                    "target" => None,
                    "actions" => {
                        holds = Some(Holds::Actions);
                        None
                    }
                    _ => Some(Dropped::Key),
                },
                Role::Action => match key {
                    "type" | "params" => None,
                    _ => Some(Dropped::Key),
                },
            };
            if let Some(why) = dropped {
                let object_pointer = pointer(&arena, at);
                if self.strict() {
                    return Err(match why {
                        Dropped::Key => ScxmlError::UnexpectedKey {
                            pointer: object_pointer,
                            key: key.to_string(),
                        },
                        Dropped::Initial(i) => ScxmlError::InitialNotAllowed(self.chart_id(i)),
                        Dropped::HistoryActions(i) => {
                            ScxmlError::HistoryHasActions(self.chart_id(i))
                        }
                        Dropped::Id => ScxmlError::InvalidValue {
                            pointer: format!("{object_pointer}/id"),
                            value: value.text(),
                        },
                    });
                }
                self.warnings.push(Warning::DroppedKey {
                    pointer: object_pointer,
                    key: key.to_string(),
                });
                continue;
            }
            // The objects below this key, in the order of the document.
            let mut below: Vec<Frame<'a>> = Vec::new();
            if let (Some(index), Json::Object(entries)) = (states, value) {
                for (k, v) in entries {
                    if let (Some(&n), Json::Object(node)) = (index.get(k.as_str()), v) {
                        below.push(Frame {
                            object: node,
                            next: 0,
                            at: place(&mut arena, here, Step::Key(k)),
                            role: Role::Node(n),
                        });
                    }
                }
            }
            // The actions a reserved action holds; its own keys are read,
            // and refused when wrong, by the reading.
            if let (Role::Action, "params", Json::Object(params)) = (role, key, value)
                && matches!(get(object, "type"), Some(Json::String(t)) if t.starts_with("scxml."))
            {
                let mut lists: Vec<(&'a Json, Option<usize>)> = Vec::new();
                for (inner, list) in params {
                    let at = place(&mut arena, here, Step::Key(inner));
                    match (inner.as_str(), list) {
                        ("actions" | "finalize", _) => lists.push((list, at)),
                        ("branches", Json::Array(branches)) => {
                            for (b, branch) in branches.iter().enumerate() {
                                if let Json::Object(fields) = branch
                                    && let Some(actions) = get(fields, "actions")
                                {
                                    let at = place(&mut arena, at, Step::Index(b));
                                    let at = place(&mut arena, at, Step::Key("actions"));
                                    lists.push((actions, at));
                                }
                            }
                        }
                        _ => {}
                    }
                }
                for (list, at) in lists {
                    open(&mut arena, &mut below, list, at, Role::Action);
                }
            }
            match holds {
                None => {}
                Some(Holds::One(role)) => {
                    if let Json::Object(inner) = value {
                        below.push(Frame {
                            object: inner,
                            next: 0,
                            at: here,
                            role,
                        });
                    }
                }
                Some(Holds::Transitions) => {
                    open(&mut arena, &mut below, value, here, Role::Transition);
                }
                Some(Holds::Actions) => {
                    open(&mut arena, &mut below, value, here, Role::Action);
                }
                Some(Holds::Keys) => {
                    if let Json::Object(keys) = value {
                        for (k, v) in keys {
                            let at = place(&mut arena, here, Step::Key(k));
                            open(&mut arena, &mut below, v, at, Role::Transition);
                        }
                    }
                }
            }
            stack.extend(below.into_iter().rev());
        }
        Ok(())
    }

    // ── Event keys ─────────────────────────────────────────────────────

    /// Refuse, on every entry, a wildcard key that can take the event of a
    /// delay of a state above it: XState raises `xstate.after.<delay>.<id>`
    /// for the delay of the state with the XState id `<id>`, and hands it to
    /// the active states from the deepest up, so a wildcard below the
    /// delayed state that matches the event (`*`, `xstate.*`,
    /// `xstate.after.*`, `xstate.after.<delay>.*` and the token prefixes of
    /// the event beyond) takes it first, and the delay never fires; SCXML
    /// raises no event for a delay.
    ///
    /// Each wildcard key is compared with the delayed states above it, at
    /// most one for each level of the depth limit.
    fn refuse_wildcards_below_delays(&self) -> Result<()> {
        // The delayed states on the path to the node at hand, as the walk
        // goes down; a node's entry holds its delays.
        let mut path: Vec<(usize, Vec<&'a str>)> = Vec::new();
        for i in 0..self.nodes.len() {
            let node = &self.nodes[i];
            // Leave the entries of the states that are no ancestor of `i`.
            while let Some(&(top, _)) = path.last() {
                if self.is_descendant(i, top) {
                    break;
                }
                path.pop();
            }
            let history = matches!(node.kind, StateKind::History(_));
            if !history && let Some(Json::Object(on)) = present(node.object, "on") {
                for (key, _) in on {
                    let base = match key.as_str() {
                        "*" => "",
                        other => match other.strip_suffix(".*") {
                            Some(base) => base,
                            None => continue,
                        },
                    };
                    for (delayed, delays) in path.iter().rev() {
                        if self.wildcard_takes_delay(base, *delayed, delays) {
                            let here = Loc::At(At::Node(i));
                            let on = here.key("on");
                            return Err(self.mismatch(
                                &on.key(key),
                                Some(node.id.as_str()),
                                None,
                                XStateGap::WildcardBelowDelay {
                                    delayed: self.chart_id(*delayed),
                                },
                            ));
                        }
                    }
                }
            }
            if !history
                && let Some(Json::Object(after)) = present(node.object, "after")
                && !after.is_empty()
            {
                path.push((i, after.iter().map(|(k, _)| k.as_str()).collect()));
            }
        }
        Ok(())
    }

    /// Refuse, on every entry, a `*` key on a state active together with a
    /// parallel state that has a final child: the chart raises that parallel
    /// state's completion when the final child is entered, with the parallel
    /// state, and XState counts the final child as a complete region and
    /// raises the completion when the other regions complete, if ever, so
    /// `*` takes it in other runs. The strict entry refuses the final child
    /// itself first; the lenient entries read it, and this refusal keeps
    /// what they read running as XState runs it. A state is active together
    /// with the parallel state when it is the parallel state, an ancestor, a
    /// descendant, or in another region of a parallel ancestor. Both formats
    /// complete a parallel state alike through a parallel child, so a `*`
    /// key beside one is read.
    ///
    /// Bound: one visit per node, then for each `*` key one step per level
    /// above its state.
    fn refuse_wildcards_beside_final_children(&self) -> Result<()> {
        let n = self.nodes.len();
        let parent = |i: usize| match self.nodes[i].parent {
            At::Node(p) => Some(p),
            _ => None,
        };
        // A child's index is above its parent's, so a walk down the indices
        // visits each node after its children.
        // For each node, a parallel state of the form in its subtree; for a
        // parallel node, those of its first two children holding one.
        let mut held: Vec<Option<usize>> = vec![None; n];
        let mut by_child: Vec<[Option<(usize, usize)>; 2]> = vec![[None, None]; n];
        for i in (0..n).rev() {
            let node = &self.nodes[i];
            let children = &node.children;
            let marked = node.kind == StateKind::Parallel
                && children
                    .iter()
                    .any(|&c| self.nodes[c].kind == StateKind::Final);
            held[i] = if marked {
                Some(i)
            } else {
                children.iter().find_map(|&c| held[c])
            };
            if node.kind == StateKind::Parallel {
                let mut found = children.iter().filter_map(|&c| held[c].map(|p| (c, p)));
                by_child[i] = [found.next(), found.next()];
            }
        }
        for i in 0..n {
            let node = &self.nodes[i];
            if matches!(node.kind, StateKind::History(_)) {
                continue;
            }
            let Some(Json::Object(on)) = present(node.object, "on") else {
                continue;
            };
            if !on.iter().any(|(key, _)| key == "*") {
                continue;
            }
            let mut found = held[i];
            let mut child = i;
            let mut up = parent(i);
            while found.is_none() {
                let Some(a) = up else { break };
                let at_a = &self.nodes[a];
                if held[a] == Some(a) {
                    found = Some(a);
                } else if at_a.kind == StateKind::Parallel {
                    found = by_child[a]
                        .iter()
                        .flatten()
                        .find(|(c, _)| *c != child)
                        .map(|&(_, p)| p);
                }
                child = a;
                up = parent(a);
            }
            if let Some(p) = found {
                let here = Loc::At(At::Node(i));
                return Err(self.mismatch(
                    &here.key("on").key("*"),
                    Some(node.id.as_str()),
                    None,
                    XStateGap::Completion {
                        state: self.chart_id(p),
                    },
                ));
            }
        }
        Ok(())
    }

    /// Refuse, on every entry, a history state that enters directly a
    /// compound state whose `initial` holds actions: a target of its
    /// default, or the parent's initial child for one without a target.
    /// XState enters a history state's targets without running their
    /// initial's actions; the chart enters them by default and runs them.
    fn refuse_history_into_initial_content(&self, states: &[State]) -> Result<()> {
        let Some((history, _)) = super::export::history_into_initial_content(states) else {
            return Ok(());
        };
        let at = self
            .nodes
            .iter()
            .position(|n| n.id == history.id)
            .map_or(Loc::At(At::Machine), |i| Loc::At(At::Node(i)));
        Err(self.mismatch(
            &at,
            Some(history.id.as_str()),
            None,
            XStateGap::HistoryDefault {
                state: history.id.to_string(),
            },
        ))
    }

    /// Refuse, on the strict entry, the three forms XState runs otherwise
    /// than the Recommendation, which the lenient entries read and the
    /// module documentation states: eventless transitions in two regions of
    /// a parallel state that XState selects in another order, a region whose
    /// `initial` holds actions entered beside a target in another region,
    /// and a state whose `initial` holds actions beside a shallow history
    /// state. Each finder is wider than the runs that differ, and says by
    /// how much.
    fn refuse_departures(&self, states: &[State]) -> Result<()> {
        let at = |id: &str| {
            self.nodes
                .iter()
                .position(|n| n.id.as_str() == id)
                .map_or(Loc::At(At::Machine), |i| Loc::At(At::Node(i)))
        };
        if let Some(parallel) = super::departures::eventless_order(states) {
            return Err(self.mismatch(
                &at(parallel.id.as_str()),
                Some(parallel.id.as_str()),
                None,
                XStateGap::EventlessOrder {
                    state: parallel.id.to_string(),
                },
            ));
        }
        if let Some(region) = super::departures::region_initial(states) {
            let node = at(region.id.as_str());
            return Err(self.mismatch(
                &node.key("initial"),
                Some(region.id.as_str()),
                None,
                XStateGap::RegionInitial {
                    state: region.id.to_string(),
                },
            ));
        }
        if let Some((history, restored)) = super::departures::restored_initial(states) {
            return Err(self.mismatch(
                &at(history.id.as_str()),
                Some(history.id.as_str()),
                None,
                XStateGap::RestoredInitial {
                    state: restored.id.to_string(),
                },
            ));
        }
        Ok(())
    }

    /// Whether the wildcard key whose part before `.*` is `base` (empty for
    /// `*`) matches the event of a delay `delays` of node `delayed`.
    fn wildcard_takes_delay(&self, base: &str, delayed: usize, delays: &[&str]) -> bool {
        if base.is_empty() {
            return true;
        }
        let mut tokens = base.split('.');
        if tokens.next() != Some("xstate") {
            return false;
        }
        match tokens.next() {
            None => return true,
            Some("after") => {}
            Some(_) => return false,
        }
        let rest: Vec<&str> = tokens.collect();
        if rest.is_empty() {
            return true;
        }
        let id = self.xstate_id(delayed);
        delays.iter().any(|delay| {
            let event = format!("{delay}.{id}");
            let event: Vec<&str> = event.split('.').collect();
            rest.len() <= event.len() && rest.iter().zip(&event).all(|(a, b)| a == b)
        })
    }

    /// The refusal of the exact event key `exact` beside the key `other`,
    /// found at node `n` under the key `key`.
    fn match_order(&self, n: usize, key: &str, first: &str, second: &str) -> ScxmlError {
        let here = Loc::At(At::Node(n));
        let on = here.key("on");
        self.mismatch(
            &on.key(key),
            Some(self.nodes[n].id.as_str()),
            None,
            XStateGap::MatchOrder {
                first: first.to_string(),
                second: second.to_string(),
            },
        )
    }

    /// The reading of the event keys of the whole machine, on every entry.
    ///
    /// An exact XState key `a` matches only the event `a`, while the SCXML
    /// descriptor `a` it becomes also matches `a.b`. That wider reach changes
    /// what the machine does when another key matches such an event and its
    /// state can be active together with the exact key's: a wildcard key
    /// whose part before `.*` is `a` or a token prefix of it (`*` included),
    /// on the same state, on an ancestor or descendant, or in another region
    /// of a parallel ancestor; and any key anywhere that extends `a` by a
    /// token. Each pass visits every token of every key a bounded number of
    /// times: the machine-wide pass once, the pass along the ancestor chain
    /// once, and the pass over the regions once for each parallel ancestor.
    ///
    /// Bound on the strict entry at the default limits: the machine-wide
    /// trie passes read each key's bytes a constant number of times and
    /// build two tries of the keys' tokens; the region pass makes one map
    /// entry for each wildcard key and walks each exact key once for each
    /// parallel ancestor, at most 21 times the key bytes of a 1 MB input
    /// (2.1e7). On the lenient entries the input bounds it, which they do
    /// not limit.
    fn refuse_event_keys_read_otherwise(&self) -> Result<()> {
        let mut keys: Vec<Vec<(&'a str, &'a str, bool)>> = vec![Vec::new(); self.nodes.len()];
        for (i, node) in self.nodes.iter().enumerate() {
            if matches!(node.kind, StateKind::History(_)) {
                continue;
            }
            if let Some(Json::Object(on)) = present(node.object, "on") {
                for (key, _) in on {
                    if self.completion_event(key).is_some() {
                        continue;
                    }
                    let (base, _, wildcard) = self.import_descriptor(key, i)?;
                    let base = if base == "*" { "" } else { base };
                    keys[i].push((key.as_str(), base, wildcard));
                }
            }
        }
        // An exact key that another key of the machine extends by a token.
        let mut exact = super::export::TokenTrie::default();
        let mut ends: HashMap<usize, &'a str> = HashMap::new();
        for (_, base, wildcard) in keys.iter().flatten() {
            if !*wildcard && !base.is_empty() {
                step(base.len());
                let end = exact.insert(base);
                ends.entry(end).or_insert(base);
            }
        }
        for (n, of_node) in keys.iter().enumerate() {
            for (key, base, _) in of_node {
                let tokens: Vec<&str> = base.split('.').collect();
                let mut at = 0;
                for token in tokens.iter().take(tokens.len().saturating_sub(1)) {
                    step(1);
                    let Some(next) = exact.child(at, token) else {
                        break;
                    };
                    at = next;
                    if let Some(prefix) = ends.get(&at) {
                        return Err(self.match_order(n, key, prefix, key));
                    }
                }
            }
        }
        self.chain(&keys)?;
        // One trie of the wildcard keys of the machine, built once, and for
        // each such key the node it ends at: a parallel state then keeps one
        // entry for each wildcard key below it and never the key's tokens
        // again.
        let mut wild = super::export::TokenTrie::default();
        let ends: Vec<Vec<usize>> = keys
            .iter()
            .map(|of_node| {
                of_node
                    .iter()
                    .map(|(_, base, wildcard)| match (*wildcard, base.is_empty()) {
                        (true, false) => {
                            step(base.len());
                            wild.insert(base)
                        }
                        _ => 0,
                    })
                    .collect()
            })
            .collect();
        for (p, node) in self.nodes.iter().enumerate() {
            if node.kind == StateKind::Parallel {
                self.regions(p, &keys, &wild, &ends)?;
            }
        }
        Ok(())
    }

    /// The keys of each node against the keys of the nodes on the path
    /// above it, which `counts` holds as the walk goes down and up. The walk
    /// keeps its own stack.
    fn chain(&self, keys: &[Vec<(&'a str, &'a str, bool)>]) -> Result<()> {
        let mut counts = KeyCounts::default();
        // The nodes on the path, with the children still to enter.
        let mut path: Vec<(usize, std::slice::Iter<'_, usize>)> = Vec::new();
        let tops: Vec<usize> = match self.nodes.first() {
            Some(n) if n.synthetic => vec![0],
            _ => self.top.clone(),
        };
        for &top in &tops {
            self.enter(top, keys, &mut counts, &path)?;
            path.push((top, self.nodes[top].children.iter()));
            while let Some((n, children)) = path.last_mut() {
                let n = *n;
                match children.next() {
                    Some(&c) => {
                        self.enter(c, keys, &mut counts, &path)?;
                        path.push((c, self.nodes[c].children.iter()));
                    }
                    None => {
                        for (_, base, wildcard) in &keys[n] {
                            counts.add(base, *wildcard, -1);
                        }
                        path.pop();
                    }
                }
            }
        }
        Ok(())
    }

    /// Count the keys of node `n` on the path, and refuse one that shares
    /// events with a key on the path above it or its own.
    fn enter(
        &self,
        n: usize,
        keys: &[Vec<(&'a str, &'a str, bool)>],
        counts: &mut KeyCounts,
        path: &[(usize, std::slice::Iter<'_, usize>)],
    ) -> Result<()> {
        for (_, base, wildcard) in &keys[n] {
            counts.add(base, *wildcard, 1);
        }
        for (key, base, wildcard) in &keys[n] {
            let shared = if *wildcard {
                counts.exact_at_or_below(base)
            } else {
                counts.wildcard_at_or_above(base)
            };
            if !shared {
                continue;
            }
            // The other key, from the path: the refusal names both.
            let other = path
                .iter()
                .map(|(m, _)| *m)
                .chain([n])
                .flat_map(|m| keys[m].iter())
                .find(|(_, b, w)| {
                    *w != *wildcard
                        && if *wildcard {
                            token_prefix(base, b)
                        } else {
                            token_prefix(b, base)
                        }
                })
                .map_or("", |(k, _, _)| *k);
            let (first, second) = if *wildcard {
                (other, *key)
            } else {
                (*key, other)
            };
            return Err(self.match_order(n, key, first, second));
        }
        Ok(())
    }

    /// The exact keys of one region of parallel node `p` against the
    /// wildcard keys of its other regions. `trie` holds the wildcard keys of
    /// the whole machine and `ends` the trie node of each; only the keys
    /// below `p` are entered in `wild`, so the keys elsewhere are not seen.
    fn regions(
        &self,
        p: usize,
        keys: &[Vec<(&'a str, &'a str, bool)>],
        trie: &super::export::TokenTrie,
        ends: &[Vec<usize>],
    ) -> Result<()> {
        let mut wild: HashMap<usize, Regions> = HashMap::new();
        let mut star = Regions::default();
        let mut exact: Vec<(&str, &str, usize, usize)> = Vec::new();
        let mut wildcards: Vec<(&str, &str, usize)> = Vec::new();
        for (region, &r) in self.nodes[p].children.iter().enumerate() {
            let mut stack = vec![r];
            while let Some(n) = stack.pop() {
                for ((key, base, wildcard), &end) in keys[n].iter().zip(&ends[n]) {
                    step(1);
                    match (*wildcard, base.is_empty()) {
                        (true, true) => star.add(region),
                        (true, false) => wild.entry(end).or_default().add(region),
                        (false, _) => exact.push((key, base, region, n)),
                    }
                    if *wildcard {
                        wildcards.push((key, base, region));
                    }
                }
                stack.extend(self.nodes[n].children.iter().copied());
            }
        }
        let other = |base: &str, region: usize| {
            wildcards
                .iter()
                .find(|(_, b, r)| *r != region && token_prefix(b, base))
                .map_or("", |(k, _, _)| *k)
        };
        for (key, base, region, n) in exact {
            if star.other_than(region) {
                return Err(self.match_order(n, key, key, other(base, region)));
            }
            let mut at = 0;
            for token in base.split('.') {
                step(1);
                let Some(next) = trie.child(at, token) else {
                    break;
                };
                at = next;
                if wild.get(&at).is_some_and(|w| w.other_than(region)) {
                    return Err(self.match_order(n, key, key, other(base, region)));
                }
            }
        }
        Ok(())
    }

    /// The node whose completion event `key` is, when `key` is XState's
    /// `xstate.done.state.<id>` for the id of a node of the machine.
    ///
    /// Bound on the strict entry at the default limits: one trie walk of a
    /// key of at most 256 bytes per `on` key; the descriptor built is at
    /// most 267 bytes per transition (2.7e7 bytes for 100,000).
    fn completion_event(&self, key: &str) -> Option<usize> {
        let id = key.strip_prefix("xstate.done.state.")?;
        match self.by_id(id) {
            Some(At::Node(n)) => Some(n),
            _ => None,
        }
    }

    /// The SCXML completion event of node `n`, `done.state.<chart id>`; the
    /// transition stands at `loc`.
    ///
    /// The two formats raise the completion of a compound state whose parent
    /// is not parallel for the same runs: when a final child of it is
    /// entered (W3C SCXML enterStates; XState's enterStates pushes the done
    /// event of a final node's compound parent and climbs only through
    /// parallel ancestors). A completion transition of a parallel state or of
    /// a state in a parallel state is refused whatever the chart's shape,
    /// which is wider than the difference it guards against: XState counts a
    /// final child of a parallel state as a complete region, which SCXML does
    /// not have. Through a parallel child the two formats complete a parallel
    /// state alike, walking up the parallel ancestors that are then complete.
    /// SCXML matches a descriptor by token prefix, so the descriptor also
    /// takes the completion of a compound or parallel state whose id extends
    /// the chart id by a token (an atomic or final state raises no
    /// completion); such a machine is refused, and so is a chart id that
    /// holds white space or an empty token, which no descriptor names.
    fn done_event(&self, n: usize, source: usize, loc: &Loc<'_>) -> Result<CompactString> {
        let node = &self.nodes[n];
        let id = &node.id;
        let parent_parallel =
            matches!(node.parent, At::Node(p) if self.nodes[p].kind == StateKind::Parallel);
        if node.kind == StateKind::Parallel
            || parent_parallel
            || id.contains(char::is_whitespace)
            || id.split('.').any(str::is_empty)
            || self.chart_ids.extended(id)
        {
            return Err(self.mismatch(
                loc,
                Some(self.nodes[source].id.as_str()),
                None,
                XStateGap::Completion {
                    state: id.to_string(),
                },
            ));
        }
        Ok(CompactString::from(format!("done.state.{id}")))
    }

    /// An `on` key read as an SCXML event descriptor: `a.*` is the
    /// descriptor `a`, `*` stays, any other key is its own descriptor.
    /// Returns the descriptor, the length of the part it matches as a
    /// prefix (0 for `*`) and whether the key is a wildcard. XState 5
    /// matches only `*` and a key ending in `.*` with no other `*` as
    /// wildcards, so a key with a `*` elsewhere, a key with white space (one
    /// event type SCXML cannot name), the empty key (which XState refuses)
    /// and a key with an empty token (`a.`, `.a`, `a..b`: XState matches an
    /// empty token as a token, and SCXML reads `a.` as `a`) are refused.
    fn import_descriptor(&self, key: &'a str, n: usize) -> Result<(&'a str, usize, bool)> {
        let refuse = || {
            let here = Loc::At(At::Node(n));
            let on = here.key("on");
            Err(self.mismatch(
                &on.key(key),
                Some(self.nodes[n].id.as_str()),
                None,
                XStateGap::EventKey {
                    key: key.to_string(),
                },
            ))
        };
        if key.is_empty() || key.chars().any(char::is_whitespace) {
            return refuse();
        }
        if key == "*" {
            return Ok(("*", 0, true));
        }
        let base = key.strip_suffix(".*").unwrap_or(key);
        if base.split('.').any(str::is_empty) || base.contains('*') {
            return refuse();
        }
        Ok((base, base.len(), key.len() != base.len()))
    }

    // ── Finding states ─────────────────────────────────────────────────

    fn child(&self, at: At, key: &str) -> Option<usize> {
        step(1);
        match at {
            At::Machine => self.top_index.get(key).copied(),
            At::Node(i) => self.nodes[i].child_index.get(key).copied(),
        }
    }

    fn by_id(&self, id: &str) -> Option<At> {
        self.ids
            .find(id)
            .and_then(|node| self.id_at.get(&node))
            .copied()
    }

    /// Follow `segments` down from `from`, as XState's `getStateNodeByPath`
    /// does: an empty segment ends the path, and a segment that starts with
    /// `#` names a node by its id.
    fn walk(&self, from: At, segments: &[String]) -> Option<At> {
        let mut at = from;
        for segment in segments {
            if segment.is_empty() {
                break;
            }
            // XState's getStateNode hands a `#` segment to getStateNodeById,
            // which splits it again at every unescaped `.`.
            at = match segment.strip_prefix('#') {
                Some(reference) => self.by_reference(reference)?,
                None => At::Node(self.child(at, segment)?),
            };
        }
        Some(at)
    }

    /// The node `#id.path` names, the text after `#` given.
    fn by_reference(&self, reference: &str) -> Option<At> {
        let segments = state_path(reference);
        let at = self.by_id(&segments[0])?;
        self.walk(at, &segments[1..])
    }

    /// The lenient reading of a bare target that names no state below the
    /// source's parent: the id of a state of the chart, refused when the name
    /// is the key of more than one state.
    fn by_chart_id(&self, source: usize, transition: usize, target: &str) -> Result<Target> {
        if let Some(&i) = self.by_chart.get(target) {
            return Ok(Target::State(i));
        }
        if self.key_count.get(target).copied().unwrap_or(0) > 1 {
            return Err(self.unknown(source, transition, target));
        }
        Ok(Target::Name(CompactString::from(target)))
    }

    fn unknown(&self, source: usize, transition: usize, target: &str) -> ScxmlError {
        ScxmlError::UnknownTarget {
            state: self.nodes[source].id.to_string(),
            transition,
            target: target.to_string(),
        }
    }

    /// Resolve the target of a transition of `source` as XState 5's
    /// `resolveTarget` does.
    ///
    /// Bound on the strict entry at the default limits: a relative target
    /// joins a key of at most 256 bytes to the target, for at most 100,000
    /// targets (about 5e7 bytes with targets as long as keys).
    fn resolve(&self, source: usize, transition: usize, target: &str) -> Result<Target> {
        let node = &self.nodes[source];
        // The machine's own transitions are its root node's: XState resolves
        // `.path` below the root and refuses a bare target there, which has
        // no parent to be a sibling in.
        let found = if node.synthetic && !target.starts_with('#') {
            match target.strip_prefix('.') {
                Some(path) => self.walk(At::Node(source), &state_path(path)),
                None => None,
            }
        } else if let Some(reference) = target.strip_prefix('#') {
            self.by_reference(reference)
        } else if target.starts_with('.') {
            let path = format!("{}{target}", node.key.0);
            self.walk(node.parent, &state_path(&path))
        } else {
            match self.walk(node.parent, &state_path(target)) {
                None if !self.strict() => return self.by_chart_id(source, transition, target),
                found => found,
            }
        };
        match found {
            Some(At::Node(i)) => Ok(Target::State(i)),
            _ => Err(self.unknown(source, transition, target)),
        }
    }

    fn is_descendant(&self, node: usize, ancestor: usize) -> bool {
        let mut at = self.nodes[node].parent;
        while let At::Node(i) = at {
            if i == ancestor {
                return true;
            }
            at = self.nodes[i].parent;
        }
        false
    }

    fn id_of(&self, target: &Target) -> CompactString {
        match target {
            Target::State(i) => self.nodes[*i].id.clone(),
            Target::Name(name) => name.clone(),
        }
    }

    // ── Initials ───────────────────────────────────────────────────────

    /// The key of the child an `initial` names: a string, or an object whose
    /// `target` is the key (XState's `InitialTransitionConfig`). An
    /// `initial` that is the empty string is no initial to XState: the
    /// lenient entries read it as absent, the strict entry refuses it. The
    /// object form with the empty string as its target names the state with
    /// the empty key. `here` is the object that holds the `initial`.
    fn initial_key(&self, object: &'a Object, here: &Loc<'_>) -> Result<Option<&'a str>> {
        let at = here.key("initial");
        match present(object, "initial") {
            None => Ok(None),
            Some(value @ Json::String(key)) if key.is_empty() && self.strict() => {
                Err(self.invalid(&at, value))
            }
            Some(Json::String(key)) if key.is_empty() => Ok(None),
            Some(Json::String(key)) => Ok(Some(key)),
            Some(Json::Object(initial)) => match present(initial, "target") {
                Some(Json::String(key)) => Ok(Some(key)),
                Some(other) => Err(self.invalid(&at.key("target"), other)),
                None => Err(self.missing(&at, "target")),
            },
            Some(other) => Err(self.invalid(&at, other)),
        }
    }

    /// Whether history state `h` has no target of its own and its parent is
    /// a compound state whose `initial` is an object with actions.
    fn enters_an_initial_with_actions(&self, h: usize) -> bool {
        let node = &self.nodes[h];
        let own = match present(node.object, "target") {
            None => false,
            Some(Json::String(t)) => !t.is_empty(),
            Some(_) => true,
        };
        let At::Node(parent) = node.parent else {
            return false;
        };
        let holder = if self.nodes[parent].synthetic {
            self.machine
        } else {
            self.nodes[parent].object
        };
        !own && self.nodes[parent].kind == StateKind::Compound
            && matches!(
                present(holder, "initial"),
                Some(Json::Object(initial))
                    if present(initial, "actions").is_some_and(|a| !a.is_empty())
            )
    }

    /// The actions of an `initial` object held by `object` at `here`.
    fn initial_actions(&self, object: &'a Object, here: &Loc<'_>) -> Result<Vec<Action>> {
        match present(object, "initial") {
            Some(Json::Object(initial)) => {
                let at = here.key("initial");
                self.actions(get(initial, "actions"), &at.key("actions"))
            }
            _ => Ok(Vec::new()),
        }
    }

    /// The initial child of compound state `i`: its `initial` key, which
    /// XState reads as the key of a child, or else its first child in
    /// document order that is not a history state.
    fn initial_of(&self, i: usize) -> Result<CompactString> {
        let node = &self.nodes[i];
        let here = Loc::At(At::Node(i));
        let key = if node.synthetic {
            self.initial_key(self.machine, &Loc::At(At::Machine))?
        } else {
            self.initial_key(node.object, &here)?
        };
        match key {
            Some(key) => match self.child(At::Node(i), key) {
                Some(c) => Ok(self.nodes[c].id.clone()),
                None if self.strict() => Err(ScxmlError::UnknownInitial {
                    state: node.id.to_string(),
                    initial: key.to_string(),
                }),
                None => Ok(CompactString::from(key)),
            },
            None => Ok(node
                .children
                .iter()
                .find(|&&c| !matches!(self.nodes[c].kind, StateKind::History(_)))
                .or(node.children.first())
                .map(|&c| self.nodes[c].id.clone())
                .unwrap_or_default()),
        }
    }

    // ── History defaults ───────────────────────────────────────────────

    /// The default transition of history state `h`, from its `target`.
    ///
    /// XState 5 resolves the target with `getStateNodeByPath` from the
    /// history state's parent. SCXML 3.10.2 takes the default from the
    /// descendants of the parent, and for shallow history from its children,
    /// so a target outside them is refused.
    fn history_default(&self, h: usize) -> Result<Option<Transition>> {
        let node = &self.nodes[h];
        let here = Loc::At(At::Node(h));
        let at = here.key("target");
        // With a target that is null XState fails when it enters the
        // history state before a record exists; the lenient entries read it
        // as absent.
        if self.strict()
            && let Some(value @ Json::Null) = get(node.object, "target")
        {
            return Err(self.invalid(&at, value));
        }
        let Some(value) = present(node.object, "target") else {
            return self.history_default_of_parent(h);
        };
        let texts: Vec<&str> = match value {
            Json::String(t) if t.is_empty() => return self.history_default_of_parent(h),
            Json::String(t) => vec![t.as_str()],
            Json::Array(items) => items
                .iter()
                .enumerate()
                .map(|(n, item)| match item {
                    Json::String(t) => Ok(t.as_str()),
                    other => Err(self.invalid(&at.index(n), other)),
                })
                .collect::<Result<_>>()?,
            other => return Err(self.invalid(&at, other)),
        };
        // SCXML requires a history default to have a target. In XState a
        // transition into such a history state is one without a target:
        // nothing is exited and nothing entered, the parent included.
        if texts.is_empty() {
            return Err(self.invalid(&at, value));
        }
        let mut targets = Vec::with_capacity(texts.len());
        let mut resolved = Vec::with_capacity(texts.len());
        for text in texts {
            // XState resolves a history default with getStateNodeByPath from
            // the parent: an id reference that finds nothing is walked again
            // as a path, whose `#` segment is split once more.
            let found = match text.strip_prefix('#') {
                Some(reference) => self
                    .by_reference(reference)
                    .or_else(|| self.walk(node.parent, &state_path(text))),
                None => self.walk(node.parent, &state_path(text)),
            };
            let target = match found {
                Some(At::Node(i)) => Target::State(i),
                None if !self.strict() && !text.starts_with('#') => self.by_chart_id(h, 0, text)?,
                _ => return Err(self.unknown(h, 0, text)),
            };
            if let Target::State(i) = &target {
                self.refuse_history_to_history(h, *i)?;
            }
            if let (Target::State(i), At::Node(parent)) = (&target, node.parent) {
                let shallow = node.kind == StateKind::History(HistoryKind::Shallow);
                let inside = if shallow {
                    self.nodes[*i].parent == At::Node(parent)
                } else {
                    self.is_descendant(*i, parent)
                };
                if !inside {
                    return Err(ScxmlError::HistoryTargetOutsideParent {
                        state: node.id.to_string(),
                        target: text.to_string(),
                    });
                }
            }
            targets.push(self.id_of(&target));
            resolved.push(target);
        }
        if !self.strict()
            && let Some(kept) = self.drop_redundant_ancestors(&resolved, &at)
        {
            targets = kept.iter().map(|t| self.id_of(t)).collect();
            resolved = kept;
        }
        self.refuse_clashing_targets(h, None, &resolved, &at)?;
        Ok(Some(Transition {
            event: None,
            guard: None,
            targets,
            transition_type: TransitionType::External,
            actions: Vec::new(),
            delay: None,
            quorum: None,
            extensions: Vec::new(),
            children_before: 0,
        }))
    }

    /// Refuse a default of history state `h` that names the history state
    /// `target`: SCXML follows that history to its own default and never
    /// enters it (appendix D, addDescendantStatesToEnter and
    /// getEffectiveTargetStates), where XState adds the history node itself
    /// to the configuration and computes the domain from the end of the
    /// chain.
    fn refuse_history_to_history(&self, h: usize, target: usize) -> Result<()> {
        if matches!(self.nodes[target].kind, StateKind::History(_)) {
            return Err(self.mismatch(
                &Loc::At(At::Node(h)),
                Some(self.nodes[h].id.as_str()),
                None,
                XStateGap::HistoryDefault {
                    state: self.chart_id(h),
                },
            ));
        }
        Ok(())
    }

    /// The default of history state `h` without a target, as XState 5 takes
    /// it (`resolveHistoryDefaultTransition`): the initial child of a
    /// compound parent, every region of a parallel parent, and for a history
    /// state directly under the machine the machine's initial state.
    ///
    /// Bound on the strict entry at the default limits: the generated
    /// targets are counted by the limit pass among the inherited transition
    /// targets, at most 100,000 ids of at most 256 bytes.
    fn history_default_of_parent(&self, h: usize) -> Result<Option<Transition>> {
        let node = &self.nodes[h];
        let At::Node(parent) = node.parent else {
            if let Some(top) = self.initial_top {
                self.refuse_history_to_history(h, top)?;
            }
            return Ok(self.initial_top.map(|top| Transition {
                event: None,
                guard: None,
                targets: vec![self.nodes[top].id.clone()],
                transition_type: TransitionType::External,
                actions: Vec::new(),
                delay: None,
                quorum: None,
                extensions: Vec::new(),
                children_before: 0,
            }));
        };
        let targets = match self.nodes[parent].kind {
            StateKind::Compound => {
                let first = self.initial_of(parent)?;
                if let Some(&c) = self.by_chart.get(&first) {
                    self.refuse_history_to_history(h, c)?;
                }
                vec![first]
            }
            StateKind::Parallel => self.nodes[parent]
                .children
                .iter()
                .filter(|&&c| !matches!(self.nodes[c].kind, StateKind::History(_)))
                .map(|&c| self.nodes[c].id.clone())
                .collect(),
            _ => return Ok(None),
        };
        Ok(Some(Transition {
            event: None,
            guard: None,
            targets,
            transition_type: TransitionType::External,
            actions: Vec::new(),
            delay: None,
            quorum: None,
            extensions: Vec::new(),
            children_before: 0,
        }))
    }

    // ── States ─────────────────────────────────────────────────────────

    /// The chart's top-level states: each node read in the order of the
    /// nodes (a state before its children), then the children set in place
    /// from the last node to the first, so no state is built by a call per
    /// level.
    fn states(&self) -> Result<Vec<State>> {
        let mut built: Vec<Option<State>> = Vec::with_capacity(self.nodes.len());
        for i in 0..self.nodes.len() {
            built.push(Some(self.state(i)?));
        }
        for i in (0..self.nodes.len()).rev() {
            let children: Vec<State> = self.nodes[i]
                .children
                .iter()
                .filter_map(|&c| built[c].take())
                .collect();
            if let Some(state) = built[i].as_mut() {
                state.children = children;
            }
        }
        let tops: Vec<usize> = match self.nodes.first() {
            Some(n) if n.synthetic => vec![0],
            _ => self.top.clone(),
        };
        Ok(tops.iter().filter_map(|&i| built[i].take()).collect())
    }

    /// Node `i` read as a state, without its children.
    fn state(&self, i: usize) -> Result<State> {
        let node = &self.nodes[i];
        let object = node.object;
        let here = Loc::At(At::Node(i));
        let is_history = matches!(node.kind, StateKind::History(_));
        let mut transitions = Vec::new();

        // The default of a history state: one eventless transition, first.
        // A history state without a target of its own under a compound state
        // whose initial holds actions is refused: XState enters it, before a
        // record exists, through the parent's initial with its actions, and
        // the chart's default entry of a history state without a default
        // runs no initial content.
        if is_history {
            if self.enters_an_initial_with_actions(i) {
                return Err(self.mismatch(
                    &here,
                    Some(node.id.as_str()),
                    None,
                    XStateGap::HistoryDefault {
                        state: node.id.to_string(),
                    },
                ));
            }
            transitions.extend(self.history_default(i)?);
        }

        // `on`, in the order XState tries its keys (`getCandidates`): for an
        // event, the exact key, then the wildcard keys longest first, `*`
        // last. Ordering every key by the length of what it matches, an exact
        // key before a wildcard of the same length, gives that order for
        // every event; keys of one length keep the text's order.
        //
        // onDone, which XState files under the exact key
        // `xstate.done.state.<id>` (`formatTransitions`), is read as the
        // transitions of the state on its SCXML completion event, and so is
        // an `on` key that is XState's completion event of a node.
        // XState tests `onDone` and `always` for truth, so the empty string
        // is no transition there.
        let on_done = match node.kind {
            StateKind::Compound | StateKind::Parallel if !node.synthetic => {
                truthy(object, "onDone")
            }
            _ => None,
        };
        // XState never enters a history state, so its `on`, `after`, `entry`
        // and `exit` never run, and they are not read.
        let on = here.key("on");
        let mut keys: Vec<(CompactString, usize, bool, &'a Json, Option<&'a str>)> = Vec::new();
        if let (Some(value), false) = (present(object, "on"), is_history) {
            let Json::Object(entries) = value else {
                return Err(self.invalid(&on, value));
            };
            for (key, value) in entries {
                if let Some(n) = self.completion_event(key) {
                    // onDone replaces this key in XState's map of transitions.
                    if on_done.is_some() && n == i {
                        continue;
                    }
                    let event = self.done_event(n, i, &on.key(key))?;
                    keys.push((event.clone(), event.len(), false, value, Some(key)));
                    continue;
                }
                let (event, length, wildcard) = self.import_descriptor(key, i)?;
                if self.strict() {
                    self.refuse_platform_key(key, event, i)?;
                }
                keys.push((
                    CompactString::from(event),
                    length,
                    wildcard,
                    value,
                    Some(key),
                ));
            }
        }
        if let Some(value) = on_done {
            let event = self.done_event(i, i, &here.key("onDone"))?;
            keys.push((event.clone(), event.len(), false, value, None));
        }
        keys.sort_by_key(|(_, length, wildcard, _, _)| (std::cmp::Reverse(*length), *wildcard));
        for (event, _, _, value, key) in keys {
            let after_on;
            let at = match key {
                Some(key) => {
                    after_on = on.key(key);
                    &after_on
                }
                None => {
                    after_on = here.key("onDone");
                    &after_on
                }
            };
            for (raw, n) in self.raws(value, false, at)? {
                let item = at.index(n.unwrap_or(0));
                let loc = if n.is_some() { &item } else { at };
                let index = transitions.len();
                transitions.push(self.transition(
                    i,
                    index,
                    raw,
                    Some(event.as_str()),
                    None,
                    loc,
                )?);
            }
        }

        // XState never runs the transitions of a history state, its
        // `always` included, so an `always` there is not read.
        if let (Some(always), false) = (truthy(object, "always"), is_history) {
            let at = here.key("always");
            for (raw, n) in self.raws(always, false, &at)? {
                let item = at.index(n.unwrap_or(0));
                let loc = if n.is_some() { &item } else { &at };
                let index = transitions.len();
                transitions.push(self.transition(i, index, raw, None, None, loc)?);
            }
        }

        if let (Some(after), false) = (present(object, "after"), is_history) {
            let at = here.key("after");
            let Json::Object(entries) = after else {
                return Err(self.invalid(&at, after));
            };
            let mut milliseconds: HashMap<String, &str> = HashMap::new();
            for (key, value) in entries {
                let key_at = at.key(key);
                let delay = self.import_delay(key, i, &key_at)?;
                // XState gives keys of one number one event and one timer.
                if let Some(other) = milliseconds.insert(delay.clone(), key.as_str()) {
                    return Err(self.mismatch(
                        &key_at,
                        Some(node.id.as_str()),
                        None,
                        XStateGap::DelayCollision {
                            first: other.to_string(),
                            second: key.to_string(),
                        },
                    ));
                }
                for (raw, n) in self.raws(value, true, &key_at)? {
                    let item = key_at.index(n.unwrap_or(0));
                    let loc = if n.is_some() { &item } else { &key_at };
                    let index = transitions.len();
                    transitions.push(self.transition(i, index, raw, None, Some(&delay), loc)?);
                }
            }
        }

        let ((on_entry, invokes), on_exit) = if is_history {
            ((Vec::new(), Vec::new()), Vec::new())
        } else {
            (
                self.entry(get(object, "entry"), &here.key("entry"))?,
                self.actions(get(object, "exit"), &here.key("exit"))?,
            )
        };
        let (initial, initial_actions) = if node.kind == StateKind::Compound {
            let holder = if node.synthetic {
                Loc::At(At::Machine)
            } else {
                here
            };
            (
                vec![self.initial_of(i)?],
                self.initial_actions(object, &holder)?,
            )
        } else {
            (Vec::new(), Vec::new())
        };

        Ok(State {
            id: node.id.clone(),
            kind: node.kind,
            transitions,
            on_entry,
            on_exit,
            children: Vec::new(),
            initial,
            initial_actions,
            invokes,
            datamodel: Default::default(),
            donedata: Default::default(),
            extensions: Vec::new(),
        })
    }

    /// The delay of the `after` key `key` of node `n`: milliseconds as an
    /// ISO 8601 duration, or, on the lenient entries, a delay name as
    /// written.
    fn import_delay(&self, key: &str, n: usize, at: &Loc<'_>) -> Result<String> {
        let refuse = || {
            Err(self.mismatch(
                at,
                Some(self.nodes[n].id.as_str()),
                None,
                XStateGap::Delay {
                    delay: key.to_string(),
                },
            ))
        };
        if !key.is_empty() && key.bytes().all(|b| b.is_ascii_digit()) {
            return match key.parse::<u64>() {
                Ok(ms) if ms <= MAX_EXACT_MS => Ok(ms_to_iso8601(ms)),
                _ => refuse(),
            };
        }
        // A text that starts like a duration is a name to XState or a number
        // in a spelling not read here, and the chart would read it as a
        // duration. The strict entry's check reads a delay as an ISO 8601
        // duration, so it refuses a name.
        if super::export::starts_like_duration(key)
            || !super::export::is_delay_name(key)
            || self.strict()
        {
            return refuse();
        }
        Ok(key.to_string())
    }

    /// The transitions of the value of a key, of `always` or of `onDone`,
    /// standing at `at`, each with its index when the value is an array.
    fn raws(
        &self,
        value: &'a Json,
        after: bool,
        at: &Loc<'_>,
    ) -> Result<Vec<(Raw<'a>, Option<usize>)>> {
        match value {
            Json::Array(items) => items
                .iter()
                .enumerate()
                .map(|(n, item)| {
                    let loc = at.index(n);
                    match item {
                        Json::String(_) if after => self.string_in_after_array(item, &loc),
                        item => self.raw(item, &loc),
                    }
                    .map(|raw| (raw, Some(n)))
                })
                .collect(),
            other => Ok(vec![(self.raw(other, at)?, None)]),
        }
    }

    /// A string inside an array under `after`. XState takes it as a
    /// transition with no target and no action, which is then taken in place
    /// of the items after it; under `on`, `always` and `onDone` a string
    /// inside an array is a target. The lenient entries read it as XState
    /// runs it, and the strict entry refuses it: a target was meant.
    fn string_in_after_array(&self, value: &Json, at: &Loc<'_>) -> Result<Raw<'a>> {
        if self.strict() {
            return Err(self.invalid(at, value));
        }
        Ok(Raw {
            targets: Vec::new(),
            guard: None,
            actions: Vec::new(),
            reenter: false,
        })
    }

    fn raw(&self, value: &'a Json, at: &Loc<'_>) -> Result<Raw<'a>> {
        let object = match value {
            Json::String(target) => {
                return Ok(Raw {
                    targets: whole_target(target),
                    guard: None,
                    actions: Vec::new(),
                    reenter: false,
                });
            }
            Json::Object(object) => object,
            other => return Err(self.invalid(at, other)),
        };
        if self.strict() {
            // XState wraps null in an array and fails when the transition
            // runs; the lenient entries read it as absent.
            for key in ["target", "actions"] {
                if let Some(value @ Json::Null) = get(object, key) {
                    return Err(self.invalid(&at.key(key), value));
                }
            }
        }
        let target_at = at.key("target");
        let targets = match present(object, "target") {
            None => Vec::new(),
            Some(Json::String(t)) => whole_target(t),
            Some(Json::Array(items)) => items
                .iter()
                .enumerate()
                .map(|(n, item)| match item {
                    Json::String(t) => Ok(t.as_str()),
                    other => Err(self.invalid(&target_at.index(n), other)),
                })
                .collect::<Result<_>>()?,
            Some(other) => return Err(self.invalid(&target_at, other)),
        };
        let guard_at = at.key("guard");
        let guard = match present(object, "guard") {
            None => None,
            Some(Json::String(g)) => Some(g.as_str()),
            Some(Json::Object(g)) => match present(g, "type") {
                Some(Json::String(t)) => Some(t.as_str()),
                Some(other) => return Err(self.invalid(&guard_at.key("type"), other)),
                None => return Err(self.missing(&guard_at, "type")),
            },
            Some(other) => return Err(self.invalid(&guard_at, other)),
        };
        let actions = self.actions(get(object, "actions"), &at.key("actions"))?;
        let reenter = match present(object, "reenter") {
            None => false,
            Some(Json::Bool(b)) => *b,
            Some(other) => return Err(self.invalid(&at.key("reenter"), other)),
        };
        Ok(Raw {
            targets,
            guard,
            actions,
            reenter,
        })
    }

    // ── Actions ────────────────────────────────────────────────────────

    /// The actions of an action list at `at`: one action or an array.
    fn actions(&self, value: Option<&'a Json>, at: &Loc<'_>) -> Result<Vec<Action>> {
        let items: &[Json] = match value {
            None | Some(Json::Null) => &[],
            Some(Json::Array(items)) => items,
            Some(other) => std::slice::from_ref(other),
        };
        let mut actions = Vec::with_capacity(items.len());
        for (n, item) in items.iter().enumerate() {
            let one = at.index(n);
            let loc = if matches!(value, Some(Json::Array(_))) {
                &one
            } else {
                at
            };
            match self.item(item, loc, false)? {
                Read::Action(action) => actions.push(action),
                Read::Invoke(_) => return Err(self.invalid(loc, item)),
            }
        }
        Ok(actions)
    }

    /// A state's `entry` list: its actions, and the invocations written in
    /// it as `scxml.invoke`, each in its order. An action after an
    /// invocation is refused: the writers put a state's invocations after
    /// its entry actions, and XState runs the list in its order, so the
    /// action would come back before the invocation.
    fn entry(&self, value: Option<&'a Json>, at: &Loc<'_>) -> Result<(Vec<Action>, Vec<Invoke>)> {
        let items: &[Json] = match value {
            None | Some(Json::Null) => &[],
            Some(Json::Array(items)) => items,
            Some(other) => std::slice::from_ref(other),
        };
        let (mut actions, mut invokes) = (Vec::new(), Vec::new());
        for (n, item) in items.iter().enumerate() {
            let one = at.index(n);
            let loc = if matches!(value, Some(Json::Array(_))) {
                &one
            } else {
                at
            };
            match self.item(item, loc, true)? {
                Read::Action(_) if !invokes.is_empty() => return Err(self.invalid(loc, item)),
                Read::Action(action) => actions.push(action),
                Read::Invoke(invoke) => invokes.push(invoke),
            }
        }
        Ok((actions, invokes))
    }

    /// One item of an action list at `at`; `entry` says whether it stands in
    /// a state's `entry` list, the one place an invocation is read from.
    fn item(&self, value: &'a Json, at: &Loc<'_>, entry: bool) -> Result<Read> {
        let object = match value {
            Json::String(name) if name.starts_with("scxml.") => {
                return self.reserved(name, None, value, at, at, entry);
            }
            Json::String(name) => return Ok(Read::Action(Action::custom(name.as_str()))),
            Json::Object(object) => object,
            other => return Err(self.invalid(at, other)),
        };
        let name = match present(object, "type") {
            Some(Json::String(name)) => name.as_str(),
            Some(other) => return Err(self.invalid(&at.key("type"), other)),
            None => return Err(self.missing(at, "type")),
        };
        if name.starts_with("scxml.") {
            let type_at = at.key("type");
            return self.reserved(name, Some(object), value, at, &type_at, entry);
        }
        let params_at = at.key("params");
        // The chart holds a param as text and the exporter writes it back as
        // a string, and params without an entry come back as no params, so
        // XState would hand the action another value. The strict entry
        // refuses them.
        if self.strict() {
            match get(object, "params") {
                Some(value @ Json::Null) => return Err(self.invalid(&params_at, value)),
                Some(value @ Json::Object(entries)) if entries.is_empty() => {
                    return Err(self.invalid(&params_at, value));
                }
                Some(Json::Object(entries)) => {
                    if let Some((key, value)) =
                        entries.iter().find(|(_, v)| !matches!(v, Json::String(_)))
                    {
                        return Err(self.invalid(&params_at.key(key), value));
                    }
                }
                Some(value) => return Err(self.invalid(&params_at, value)),
                None => {}
            }
        }
        let params = match present(object, "params") {
            None => Vec::new(),
            Some(Json::Object(entries)) => entries
                .iter()
                .map(|(k, v)| {
                    let value = match v {
                        Json::String(s) => CompactString::from(s.as_str()),
                        other => CompactString::from(other.text()),
                    };
                    (CompactString::from(k.as_str()), value)
                })
                .collect(),
            // Params that are not an object: one param named `params` with
            // the value's JSON text (the strict entry refused them above).
            Some(other) => vec![(
                CompactString::from("params"),
                CompactString::from(other.text()),
            )],
        };
        Ok(Read::Action(Action {
            kind: ActionKind::Custom {
                name: CompactString::from(name),
                params,
            },
        }))
    }

    /// An action of the reserved form `{ type: "scxml.<kind>", params }` (see
    /// [`crate::xstate`]), read as that SCXML action, or the invocation of
    /// `scxml.invoke`. `object` is the action object, `None` for a bare
    /// name; `at` is the action and `type_at` its `type`. Every key and
    /// value of the form is checked on every entry: the form is the
    /// exporter's own.
    fn reserved(
        &self,
        name: &str,
        object: Option<&'a Object>,
        value: &'a Json,
        at: &Loc<'_>,
        type_at: &Loc<'_>,
        entry: bool,
    ) -> Result<Read> {
        let allowed: &[&str] = match name {
            "scxml.raise" => &["event"],
            "scxml.send" => &[
                "event",
                "eventexpr",
                "namelist",
                "params",
                "content",
                "target",
                "targetexpr",
                "type",
                "typeexpr",
                "id",
                "idlocation",
                "delay",
                "delayexpr",
            ],
            "scxml.assign" => &["location", "expr", "content"],
            "scxml.log" => &["label", "expr"],
            "scxml.cancel" => &["sendid", "sendidexpr"],
            "scxml.script" => &["content"],
            "scxml.foreach" => &["array", "item", "index", "actions"],
            "scxml.if" => &["branches"],
            "scxml.invoke" => &[
                "type",
                "typeexpr",
                "src",
                "srcexpr",
                "content",
                "id",
                "idlocation",
                "autoforward",
                "namelist",
                "params",
                "finalize",
            ],
            _ => {
                let name_value = match object {
                    Some(object) => get(object, "type").unwrap_or(value),
                    None => value,
                };
                return Err(self.invalid(type_at, name_value));
            }
        };
        // An invocation is read only from a state's entry list, before
        // anything it holds is read.
        if name == "scxml.invoke" && !entry {
            return Err(self.invalid(at, value));
        }
        let params_at = at.key("params");
        let written = object.and_then(|o| present(o, "params"));
        let params: &'a Object = match written {
            None => NO_PARAMS,
            Some(Json::Object(params)) => params,
            Some(other) => return Err(self.invalid(&params_at, other)),
        };
        if let Some((key, _)) = params.iter().find(|(k, _)| !allowed.contains(&k.as_str())) {
            return Err(self.unexpected(&params_at, key));
        }
        let form = Form {
            m: self,
            params,
            at: &params_at,
            without: written.is_none().then_some(at),
        };
        let kind = match name {
            "scxml.raise" => ActionKind::Raise {
                event: form.required("event")?,
            },
            "scxml.send" => {
                let message = match form.pair("event", "eventexpr")? {
                    Some(event) => {
                        form.refuse_beside("content", &["event", "eventexpr"])?;
                        SendMessage::Event {
                            event,
                            namelist: form.strings("namelist")?,
                            params: form.params("params")?,
                        }
                    }
                    None => match form.content("content")? {
                        Some(content) => {
                            form.refuse_beside("namelist", &["content"])?;
                            form.refuse_beside("params", &["content"])?;
                            SendMessage::Content(content)
                        }
                        None => return Err(form.missing("event")),
                    },
                };
                ActionKind::Send {
                    message,
                    target: form.pair("target", "targetexpr")?,
                    send_type: form.pair("type", "typeexpr")?,
                    id: form.pair("id", "idlocation")?,
                    delay: form.pair("delay", "delayexpr")?,
                }
            }
            "scxml.assign" => {
                let location = form.required("location")?;
                let value = match (form.string("expr")?, form.string("content")?) {
                    (Some(_), Some(_)) => return Err(form.second_of("expr", "content")),
                    (Some(expr), None) => Content::Expr(expr),
                    (None, Some(text)) => Content::Inline(text),
                    (None, None) => return Err(form.missing("expr")),
                };
                ActionKind::Assign { location, value }
            }
            "scxml.log" => ActionKind::Log {
                label: form.string("label")?,
                expr: form.string("expr")?,
            },
            "scxml.cancel" => match form.pair("sendid", "sendidexpr")? {
                Some(sendid) => ActionKind::Cancel { sendid },
                None => return Err(form.missing("sendid")),
            },
            "scxml.script" => ActionKind::Script {
                content: form.required("content")?,
            },
            "scxml.foreach" => ActionKind::Foreach {
                array: form.required("array")?,
                item: form.required("item")?,
                index: form.string("index")?,
                actions: form.list("actions")?,
            },
            "scxml.if" => self.if_action(&form)?,
            _ => {
                let source = match form.pair("src", "srcexpr")? {
                    Some(src) => {
                        form.refuse_beside("content", &["src", "srcexpr"])?;
                        Some(InvokeSource::Src(src))
                    }
                    None => form.content("content")?.map(InvokeSource::Content),
                };
                let data = match (get(params, "namelist"), get(params, "params")) {
                    (Some(_), Some(_)) => return Err(form.second_of("namelist", "params")),
                    (Some(_), None) => InvokeData::Namelist(form.strings("namelist")?),
                    (None, _) => InvokeData::Params(form.params("params")?),
                };
                let autoforward = match get(params, "autoforward") {
                    None => false,
                    Some(Json::Bool(b)) => *b,
                    Some(other) => return Err(self.invalid(&params_at.key("autoforward"), other)),
                };
                return Ok(Read::Invoke(Invoke {
                    id: form.pair("id", "idlocation")?,
                    invoke_type: form.pair("type", "typeexpr")?,
                    source,
                    autoforward,
                    data,
                    finalize: form.list("finalize")?,
                }));
            }
        };
        Ok(Read::Action(Action { kind }))
    }

    /// The if of the reserved form: `branches`, the if's own first, then
    /// each elseif, then the else as the last entry without `cond`.
    fn if_action(&self, form: &Form<'_, 'a>) -> Result<ActionKind> {
        let branches_at = form.at.key("branches");
        let branches = match get(form.params, "branches") {
            Some(Json::Array(branches)) => branches,
            Some(other) => return Err(self.invalid(&branches_at, other)),
            None => return Err(form.missing("branches")),
        };
        // An if has its own branch, so there is no if without one.
        if branches.is_empty() {
            return Err(self.missing(&branches_at, "cond"));
        }
        let mut read: Vec<(Option<CompactString>, Vec<Action>)> = Vec::new();
        for (n, branch) in branches.iter().enumerate() {
            let at = branches_at.index(n);
            let Json::Object(fields) = branch else {
                return Err(self.invalid(&at, branch));
            };
            if let Some((key, _)) = fields
                .iter()
                .find(|(k, _)| !matches!(k.as_str(), "cond" | "actions"))
            {
                return Err(self.unexpected(&at, key));
            }
            let cond = match get(fields, "cond") {
                None => None,
                Some(Json::String(cond)) => Some(CompactString::from(cond.as_str())),
                Some(other) => return Err(self.invalid(&at.key("cond"), other)),
            };
            // Only the last branch, the else, has no condition.
            if cond.is_none() && (n == 0 || n + 1 < branches.len()) {
                return Err(self.missing(&at, "cond"));
            }
            let actions_at = at.key("actions");
            let actions = match get(fields, "actions") {
                None => Vec::new(),
                Some(Json::Array(_)) => self.actions(get(fields, "actions"), &actions_at)?,
                Some(other) => return Err(self.invalid(&actions_at, other)),
            };
            read.push((cond, actions));
        }
        let mut read = read.into_iter();
        let (cond, actions) = read.next().unwrap_or_default();
        let mut else_ifs = Vec::new();
        let mut else_actions = None;
        for (cond, actions) in read {
            match cond {
                Some(cond) => else_ifs.push(ElseIf { cond, actions }),
                None => else_actions = Some(actions),
            }
        }
        Ok(ActionKind::If {
            cond: cond.unwrap_or_default(),
            actions,
            else_ifs,
            else_actions,
        })
    }

    // ── Transitions ────────────────────────────────────────────────────

    fn transition(
        &self,
        source: usize,
        index: usize,
        raw: Raw<'a>,
        event: Option<&str>,
        delay: Option<&str>,
        at: &Loc<'_>,
    ) -> Result<Transition> {
        let mut targets = raw
            .targets
            .iter()
            .map(|t| self.resolve(source, index, t))
            .collect::<Result<Vec<_>>>()?;
        if !self.strict()
            && let Some(kept) = self.drop_redundant_ancestors(&targets, at)
        {
            targets = kept;
        }
        self.refuse_clashing_targets(source, Some(index), &targets, at)?;
        let (targets, transition_type) = self.domain(source, index, targets, raw.reenter, at)?;
        Ok(Transition {
            event: event.map(CompactString::from),
            guard: raw.guard.map(CompactString::from),
            targets,
            transition_type,
            actions: raw.actions,
            delay: delay.map(CompactString::from),
            quorum: None,
            extensions: Vec::new(),
            children_before: 0,
        })
    }

    /// Refuse targets that XState does not enter as one configuration, or
    /// that are no legal state specification of the Recommendation (see
    /// `target_clash` in the exporter, which refuses the same charts): two
    /// targets in one compound state, and a state and a state below it in
    /// either order.
    ///
    /// The walk up from each target covers the depth limit the machine was
    /// read under. Bound on the strict entry: at most the depth limit plus
    /// three steps (23 at the default limits) for each of at most 100,000
    /// targets at the default limits.
    fn refuse_clashing_targets(
        &self,
        source: usize,
        transition: Option<usize>,
        targets: &[Target],
        at: &Loc<'_>,
    ) -> Result<()> {
        use super::export::TargetClash;
        let states: Vec<usize> = targets
            .iter()
            .filter_map(|t| match t {
                Target::State(i) => Some(*i),
                Target::Name(_) => None,
            })
            .collect();
        let clash = super::export::target_clash(
            &states,
            |i| match self.nodes[i].parent {
                At::Node(p) => Some(p),
                At::Machine => None,
            },
            |i| self.nodes[i].kind == StateKind::Parallel,
            self.limit + 1,
        );
        let (first, second) = match clash {
            None => return Ok(()),
            Some(TargetClash::Above {
                ancestor,
                descendant,
            }) => (ancestor, descendant),
            Some(TargetClash::Beside { first, second }) => (first, second),
        };
        Err(self.mismatch(
            at,
            Some(self.nodes[source].id.as_str()),
            transition,
            XStateGap::TargetSet {
                first: self.chart_id(first),
                second: self.chart_id(second),
            },
        ))
    }

    /// On the lenient entries, drop each parallel state of the list that
    /// is listed after every target below it, which those targets enter
    /// anyway, with a [`Warning::RedundantTarget`] naming it, and return the
    /// targets kept, or `None` when none is dropped. Every other list with
    /// a state and a state below it is left as it is, for the refusal of
    /// targets that follows on every entry (`TargetSet`).
    ///
    /// The Recommendation (3.11) requires a list in which no state is an
    /// ancestor of another, and the strict entry and the writers refuse
    /// one. XState enters a parallel state listed after the states below it
    /// as one configuration, the one the list without it names, so the
    /// lenient entries read such a machine as that list. Any other pair of
    /// a state and a state below it, a compound state in either order or a
    /// parallel state listed before a state below it, XState enters as two
    /// children of one compound state, which no chart runs alike, so it is
    /// refused there too. The leniency may be withdrawn in a later minor
    /// release, once SCXML's and XState's maintainers have answered how such
    /// a list is meant to run; this function, the warning and its test group
    /// are all of it.
    ///
    /// Bound: each target is walked up once, at most one step per level of
    /// the depth limit, with a map operation a step.
    fn drop_redundant_ancestors(&self, targets: &[Target], at: &Loc<'_>) -> Option<Vec<Target>> {
        let mut first: HashMap<usize, usize> = HashMap::new();
        for (position, target) in targets.iter().enumerate() {
            if let Target::State(i) = target {
                first.entry(*i).or_insert(position);
            }
        }
        // For each target that lies above another, whether every target
        // below it is listed before its first place.
        let mut after_all: HashMap<usize, bool> = HashMap::new();
        for (position, target) in targets.iter().enumerate() {
            let Target::State(i) = target else {
                continue;
            };
            let mut up = self.nodes[*i].parent;
            for _ in 0..self.limit + 2 {
                let At::Node(a) = up else {
                    break;
                };
                if let Some(&listed) = first.get(&a) {
                    *after_all.entry(a).or_insert(true) &= position < listed;
                }
                up = self.nodes[a].parent;
            }
        }
        let dropped: HashSet<usize> = after_all
            .into_iter()
            .filter(|&(a, after)| after && self.nodes[a].kind == StateKind::Parallel)
            .map(|(a, _)| a)
            .collect();
        if dropped.is_empty() {
            return None;
        }
        let mut kept = Vec::with_capacity(targets.len());
        let mut named: HashSet<usize> = HashSet::new();
        for target in targets {
            match target {
                Target::State(i) if dropped.contains(i) => {
                    if named.insert(*i) {
                        self.redundant.borrow_mut().push(Warning::RedundantTarget {
                            pointer: self.pointer(at),
                            target: self.chart_id(*i),
                        });
                    }
                }
                other => kept.push(other.clone()),
            }
        }
        Some(kept)
    }

    /// Refuse, on the strict entry, an event key in a namespace one of the
    /// two formats keeps for itself: a first token `xstate` (XState's
    /// internal events), `done` or `error` (SCXML's platform events). An
    /// `xstate` key that is the completion event of a node is read before
    /// this.
    fn refuse_platform_key(&self, key: &str, descriptor: &str, n: usize) -> Result<()> {
        let first = descriptor.split('.').next().unwrap_or("");
        if matches!(first, "xstate" | "done" | "error") {
            let here = Loc::At(At::Node(n));
            let on = here.key("on");
            return Err(self.mismatch(
                &on.key(key),
                Some(self.nodes[n].id.as_str()),
                None,
                XStateGap::PlatformEvent {
                    key: key.to_string(),
                },
            ));
        }
        Ok(())
    }

    /// Refuse a transition into a history state that XState and SCXML run
    /// apart.
    ///
    /// XState 5 computes the domain from the history's effective targets,
    /// its record or else its default (`getTransitionDomain` with
    /// `getEffectiveTargetStates`). From a source strictly inside the history
    /// state's parent, a restored state above the source gives the domain
    /// SCXML gives (both exit and enter it), but when the history can restore
    /// the source itself or a state below it (a shallow history and a source
    /// that is a child of the parent, or a deep history), XState without
    /// `reenter: true` takes the source as the domain and exits nothing,
    /// and when the restored state is the source itself runs the source's
    /// entry actions again without its exit actions, where SCXML exits and
    /// enters the source: the domain then depends on the record, which no
    /// SCXML transition follows. Otherwise the domain is the least common
    /// ancestor of the source and the restored state: the parent for
    /// shallow history, and any state between the source and the parent for
    /// deep history; a parallel one there is refused, as for every
    /// transition.
    ///
    /// Bound on the strict entry at the default limits: at most 21
    /// ancestors per target and 100,000 targets (2.1e6 steps), with the
    /// parallel-domain walk at most 21 x 21 per target (4.4e7). The strict
    /// entry never reads a history state's default here; the lenient entries
    /// resolve each default once (`default_names`).
    fn refuse_history_domain(
        &self,
        source: usize,
        index: usize,
        targets: &[Target],
        reenter: bool,
        at: &Loc<'_>,
    ) -> Result<bool> {
        let mut internal = false;
        let id = self.nodes[source].id.as_str();
        for target in targets {
            let Target::State(h) = *target else {
                continue;
            };
            let (StateKind::History(kind), At::Node(parent)) =
                (self.nodes[h].kind, self.nodes[h].parent)
            else {
                continue;
            };
            if !self.is_descendant(source, parent) {
                continue;
            }
            let restores_source =
                kind == HistoryKind::Deep || self.nodes[source].parent == At::Node(parent);
            // A deep record holds atomic states, so from a compound source it
            // is the source only as the history's default: without that, the
            // domain is the source while the restored states lie inside it
            // and their common ancestor otherwise, which is SCXML's internal
            // transition. The chart's check wants the target of an internal
            // transition below its source, so only the lenient entries take
            // this reading; the strict entry refuses the transition under its
            // XState form, without reading the default.
            let as_internal = !self.strict()
                && !reenter
                && kind == HistoryKind::Deep
                && targets.len() == 1
                && self.nodes[source].kind == StateKind::Compound
                && !self.default_names(h, source)?;
            internal |= as_internal;
            if !reenter && restores_source && !as_internal {
                return Err(self.mismatch(
                    at,
                    Some(id),
                    Some(index),
                    XStateGap::NoReenter {
                        state: id.to_string(),
                    },
                ));
            }
            let mut up = self.nodes[source].parent;
            while let At::Node(p) = up {
                let reached = p == parent || kind == HistoryKind::Deep;
                if reached && self.nodes[p].kind == StateKind::Parallel {
                    return Err(self.mismatch(
                        at,
                        Some(id),
                        Some(index),
                        XStateGap::Domain {
                            domain: self.chart_id(p),
                        },
                    ));
                }
                if p == parent {
                    break;
                }
                up = self.nodes[p].parent;
            }
        }
        Ok(internal)
    }

    /// Whether the default of history state `h` names the state `n`.
    ///
    /// The default is resolved once for each history state and kept as a
    /// set, so the transitions into one history state cost one lookup each
    /// and not the length of its default.
    fn default_names(&self, h: usize, n: usize) -> Result<bool> {
        if let Some(names) = self.defaults.borrow().get(&h) {
            return Ok(names.contains(&self.nodes[n].id));
        }
        let names: HashSet<CompactString> = self
            .history_default(h)?
            .map(|d| d.targets.into_iter().collect())
            .unwrap_or_default();
        let found = names.contains(&self.nodes[n].id);
        self.defaults.borrow_mut().insert(h, names);
        Ok(found)
    }

    /// Refuse a transition whose domain in XState is a parallel state.
    ///
    /// XState 5's domain is the least common ancestor of the source and the
    /// targets whatever its type (`findLeastCommonAncestor`): when it is a
    /// parallel state, XState exits and enters the regions but keeps the
    /// parallel state, where SCXML, whose domain skips parallel states,
    /// exits and enters it. The transitions of a history state are not run
    /// by XState and are not checked.
    fn refuse_parallel_domain(
        &self,
        source: usize,
        index: usize,
        targets: &[Target],
        at: &Loc<'_>,
    ) -> Result<()> {
        if matches!(self.nodes[source].kind, StateKind::History(_)) {
            return Ok(());
        }
        let mut up = self.nodes[source].parent;
        while let At::Node(p) = up {
            let below = targets
                .iter()
                .all(|t| matches!(t, Target::State(n) if self.is_descendant(*n, p)));
            if below {
                if self.nodes[p].kind == StateKind::Parallel {
                    let id = self.nodes[source].id.as_str();
                    return Err(self.mismatch(
                        at,
                        Some(id),
                        Some(index),
                        XStateGap::Domain {
                            domain: self.chart_id(p),
                        },
                    ));
                }
                return Ok(());
            }
            up = self.nodes[p].parent;
        }
        Ok(())
    }

    /// The SCXML form of a transition of `source` to `targets`.
    ///
    /// XState 5 (`getTransitionDomain`, `computeEntrySet`) keeps the source
    /// when every target is the source or a descendant of it and `reenter`
    /// is not true: it exits and enters only what lies below the source, and
    /// a target equal to the source enters its initial state. SCXML keeps the
    /// source only for an internal transition of a compound state to proper
    /// descendants. So such a transition becomes a targetless transition of
    /// an atomic source, an internal transition of a compound source (to its
    /// initial child when it targets itself), and is refused on a parallel
    /// source and on a compound source that targets itself and a descendant.
    fn domain(
        &self,
        source: usize,
        index: usize,
        targets: Vec<Target>,
        reenter: bool,
        at: &Loc<'_>,
    ) -> Result<(Vec<CompactString>, TransitionType)> {
        let ids: Vec<CompactString> = targets.iter().map(|t| self.id_of(t)).collect();
        if targets.is_empty() {
            return Ok((ids, TransitionType::External));
        }
        if self.refuse_history_domain(source, index, &targets, reenter, at)? {
            return Ok((ids, TransitionType::Internal));
        }
        let inside = targets.iter().all(
            |t| matches!(t, Target::State(n) if *n == source || self.is_descendant(*n, source)),
        );
        if reenter || !inside {
            self.refuse_parallel_domain(source, index, &targets, at)?;
            return Ok((ids, TransitionType::External));
        }
        let node = &self.nodes[source];
        let no_reenter = || {
            Err(self.mismatch(
                at,
                Some(node.id.as_str()),
                Some(index),
                XStateGap::NoReenter {
                    state: node.id.to_string(),
                },
            ))
        };
        match node.kind {
            StateKind::Compound => {
                let to_itself = targets
                    .iter()
                    .any(|t| matches!(t, Target::State(n) if *n == source));
                if !to_itself {
                    Ok((ids, TransitionType::Internal))
                } else if targets.len() == 1 {
                    Ok((vec![self.initial_of(source)?], TransitionType::Internal))
                } else {
                    no_reenter()
                }
            }
            StateKind::Parallel => no_reenter(),
            _ => Ok((Vec::new(), TransitionType::External)),
        }
    }
}

/// Whether `prefix` is a token prefix of `text`: equal, or followed in it by
/// a `.`; the empty text is a prefix of every text.
fn token_prefix(prefix: &str, text: &str) -> bool {
    prefix.is_empty()
        || text
            .strip_prefix(prefix)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
}

/// The params of a reserved action without `params`.
const NO_PARAMS: &Object = &[];

/// The `params` of a reserved action, read key by key.
struct Form<'m, 'a> {
    m: &'m Machine<'a>,
    params: &'a Object,
    at: &'m Loc<'m>,
    /// The action, when it has no `params` at all.
    without: Option<&'m Loc<'m>>,
}

impl<'a> Form<'_, 'a> {
    /// The string under `key`, if the params hold one.
    fn string(&self, key: &str) -> Result<Option<CompactString>> {
        match get(self.params, key) {
            None => Ok(None),
            Some(Json::String(text)) => Ok(Some(CompactString::from(text.as_str()))),
            Some(other) => Err(self.m.invalid(&self.at.key(key), other)),
        }
    }

    fn required(&self, key: &'static str) -> Result<CompactString> {
        self.string(key)?.ok_or_else(|| self.missing(key))
    }

    /// The refusal of params without `key`; an action without params lacks
    /// those, and its place is the one the input has.
    fn missing(&self, key: &'static str) -> ScxmlError {
        match self.without {
            Some(action) => self.m.missing(action, "params"),
            None => self.m.missing(self.at, key),
        }
    }

    /// The refusal of whichever of `a` and `b` comes second in the params.
    fn second_of(&self, a: &str, b: &str) -> ScxmlError {
        let second = self
            .params
            .iter()
            .filter(|(k, _)| k == a || k == b)
            .nth(1)
            .map_or(b, |(k, _)| k.as_str());
        self.m.unexpected(self.at, second)
    }

    /// The value or the expression arm of a pair of attributes.
    fn pair(&self, value: &str, expr: &str) -> Result<Option<ValueOrExpr>> {
        match (self.string(value)?, self.string(expr)?) {
            (Some(_), Some(_)) => Err(self.second_of(value, expr)),
            (Some(v), None) => Ok(Some(ValueOrExpr::Value(v))),
            (None, Some(e)) => Ok(Some(ValueOrExpr::Expr(e))),
            (None, None) => Ok(None),
        }
    }

    /// Refuse `key` beside any of `others`, a pair the model cannot hold.
    fn refuse_beside(&self, key: &str, others: &[&str]) -> Result<()> {
        if get(self.params, key).is_some()
            && let Some(other) = others.iter().find(|o| get(self.params, o).is_some())
        {
            return Err(self.second_of(key, other));
        }
        Ok(())
    }

    /// An array of strings under `key`, empty when absent.
    fn strings(&self, key: &str) -> Result<Vec<CompactString>> {
        let at = self.at.key(key);
        match get(self.params, key) {
            None => Ok(Vec::new()),
            Some(Json::Array(items)) => items
                .iter()
                .enumerate()
                .map(|(n, item)| match item {
                    Json::String(text) => Ok(CompactString::from(text.as_str())),
                    other => Err(self.m.invalid(&at.index(n), other)),
                })
                .collect(),
            Some(other) => Err(self.m.invalid(&at, other)),
        }
    }

    /// An array of params `{"name", "expr"}` or `{"name", "location"}`
    /// under `key`, empty when absent.
    fn params(&self, key: &str) -> Result<Vec<Param>> {
        let at = self.at.key(key);
        let items = match get(self.params, key) {
            None => return Ok(Vec::new()),
            Some(Json::Array(items)) => items,
            Some(other) => return Err(self.m.invalid(&at, other)),
        };
        let mut out = Vec::with_capacity(items.len());
        for (n, item) in items.iter().enumerate() {
            let one = at.index(n);
            let Json::Object(fields) = item else {
                return Err(self.m.invalid(&one, item));
            };
            let param = Form {
                m: self.m,
                params: fields,
                at: &one,
                without: None,
            };
            if let Some((k, _)) = fields
                .iter()
                .find(|(k, _)| !matches!(k.as_str(), "name" | "expr" | "location"))
            {
                return Err(self.m.unexpected(&one, k));
            }
            let name = param.required("name")?;
            let value = match (param.string("expr")?, param.string("location")?) {
                (Some(_), Some(_)) => return Err(param.second_of("expr", "location")),
                (Some(expr), None) => ParamValue::Expr(expr),
                (None, Some(location)) => ParamValue::Location(location),
                (None, None) => return Err(self.m.missing(&one, "expr")),
            };
            out.push(Param { name, value });
        }
        Ok(out)
    }

    /// The content `{"expr": ..}` or `{"text": ..}` under `key`.
    fn content(&self, key: &str) -> Result<Option<Content>> {
        let at = self.at.key(key);
        let fields = match get(self.params, key) {
            None => return Ok(None),
            Some(Json::Object(fields)) => fields,
            Some(other) => return Err(self.m.invalid(&at, other)),
        };
        if let Some((k, _)) = fields
            .iter()
            .find(|(k, _)| !matches!(k.as_str(), "expr" | "text"))
        {
            return Err(self.m.unexpected(&at, k));
        }
        let content = Form {
            m: self.m,
            params: fields,
            at: &at,
            without: None,
        };
        match (content.string("expr")?, content.string("text")?) {
            (Some(_), Some(_)) => Err(content.second_of("expr", "text")),
            (Some(expr), None) => Ok(Some(Content::Expr(expr))),
            (None, Some(text)) => Ok(Some(Content::Inline(text))),
            (None, None) => Err(self.m.missing(&at, "expr")),
        }
    }

    /// An array of actions under `key`, empty when absent.
    fn list(&self, key: &str) -> Result<Vec<Action>> {
        let at = self.at.key(key);
        match get(self.params, key) {
            None => Ok(Vec::new()),
            value @ Some(Json::Array(_)) => self.m.actions(value, &at),
            Some(other) => Err(self.m.invalid(&at, other)),
        }
    }
}

/// What an item of an action list reads as: an action, or an invocation
/// written in the reserved form `scxml.invoke`.
enum Read {
    Action(Action),
    Invoke(Invoke),
}

/// The keys on the path from the machine to a node, by token: how many
/// wildcard keys end at each trie node, and how many exact keys pass through
/// it (end there or below).
#[derive(Default)]
struct KeyCounts {
    trie: super::export::TokenTrie,
    wildcard_ends: HashMap<usize, usize>,
    exact_through: HashMap<usize, usize>,
    stars: usize,
    exact: usize,
}

impl KeyCounts {
    fn add(&mut self, base: &str, wildcard: bool, by: isize) {
        let change = |count: &mut usize| *count = count.saturating_add_signed(by);
        if base.is_empty() {
            if wildcard {
                change(&mut self.stars);
            }
            return;
        }
        step(base.len());
        if wildcard {
            let at = self.trie.insert(base);
            change(self.wildcard_ends.entry(at).or_default());
        } else {
            change(&mut self.exact);
            let mut at = 0;
            for token in base.split('.') {
                at = self.trie.node(at, token);
                change(self.exact_through.entry(at).or_default());
            }
        }
    }

    /// Whether an exact key `base` or one extending it is counted.
    fn exact_at_or_below(&self, base: &str) -> bool {
        if base.is_empty() {
            return self.exact > 0;
        }
        step(base.len());
        self.trie
            .find(base)
            .is_some_and(|at| self.exact_through.get(&at).copied().unwrap_or(0) > 0)
    }

    /// Whether a wildcard key whose part before `.*` is `base` or a token
    /// prefix of it is counted, `*` included.
    fn wildcard_at_or_above(&self, base: &str) -> bool {
        if self.stars > 0 {
            return true;
        }
        let mut at = 0;
        for token in base.split('.') {
            step(1);
            let Some(next) = self.trie.child(at, token) else {
                return false;
            };
            at = next;
            if self.wildcard_ends.get(&at).copied().unwrap_or(0) > 0 {
                return true;
            }
        }
        false
    }
}

/// The regions of a parallel state some keys were found in: the first, and
/// whether there was another.
#[derive(Clone, Copy, Default)]
struct Regions {
    first: Option<usize>,
    more: bool,
}

impl Regions {
    fn add(&mut self, region: usize) {
        match self.first {
            None => self.first = Some(region),
            Some(first) if first != region => self.more = true,
            Some(_) => {}
        }
    }

    fn other_than(&self, region: usize) -> bool {
        self.more || self.first.is_some_and(|first| first != region)
    }
}

fn ms_to_iso8601(ms: u64) -> String {
    if ms == 0 {
        return "PT0S".to_string();
    }
    let total_secs = ms / 1000;
    let remainder_ms = ms % 1000;
    let hours = total_secs / 3600;
    let minutes = (total_secs % 3600) / 60;
    let seconds = total_secs % 60;

    let mut s = String::from("PT");
    if hours > 0 {
        s.push_str(&format!("{hours}H"));
    }
    if minutes > 0 {
        s.push_str(&format!("{minutes}M"));
    }
    if seconds > 0 || remainder_ms > 0 {
        if remainder_ms > 0 {
            s.push_str(&format!("{seconds}.{remainder_ms:03}S"));
        } else {
            s.push_str(&format!("{seconds}S"));
        }
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    use super::super::export::counted;
    use super::super::json::{NUMBER_TOKEN, arbitrary_precision, number_from_map};

    /// A machine whose states `s0` to `s{levels}` nest one in the other, the
    /// deepest holding a transition whose actions nest `MAX_ACTION_DEPTH`
    /// levels of ifs below its top-level if, through the branches.
    fn nested_text(levels: usize) -> String {
        let mut action = String::from(
            r#"{"type":"scxml.if","params":{"branches":[{"cond":"c","actions":[]}]}}"#,
        );
        for _ in 0..MAX_ACTION_DEPTH {
            action = format!(
                r#"{{"type":"scxml.if","params":{{"branches":[{{"cond":"c","actions":[{action}]}}]}}}}"#
            );
        }
        let mut node =
            format!(r#"{{"on":{{"e":[{{"actions":[{action}]}},{{"target":"s{levels}"}}]}}}}"#);
        for depth in (0..levels).rev() {
            node = format!(
                r#"{{"initial":"s{}","states":{{"s{}":{node}}}}}"#,
                depth + 1,
                depth + 1
            );
        }
        format!(r#"{{"id":"m","initial":"s0","states":{{"s0":{node}}}}}"#)
    }

    #[test]
    fn reading_at_the_depth_ceiling_fits_a_small_stack() {
        use serde_json::{Map, Value};

        let levels = crate::ceiling_factor() * crate::Depth::CEILING;
        let read = std::thread::Builder::new()
            .stack_size(crate::CEILING_STACK)
            .spawn(move || {
                // States `s0` to `s{levels}`, built from the deepest out.
                let mut node = Value::Object(Map::new());
                for depth in (0..levels).rev() {
                    let child = format!("s{}", depth + 1);
                    let mut states = Map::new();
                    states.insert(child.clone(), node);
                    let mut parent = Map::new();
                    parent.insert("initial".into(), Value::String(child));
                    parent.insert("states".into(), Value::Object(states));
                    node = Value::Object(parent);
                }
                let mut states = Map::new();
                states.insert("s0".into(), node);
                let mut machine = Map::new();
                machine.insert("id".into(), Value::String("m".into()));
                machine.insert("initial".into(), Value::String("s0".into()));
                machine.insert("states".into(), Value::Object(states));

                let (tree, _) = Json::from_value(Value::Object(machine));
                let nesting = check_nesting(&tree, levels);
                let lenient =
                    convert(&tree, Mode::Lenient, levels).map(|(chart, _)| chart.states.len());
                let strict =
                    convert(&tree, Mode::Strict, levels).map(|(chart, _)| chart.states.len());
                (nesting, lenient, strict)
            })
            .expect("a thread")
            .join()
            .expect("the reader returns on a 2 MiB stack");
        eprintln!(
            "check_nesting {:?}, lenient {:?}, strict {:?}",
            read.0, read.1, read.2
        );
        assert_eq!(read.0, Ok(()));
        assert!(read.1.is_ok() && read.2.is_ok());
    }

    #[test]
    fn reading_text_at_the_depth_ceiling_fits_a_small_stack() {
        let levels = crate::ceiling_factor() * crate::Depth::CEILING;
        let json = nested_text(levels);
        let read = std::thread::Builder::new()
            .stack_size(crate::CEILING_STACK)
            .spawn(move || {
                let tree = read_text(&json, levels)?;
                let lenient =
                    convert(&tree, Mode::Lenient, levels).map(|(chart, _)| chart.states.len());
                let strict =
                    convert(&tree, Mode::Strict, levels).map(|(chart, _)| chart.states.len());
                Ok::<_, ScxmlError>((lenient, strict))
            })
            .expect("a thread")
            .join()
            .expect("the text reader returns on a 2 MiB stack");
        eprintln!("read_text and convert: {read:?}");
        let (lenient, strict) = read.expect("read_text reads the text");
        assert!(lenient.is_ok() && strict.is_ok(), "{lenient:?} {strict:?}");
    }

    #[test]
    fn the_text_bound_is_the_deepest_text_the_exporter_writes_at_the_depth_limit() {
        let levels = crate::DEFAULT_MAX_DEPTH;
        let json = nested_text(levels);
        assert_eq!(
            super::super::json::nesting_past(&json, json_nesting_bound(levels) - 1),
            Some(json_nesting_bound(levels))
        );
        assert!(read_text(&json, levels).is_ok());
        assert_eq!(json_nesting_bound(crate::DEFAULT_MAX_DEPTH), 300);
        assert_eq!(json_nesting_bound(20), 212);
        assert_eq!(json_nesting_bound(crate::Depth::CEILING), 428);
    }

    #[test]
    fn the_pointer_costs_nothing_until_a_refusal() {
        // Ten thousand siblings with keys of 256 bytes, read in full by the
        // strict entry and refused by the chart's check of what was read:
        // the counted work stays within the bytes of the input, as with no
        // pointer at all, since none is built until a refusal or a warning.
        let key = |i: usize| format!("{i:0>256}");
        let mut json = format!(r#"{{"id":"m","initial":"{}","states":{{"#, key(0));
        for i in 0..10_000 {
            if i > 0 {
                json.push(',');
            }
            json.push_str(&format!(r#""{}":{{"on":{{"go":"{}"}}}}"#, key(i), key(0)));
        }
        json.push_str("}}");
        let limits = InputLimits::default().with_max_input_bytes(json.len() + 64);
        let (result, steps) = counted(|| parse_xstate_untrusted(&json, &limits));
        assert!(
            matches!(result, Err(ScxmlError::Unreachable(_))),
            "{result:?}"
        );
        assert!(
            steps <= json.len() as u64,
            "{steps} steps for {} bytes",
            json.len()
        );
        // A refusal builds one pointer, of the place it names.
        let refused = json.replacen(r#""go":"#, r#""go go":"#, 1);
        match parse_xstate_untrusted(&refused, &limits) {
            Err(ScxmlError::XStateMismatch {
                pointer: Some(pointer),
                gap: XStateGap::EventKey { .. },
                ..
            }) => assert_eq!(pointer, format!("/states/{}/on/go go", key(0))),
            other => panic!("{other:?}"),
        }
    }

    fn siblings(n: usize, each: &str) -> String {
        let mut json = String::from(r#"{"id":"m","initial":"k0","states":{"#);
        for i in 0..n {
            if i > 0 {
                json.push(',');
            }
            json.push_str(&format!(r#""k{i}":{each}"#));
        }
        json.push_str("}}");
        json
    }

    #[test]
    fn the_strict_entry_counts_states_before_it_reads_siblings() {
        // At the default limits: a 1 MB machine of 85,000 empty siblings.
        let json = siblings(85_000, "{}");
        assert!(json.len() < InputLimits::default().max_input_bytes());
        let (result, steps) = counted(|| parse_xstate_untrusted(&json, &InputLimits::default()));
        let err = result.unwrap_err();
        assert!(
            matches!(
                err,
                ScxmlError::LimitExceeded {
                    what: Limit::States,
                    ..
                }
            ),
            "{err:?}"
        );
        // The limit pass refuses before a state is read.
        assert_eq!(steps, 0, "{steps} steps for {} bytes", json.len());
        // The lenient entry reads them all, once each.
        let (result, steps) = counted(|| parse_xstate(&json));
        assert_eq!(result.unwrap().states.len(), 85_000);
        assert!(
            steps <= json.len() as u64,
            "{steps} steps for {} bytes",
            json.len()
        );
    }

    #[test]
    fn targets_among_many_siblings_are_found_in_linear_time() {
        let work = |n: usize| {
            // Every sibling targets the last one.
            let json = siblings(n, &format!(r#"{{"on":{{"GO":"k{}"}}}}"#, n - 1));
            let (result, steps) =
                counted(|| parse_xstate_untrusted(&json, &InputLimits::default()));
            // The machine is read in full: the refusal is the chart's check
            // of what was read, for the states no transition reaches.
            let err = result.unwrap_err();
            assert!(matches!(err, ScxmlError::Unreachable(_)), "{err:?}");
            steps
        };
        // Twice the siblings, twice the counted work, and a little for the
        // longer keys.
        let (half, whole) = (work(4_500), work(9_000));
        println!("siblings that target the last: {half} steps for 4,500, {whole} for 9,000");
        assert!(
            0 < half && 10 * whole <= 22 * half,
            "{half} steps for 4,500 siblings and {whole} for 9,000"
        );
    }

    #[test]
    fn the_strict_entry_is_linear_in_the_tokens_of_a_dotted_key() {
        // Keys inside the limit, on many states, so that the passes over
        // the keys run in full: twice the tokens of a key, twice the work.
        let work = |tokens: usize| {
            let key = format!("{}x", "x.".repeat(tokens - 1));
            assert!(key.len() < IDENTIFIER_BYTES);
            let json = siblings(1_500, &format!(r#"{{"on":{{"{key}":"k0"}}}}"#));
            assert!(json.len() < InputLimits::default().max_input_bytes());
            let (result, steps) =
                counted(|| parse_xstate_untrusted(&json, &InputLimits::default()));
            // Read in full, and refused by the chart's check of what was
            // read.
            let err = result.unwrap_err();
            assert!(matches!(err, ScxmlError::Unreachable(_)), "{err:?}");
            steps
        };
        // A key of 128 tokens is as long as the limit allows.
        let (short, long) = (work(64), work(128));
        println!("keys of 64 and of 128 tokens: {short} and {long} steps");
        assert!(
            0 < short && 10 * long <= 22 * short,
            "{short} steps for keys of 64 tokens and {long} for keys of 128"
        );
    }

    // The growth of the work with the size of the input, on the counter
    // above: lookups in the token tries, path segments followed, default
    // targets compared. The counts are the same on every run and machine.

    /// `n` transitions of a compound state into a deep history state above
    /// it whose default has `n` targets.
    fn into_a_deep_history_state(n: usize) -> String {
        let into = vec![r#""h""#; n].join(",");
        let default = vec![r#""S.c""#; n].join(",");
        format!(
            r#"{{"id":"m","initial":"C","states":{{"C":{{"initial":"S","states":{{"S":{{"initial":"c","on":{{"e":[{into}]}},"states":{{"c":{{"type":"final"}}}}}},"h":{{"type":"history","history":"deep","target":[{default}]}}}}}}}}}}"#
        )
    }

    #[test]
    fn a_history_default_is_resolved_once_for_all_the_transitions_into_it() {
        // Eight times the transitions and the default targets: the work
        // grows eightfold when the default is resolved once, and
        // sixty-four-fold when it is resolved for every transition.
        let work = |n: usize| {
            let json = into_a_deep_history_state(n);
            let (result, steps) = counted(|| parse_xstate(&json));
            let chart = result.unwrap_or_else(|e| panic!("{e}"));
            assert_eq!(chart.find_state("S").unwrap().transitions.len(), n);
            steps
        };
        let (small, large) = (work(500), work(4_000));
        println!("transitions into a history state: {small} steps for 500, {large} for 4,000");
        assert!(
            0 < small && large <= 10 * small,
            "{small} steps for 500 and {large} for 4,000"
        );
    }

    #[test]
    fn to_xstate_looks_a_history_default_up_without_searching_its_targets() {
        // `n` internal transitions of a compound state into a deep history
        // state whose default names the child of the source `n` times.
        let work = |n: usize| {
            let default = Transition {
                targets: vec!["c".into(); n],
                ..Transition::eventless("c")
            };
            let into = Transition::new("e", "h").internal();
            let chart = Statechart::new(
                "C",
                vec![State::compound(
                    "C",
                    "S",
                    vec![
                        {
                            let mut s = State::history("h", HistoryKind::Deep);
                            s.transitions = vec![default];
                            s
                        },
                        {
                            let mut s = State::compound("S", "c", vec![State::final_state("c")]);
                            s.transitions = vec![into; n];
                            s
                        },
                    ],
                )],
            );
            let (result, steps) = counted(|| super::super::export::to_xstate(&chart));
            result.unwrap_or_else(|e| panic!("{e}"));
            steps
        };
        let (small, large) = (work(2_000), work(16_000));
        println!("lookups of a history default: {small} steps for 2,000, {large} for 16,000");
        assert!(
            0 < small && large <= 10 * small,
            "{small} steps for 2,000 and {large} for 16,000"
        );
    }

    #[test]
    fn to_xstate_walks_a_descriptor_once_against_the_descriptors_before_it() {
        // Two descriptors of `n` tokens that part at the last one: every
        // token prefix of the second lies on the path of the first.
        let work = |n: usize| {
            let shared = vec!["t"; n - 1].join(".");
            let chart = Statechart::new(
                "s",
                vec![
                    {
                        let mut s = State::atomic("s");
                        s.transitions = vec![
                            Transition::new(format!("{shared}.a"), "x"),
                            Transition::new(format!("{shared}.b"), "x"),
                        ];
                        s
                    },
                    State::final_state("x"),
                ],
            );
            let (result, steps) = counted(|| super::super::export::to_xstate(&chart));
            result.unwrap_or_else(|e| panic!("{e}"));
            steps
        };
        let (small, large) = (work(2_000), work(16_000));
        println!("two descriptors: {small} steps for 2,000 tokens, {large} for 16,000");
        assert!(
            0 < small && large <= 10 * small,
            "{small} steps for 2,000 and {large} for 16,000"
        );
    }

    #[test]
    fn a_state_below_parallel_states_is_compared_once_whatever_their_number() {
        // The same leaves with completion keys below one parallel state and
        // below twenty, one in the other: a pass that compares a state once
        // for each parallel state above it does several times the work.
        let work = |depth: usize| {
            let on = (0..30)
                .map(|j| format!(r#""xstate.done.state.A{j}":"""#))
                .collect::<Vec<_>>()
                .join(",");
            let done = (0..30)
                .map(|j| {
                    format!(
                        r#""n{j}{}":{{"id":"A{j}","initial":"c{j}","states":{{"c{j}":{{}}}}}}"#,
                        ".a".repeat(120)
                    )
                })
                .collect::<Vec<_>>()
                .join(",");
            let mut nest = (0..75)
                .map(|i| format!(r#""s{i}":{{"on":{{{on}}}}}"#))
                .collect::<Vec<_>>()
                .join(",");
            for k in (0..depth).rev() {
                nest = format!(r#""p{k}":{{"type":"parallel","states":{{"d{k}":{{}},{nest}}}}}"#);
            }
            let json = format!(
                r#"{{"id":"m","initial":"Z","states":{{"Z":{{"on":{{{on}}}}},{nest},{done}}}}}"#
            );
            let (result, steps) =
                counted(|| parse_xstate_untrusted(&json, &InputLimits::default()));
            // Read in full, and refused by the chart's check of what was
            // read.
            let err = result.unwrap_err();
            assert!(matches!(err, ScxmlError::Unreachable(_)), "{err:?}");
            steps
        };
        let (one, twenty) = (work(1), work(20));
        println!("keys below parallel states: {one} steps below one, {twenty} below twenty");
        assert!(
            0 < one && 2 * twenty <= 3 * one,
            "{one} steps below one parallel state and {twenty} below twenty"
        );
    }

    #[test]
    fn a_number_kept_as_text_is_read_as_a_number() {
        // serde_json with `arbitrary_precision` hands such a number over as a
        // map with one key.
        let entries = vec![(NUMBER_TOKEN.to_string(), Json::String("1.5".into()))];
        let number = number_from_map(&entries, true).unwrap();
        assert_eq!(number.text(), "1.5");
        // Without the feature the same text is an object, as it is written.
        assert!(number_from_map(&entries, false).is_none());
        // Through both text entries, in the build as it is: with the feature
        // the object is what the reader hands over for a number, so it reads
        // as the number; without it the object stays an object. A number
        // written as a number is one in both builds.
        let object = r#"{"id":"m","initial":"a","context":{"n":{"$serde_json::private::Number":"1.5"}},"states":{"a":{"type":"final"}}}"#;
        let number =
            r#"{"id":"m","initial":"a","context":{"n":1.5},"states":{"a":{"type":"final"}}}"#;
        let expected = if arbitrary_precision() {
            "1.5"
        } else {
            r#"{"$serde_json::private::Number":"1.5"}"#
        };
        let limits = InputLimits::default();
        for (json, expr) in [(object, expected), (number, "1.5")] {
            let lenient = parse_xstate(json).unwrap();
            let as_expr = Some(DataValue::Expr(expr.into()));
            assert_eq!(lenient.datamodel.items[0].value, as_expr);
            let strict = parse_xstate_untrusted(json, &limits).unwrap();
            assert_eq!(strict.datamodel.items[0].value, as_expr);
        }
    }

    #[test]
    fn ms_to_iso8601_conversions() {
        assert_eq!(ms_to_iso8601(0), "PT0S");
        assert_eq!(ms_to_iso8601(1000), "PT1S");
        assert_eq!(ms_to_iso8601(60000), "PT1M");
        assert_eq!(ms_to_iso8601(3600000), "PT1H");
        assert_eq!(ms_to_iso8601(3661000), "PT1H1M1S");
        assert_eq!(ms_to_iso8601(1500), "PT1.500S");
        assert_eq!(ms_to_iso8601(500), "PT0.500S");
    }

    #[test]
    fn parse_simple_xstate() {
        let json = r#"{
            "id": "light",
            "initial": "green",
            "states": {
                "green":  { "on": { "TIMER": "yellow" } },
                "yellow": { "on": { "TIMER": "red" } },
                "red":    { "on": { "TIMER": "green" } }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        assert_eq!(chart.name.as_deref(), Some("light"));
        assert_eq!(chart.initial, ["green"]);
        assert_eq!(chart.states.len(), 3);
    }

    #[test]
    fn parse_with_guards_and_actions() {
        let json = r#"{
            "id": "auth",
            "initial": "idle",
            "states": {
                "idle": {
                    "on": {
                        "LOGIN": {
                            "target": "checking",
                            "guard": "hasCredentials",
                            "actions": ["validateInput"]
                        }
                    }
                },
                "checking": {
                    "on": {
                        "SUCCESS": "done",
                        "FAIL": "idle"
                    },
                    "entry": ["startAuth"],
                    "exit": ["clearAuth"]
                },
                "done": { "type": "final" }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        assert_eq!(chart.states.len(), 3);

        let idle = chart.find_state("idle").unwrap();
        assert_eq!(idle.transitions.len(), 1);
        assert_eq!(idle.transitions[0].guard.as_deref(), Some("hasCredentials"));
        assert_eq!(idle.transitions[0].actions.len(), 1);

        let checking = chart.find_state("checking").unwrap();
        assert_eq!(checking.on_entry.len(), 1);
        assert_eq!(checking.on_exit.len(), 1);

        let done = chart.find_state("done").unwrap();
        assert_eq!(done.kind, StateKind::Final);
    }

    #[test]
    fn parse_parallel_state() {
        let json = r#"{
            "id": "upload",
            "initial": "processing",
            "states": {
                "processing": {
                    "type": "parallel",
                    "states": {
                        "upload": { "on": { "DONE": { "target": "complete" } } },
                        "dialog": { "on": { "CLOSE": { "target": "hidden" } } }
                    }
                }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        let proc = chart.find_state("processing").unwrap();
        assert_eq!(proc.kind, StateKind::Parallel);
        assert_eq!(proc.children.len(), 2);
    }

    #[test]
    fn parse_compound_with_initial() {
        let json = r#"{
            "id": "player",
            "initial": "playing",
            "states": {
                "playing": {
                    "initial": "normal",
                    "states": {
                        "normal": { "on": { "FF": "fast" } },
                        "fast": { "on": { "NORMAL": "normal" } }
                    }
                }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        let playing = chart.find_state("playing").unwrap();
        assert_eq!(playing.kind, StateKind::Compound);
        assert_eq!(playing.initial, ["normal"]);
        assert_eq!(playing.children.len(), 2);
    }

    #[test]
    fn parse_with_context() {
        let json = r#"{
            "id": "counter",
            "initial": "active",
            "context": { "count": 0, "label": "hello" },
            "states": {
                "active": { "on": { "INC": "active" } }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        assert_eq!(chart.datamodel.items.len(), 2);
    }

    #[test]
    fn parse_delayed_transition() {
        let json = r#"{
            "id": "timeout",
            "initial": "waiting",
            "states": {
                "waiting": {
                    "after": { "3000": "expired" }
                },
                "expired": { "type": "final" }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        let waiting = chart.find_state("waiting").unwrap();
        assert_eq!(waiting.transitions.len(), 1);
        assert_eq!(waiting.transitions[0].delay.as_deref(), Some("PT3S"));
        assert!(waiting.transitions[0].event.is_none());
    }

    #[test]
    fn parse_always_transition() {
        let json = r#"{
            "id": "router",
            "initial": "check",
            "states": {
                "check": {
                    "always": [
                        { "target": "allowed", "guard": "isAdmin" },
                        { "target": "denied" }
                    ]
                },
                "allowed": { "type": "final" },
                "denied": { "type": "final" }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        let check = chart.find_state("check").unwrap();
        assert_eq!(check.transitions.len(), 2);
        assert!(check.transitions[0].event.is_none());
        assert_eq!(check.transitions[0].guard.as_deref(), Some("isAdmin"));
    }

    #[test]
    fn parse_multiple_transitions_same_event() {
        let json = r#"{
            "id": "router",
            "initial": "idle",
            "states": {
                "idle": {
                    "on": {
                        "SUBMIT": [
                            { "target": "fast", "guard": "isPriority" },
                            { "target": "normal" }
                        ]
                    }
                },
                "fast": { "type": "final" },
                "normal": { "type": "final" }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        let idle = chart.find_state("idle").unwrap();
        assert_eq!(idle.transitions.len(), 2);
        assert_eq!(idle.transitions[0].guard.as_deref(), Some("isPriority"));
        assert!(idle.transitions[1].guard.is_none());
    }

    #[test]
    fn parse_history_state() {
        let json = r#"{
            "id": "editor",
            "initial": "editing",
            "states": {
                "editing": {
                    "initial": "idle",
                    "states": {
                        "idle": {},
                        "hist": { "type": "history", "history": "deep" }
                    }
                }
            }
        }"#;
        let chart = parse_xstate(json).unwrap();
        let hist = chart.find_state("hist").unwrap();
        assert_eq!(hist.kind, StateKind::History(HistoryKind::Deep));
    }
}
