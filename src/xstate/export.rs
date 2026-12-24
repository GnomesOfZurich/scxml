//! Convert a [`Statechart`] into XState v5 machine JSON.

use std::collections::{BTreeSet, HashMap, HashSet};

use compact_str::CompactString;

use crate::Depth;
use crate::error::{IdKind, Limit, ScxmlError, XStateGap, serde_message};
use crate::model::action::{Action, ActionKind, MAX_ACTION_DEPTH, SendMessage};
use crate::model::state::{HistoryKind, State, StateKind};
use crate::model::statechart::{Binding, Extension, Statechart};
use crate::model::transition::{Transition, TransitionType};
use crate::model::{
    Content, DataValue, DoneData, Invoke, InvokeData, InvokeSource, Param, ParamValue, ValueOrExpr,
    Visit, xml_tokens,
};
use crate::resolve::IsoDuration;

use super::types::*;

/// Export a [`Statechart`] to an XState v5 JSON string (pretty-printed).
///
/// The output is the value [`to_xstate_value`] builds, and both refuse the
/// same charts with the same error (see its rustdoc for what is written and
/// how). A chart is refused when it holds anything XState JSON cannot
/// carry, or that XState would run otherwise than SCXML. The one exception
/// is a transition's place among its state's children, which is left out
/// (see the round trip below):
/// - a state nested deeper than [`crate::DEFAULT_MAX_DEPTH`], which
///   [`crate::xstate::parse_xstate`] does not read (deeper than the
///   `max_depth` of [`to_xstate_with`]), and an action nested
///   deeper than [`crate::MAX_ACTION_DEPTH`], both refused before anything
///   else is looked at, without recursion;
/// - a transition with both an event and a delay (XState's `after` has no
///   event), or with a quorum;
/// - a delay that is neither a duration [`IsoDuration::parse`] reads, of
///   whole milliseconds, without years or months, and of at most 2^53 - 1
///   milliseconds (a week counted as 7 days, a day as 24 hours), nor a delay
///   name XState cannot read as a number (one that starts with an ASCII
///   letter, `_` or `$`, does not start with `Infinity` or like a duration,
///   and holds no `.` and no white space). A delay that starts like a
///   duration (after an optional sign, `P` or `p`, a digit, a decimal point
///   or a comma) and does not parse is refused, never written as a delay
///   name, which XState would fire at once without an implementation; this
///   also refuses the names that start with `P` (`Pause`), and `PT1,5S`;
/// - a transition whose event holds no descriptor, which matches no event,
///   and a descriptor that holds white space other than the four XML
///   characters it is split on, which the importer refuses as a key;
/// - an event descriptor with a `*` that is not the whole descriptor or its
///   last token (XState matches it as literal text); in one state, a
///   descriptor that comes before a later one it is a token prefix of
///   (XState tries the longer one first, SCXML the earlier one); a `*`
///   transition that XState can select for a delay's internal event, which
///   SCXML does not raise: one below the delayed state, one on it or above
///   it when the delay's transitions all have guards, and one in another
///   region of a parallel state the delayed state lies in;
/// - an event descriptor in a namespace that only one of the two formats
///   raises events in: a first token `error` or `xstate`, and a first token
///   `done` unless the descriptor is `done.state.<id>` for a state of the
///   chart whose id no compound or parallel state's id extends by a token;
///   a completion transition of a parallel state or of a state in a parallel
///   state, refused whatever the chart's shape, so wider than the difference
///   it guards against: XState counts a final child of a parallel state as a
///   complete region, which SCXML does not have; and a final state in a
///   parallel state. Both formats raise a parallel state's completion when
///   its last region completes, a region that is itself a parallel state
///   included, and go on to each parallel ancestor that is then complete,
///   innermost first, so a `*` transition takes those completions in the
///   same runs;
/// - a descriptor below a parallel state that can match an event a
///   descriptor on the parallel state or an ancestor matches (one base a
///   token prefix of the other, or either `*`): SCXML can select both, from
///   a region that selected nothing, where XState asks the parallel state
///   only when no region selected a transition. Targets, transition types,
///   guards and what the other regions hold are not weighed, so this is
///   wider than the difference;
/// - a history state whose default transition has actions, a guard, an
///   event, a delay or the internal type, or that has a second transition:
///   XState's history `target` holds only the states it enters, and XState
///   never runs a history state's own transitions; a history default that
///   names no target, which W3C SCXML 3.10 forbids; a history default that
///   names a history state, which SCXML follows to that state's own default
///   and XState enters as a state; a history state without a default under a
///   compound state whose default entry is a history state, for the same
///   reason; a history default outside its parent (a
///   shallow default that is not a child of the parent, or a deep one that
///   is not a descendant); and an internal transition into a deep history
///   state whose default names its source, which SCXML exits and enters,
///   where XState runs its entry actions again without its exit actions (an
///   internal transition into a deep history state is written without
///   `reenter`, one into a shallow history state with it);
/// - a transition into a deep history state from inside its parent when a
///   parallel state lies between the two, which XState enters again without
///   exiting it, where SCXML exits and enters it; a history state that is
///   no child of a state, which SCXML does not have;
/// - a transition, or the default of a history state, whose targets XState
///   does not enter as one configuration, or are no legal state
///   specification of the Recommendation (3.11): two targets in one
///   compound state (or two top-level states), and a state and a state
///   below it in either order. Targets in separate regions of a parallel
///   state and one target named twice are written in the chart's order,
///   and no target is ever added or moved;
/// - a transition with a target that names no state of the chart, with which
///   XState creates no machine and which no reader of this crate reads;
/// - a transition whose domain in XState is a parallel state: one between
///   regions of a parallel state, or an external self-transition of a
///   region, which XState runs without leaving the parallel state, where
///   SCXML leaves it and enters it again;
/// - a custom action with a repeated parameter name, and a custom action
///   whose name starts with `scxml.`, the form kept for SCXML's own actions,
///   at any depth of nesting;
/// - a data item with a `src` or inline content, an expression that is not
///   JSON, is the JSON `null` (the importer reads `null` back as no
///   expression) or nests deeper than the importer reads, and two data
///   items with one id; a data model of a state, since XState's context is
///   the machine's; the done data of a final state; the chart's script and
///   data model language;
/// - siblings whose ids JavaScript would list in another order (it lists
///   integer-like keys first, in ascending order), and a machine id (the
///   chart's name, or XState's default `(machine)`) that is also a state id;
/// - a state id XState cannot use as written: the empty id, which XState
///   reads as no id; an id that starts with `#`, which XState reads as an id
///   reference in a state value; an id that is `*` or ends in `.*`, which
///   XState reads as a wildcard in the state's own delay and completion
///   events; the id `__proto__`, a key of `states` under which XState does
///   not run the state; and, on a history state, a property name of
///   `Object.prototype` (ECMA-262, 20.1.3 and Annex B.2.2), with which XState
///   fails when the history state is entered;
/// - two states with one id, a chart initial that is not a top-level state,
///   a compound state whose default entry is not one of its children, an
///   initial list or initial actions on a state that is not compound, and
///   an initial list of more than one id, of the chart or of a state:
///   XState's `initial` names one child;
/// - a late binding, a version other than `1.0` and a namespace other than
///   the SCXML one.
///
/// A machine read by the importers and written back is not the text it was
/// read from: an exact key `a` comes back as the wildcard key `a.*`, since
/// the chart holds the SCXML descriptor `a`, which also matches `a.b`; every
/// target comes back as `#id`, a compound state gets its `initial`, and an
/// empty initial list of the chart is written as its default entry, so the
/// round trip fills the chart's initial in. A transition's place among its
/// state's children ([`Transition::children_before`]) is not written. An
/// XState state node holds its transitions apart from its `states`, so the
/// importers place every transition before the children. A transition
/// written after a child therefore reads back before the children. When it
/// is taken in one microstep with one of a state below it, the chart read
/// back runs their content in another order, and it resolves to another
/// fingerprint.
///
/// What still recurses: serde_json's serialisation of the built machine,
/// once per level of JSON, bounded by the refusals of depth and of action
/// nesting that come first, and the writing of nested actions, once per
/// level of action nesting.
///
/// ```rust
/// use scxml::xstate::{parse_xstate, to_xstate};
///
/// let json = r#"{
///   "id": "light",
///   "initial": "green",
///   "states": {
///     "green":  { "on": { "TIMER": "yellow" } },
///     "yellow": { "on": { "TIMER": "red" } },
///     "red":    { "on": { "TIMER": "green" } }
///   }
/// }"#;
///
/// let chart = parse_xstate(json).unwrap();
/// let output = to_xstate(&chart).unwrap();
/// assert!(output.contains("\"#yellow\""));
/// ```
///
/// # Refusals
///
/// In this order: the depth of the states, the nesting of the actions,
/// then the rest. Each refusal locates its place by `state` and
/// `transition` where the variant has them; `XStateMismatch` has
/// `pointer: None`.
///
/// - `XState`: a machine serde_json could not write.
/// - `DepthLimitExceeded`: the first state in document order nested deeper than [`crate::DEFAULT_MAX_DEPTH`] (than `max_depth` for [`to_xstate_with`]).
/// - `LimitExceeded::ActionNesting`: an action nested deeper than [`crate::MAX_ACTION_DEPTH`].
/// - `DuplicateStateId`: two states with one id.
/// - `DuplicateId`: two data items with one id.
/// - `EmptyStateId`: a state with the empty id.
/// - `EmptyEventDescriptor`: a transition whose event holds no descriptor.
/// - `CompoundNoInitial`: a compound state with no child to enter.
/// - `InitialNotAllowed`: an initial list or initial actions on a state that is not compound.
/// - `OrphanHistory`: a history state at the top of the chart.
/// - `HistorySeveralTransitions`: a history state with a second transition.
/// - `HistoryTransitionConditional`: a history default with an event or a guard.
/// - `HistoryTransitionWithoutTarget`: a history default that names no target.
/// - `HistoryTargetOutsideParent`: a history default outside its parent.
/// - `UnknownTarget`: a transition with a target that names no state of the chart, which XState refuses when it creates the machine.
/// - `XStateMismatch::ChartAttribute`: a late binding, a version other than `1.0` or a namespace other than SCXML's.
/// - `XStateMismatch::ChartScript`: the chart's script.
/// - `XStateMismatch::DatamodelLanguage`: the chart's data model language.
/// - `XStateMismatch::Initial`: a chart initial that is not a top-level state, a default entry that is not a child, and a second id of an initial list.
/// - `XStateMismatch::DataSrc`: a data item with a `src`.
/// - `XStateMismatch::DataValue`: a data item with inline content, or whose expression is not JSON, is `null` or nests past the bound of the reader at the depth limit (298 levels below the machine's `context` at [`crate::DEFAULT_MAX_DEPTH`]).
/// - `XStateMismatch::StateData`: a data model of a state.
/// - `XStateMismatch::DoneData`: the done data of a final state.
/// - `XStateMismatch::KeyOrder`: siblings JavaScript lists in another order.
/// - `XStateMismatch::MachineId`: a machine id that is also a state id.
/// - `XStateMismatch::UnusableId`: a state id XState cannot use as written.
/// - `XStateMismatch::Completion`: a completion descriptor of a parallel state or of a state in one, one that also takes the completion of another state, and a final state in a parallel state.
/// - `XStateMismatch::PlatformEvent`: a descriptor in a namespace only one format raises.
/// - `XStateMismatch::EventKey`: a descriptor with a misplaced `*` or with white space.
/// - `XStateMismatch::MatchOrder`: descriptors in an order XState does not follow, and a descriptor below a parallel state that can match an event one on it or above it matches.
/// - `XStateMismatch::WildcardBelowDelay`: a `*` transition below a state with a delay.
/// - `XStateMismatch::WildcardTakesDelay`: a `*` transition a delay's event can reach on or above the delayed state, or in another region.
/// - `XStateMismatch::HistoryDefault`: a history default with actions, a delay or the internal type, one that names a history state, an internal transition into a deep history state whose default names its source, a history state without a default under a compound state with initial content or whose default entry is a history state, and a history state that enters directly a compound state with initial content.
/// - `XStateMismatch::TargetSet`: targets XState does not enter as one configuration, or one of which lies below another.
/// - `XStateMismatch::Domain`: a transition with a parallel domain, into a history state as well.
/// - `XStateMismatch::EventWithDelay`: a transition with both an event and a delay.
/// - `XStateMismatch::Quorum`: a transition with a quorum.
/// - `XStateMismatch::Extension`: an extension attribute of the chart, of a state or of a transition.
/// - `XStateMismatch::Delay`: a delay XState cannot hold or that is not one.
/// - `XStateMismatch::RepeatedParam`: a custom action with a repeated parameter.
/// - `XStateMismatch::ReservedAction`: a custom action in the `scxml.` space.
/// - `LimitExceeded::Actions`: more copies of actions than 100,000, the actions `InputLimits::default()` admits in a chart. A row is written under each distinct name of its event with its actions, so the copies past its first are the names past the first times the actions, counted through if and foreach.
pub fn to_xstate(chart: &Statechart) -> crate::Result<String> {
    to_xstate_with(chart, Depth::DEFAULT)
}

/// [`to_xstate`] with `max_depth` in place of [`crate::DEFAULT_MAX_DEPTH`]:
/// the same refusals in the same order, and a state deeper than `max_depth`
/// is `DepthLimitExceeded` with that limit. Every refusal that walks the
/// states reaches `max_depth`. The bound on a data value moves with it: a
/// value may nest `2 * max_depth + 170` levels below the machine's
/// `context`, the room the reader gives it at that depth (210 at 20, 298 at
/// [`Depth::DEFAULT`], 426 at [`Depth::CEILING`]), and a deeper one is
/// `XStateMismatch::DataValue`, so below the default depth this form
/// refuses values `to_xstate` writes. The machine it writes reads back equal
/// through [`crate::xstate::parse_xstate_with`] under an `InputLimits` of
/// that depth whose byte bound admits the text:
/// `InputLimits::default().with_max_depth(max_depth)` refuses a text over
/// its default `max_input_bytes` (1 MiB) before it reads, so a larger
/// machine needs `with_max_input_bytes` of at least the text's length. At
/// [`Depth::DEFAULT`] it is `to_xstate`.
pub fn to_xstate_with(chart: &Statechart, max_depth: Depth) -> crate::Result<String> {
    let machine = build(chart, max_depth)?;
    serde_json::to_string_pretty(&machine).map_err(|e| ScxmlError::XState(serde_message(&e)))
}

/// Export a [`Statechart`] to an XState v5 machine value.
///
/// It refuses what [`to_xstate`] refuses, with the same error, and writes
/// what `to_xstate` writes as text. Every state node carries its state id
/// as `id`, and every target is written as `#id`, with each `.` and `\` of
/// the id escaped by a `\`, so that XState finds the state by its id from
/// any source. An event attribute is split on the four characters XML
/// counts as white space, as the chart reads it. An SCXML event descriptor
/// `a` (or `a.*`) is written as the key `a.*`, which XState matches against
/// `a` and every event below it as SCXML matches `a`, `*` as `*`, and a
/// descriptor list is written under each of its descriptors. The completion
/// event `done.state.<id>` of a state is written as the key
/// `xstate.done.state.<id>`, the event XState raises when that state
/// completes. States, the events of `on` and the delays of `after` are
/// written in the order of the chart. A key with one transition holds it by
/// itself, a transition with only a target as the target's text; a key with
/// several holds an array of objects, never a bare text inside the array,
/// which XState reads under `after` as a transition with no target. A
/// compound state's `initial` is its default entry, declared or not, and an
/// object `{ target, actions }` when the state has initial actions. A delay
/// is written as whole milliseconds. An external transition whose targets
/// are its own state or its descendants carries `reenter: true`, since
/// XState's default does not exit the source, and so does a transition into
/// a history state from inside the history state's parent, whose restored
/// state can be the source or a state above it; an internal transition of a
/// compound state into a deep history state is written without it (see
/// [`to_xstate`]).
///
/// A custom action is written as its name, or as `{ type, params }` with its
/// parameters as strings. An action of SCXML is written in the reserved
/// form `{ type: "scxml.<kind>", params }`, which the importers read back as
/// that action and which XState runs as one action of that name, through an
/// implementation, never running the actions it holds (see
/// [`crate::xstate`] for the form). A state's invocations are written after
/// its entry actions, each as `scxml.invoke`. The default transition of a
/// history state is written as its `target`.
///
/// # Refusals
///
/// The refusals of [`to_xstate`]. [`to_xstate_value_with`] writes under a
/// depth limit the caller gives.
pub fn to_xstate_value(chart: &Statechart) -> crate::Result<serde_json::Value> {
    to_xstate_value_with(chart, Depth::DEFAULT)
}

/// [`to_xstate_value`] with `max_depth` in place of
/// [`crate::DEFAULT_MAX_DEPTH`]: it refuses what [`to_xstate_with`] refuses
/// at `max_depth`, with the same error (a data value nested more than
/// `2 * max_depth + 170` levels below `context` included), and writes what
/// `to_xstate_with` writes as text. At [`Depth::DEFAULT`] it is
/// `to_xstate_value`.
pub fn to_xstate_value_with(
    chart: &Statechart,
    max_depth: Depth,
) -> crate::Result<serde_json::Value> {
    let machine = build(chart, max_depth)?;
    serde_json::to_value(machine).map_err(|e| ScxmlError::XState(serde_message(&e)))
}

/// The machine both writers write, after every refusal: the depth of the
/// states under `max_depth`, the nesting of the actions, then what XState
/// cannot carry.
fn build(chart: &Statechart, max_depth: Depth) -> crate::Result<XStateMachine> {
    refuse_depth(chart, max_depth.get())?;
    refuse_action_nesting(chart)?;
    let tree = Tree::of(chart, max_depth.get());
    if let Some(refusal) = unrepresentable(chart, &tree) {
        return Err(refusal);
    }
    refuse_action_copies(chart)?;
    Ok(machine(chart, &tree))
}

/// Refuse a chart whose machine would write more copies of actions than
/// the actions `InputLimits::default()` admits in a chart, 100,000. A row
/// is written once under each distinct name of its event, with its actions
/// each time, so the copies past its first grow as the names times the
/// actions, and an attribute of many names on a row of many actions would
/// write far more than the chart holds. The names and the actions are each
/// counted once, and the count stops past the bound, which `actual` then
/// reports.
fn refuse_action_copies(chart: &Statechart) -> crate::Result<()> {
    let limit = crate::parse::sanitize::InputLimits::default().max_actions();
    let mut copies = 0usize;
    for visit in chart.walk() {
        let Visit::Enter { state, .. } = visit else {
            continue;
        };
        for t in &state.transitions {
            let (Some(event), None) = (&t.event, &t.delay) else {
                continue;
            };
            let mut seen: HashSet<&str> = HashSet::new();
            let names = xml_tokens(event)
                .inspect(|_| step(1))
                .filter(|d| seen.insert(*d))
                .count();
            if names < 2 {
                continue;
            }
            copies = copies.saturating_add((names - 1).saturating_mul(actions_in(&t.actions)));
            if copies > limit {
                return Err(ScxmlError::LimitExceeded {
                    what: Limit::Actions,
                    limit,
                    actual: copies,
                });
            }
        }
    }
    Ok(())
}

/// The actions of `list`, counted through if and foreach, without recursion.
fn actions_in(list: &[Action]) -> usize {
    let mut count = 0usize;
    let mut open = vec![list];
    while let Some(list) = open.pop() {
        step(list.len());
        count = count.saturating_add(list.len());
        open.extend(list.iter().flat_map(crate::model::action::nested_lists));
    }
    count
}

/// Refuse a chart with a state deeper than `limit`, the deepest
/// [`crate::xstate::parse_xstate`] reads at its default and
/// [`crate::xstate::parse_xstate_with`] at the depth of its limits, naming
/// the first such state in document order. The walk keeps its own stack
/// and stops there.
fn refuse_depth(chart: &Statechart, limit: usize) -> crate::Result<()> {
    for visit in chart.walk() {
        if let Visit::Enter { state, depth, .. } = visit
            && depth > limit
        {
            return Err(ScxmlError::DepthLimitExceeded {
                state: state.id.to_string(),
                limit,
            });
        }
    }
    Ok(())
}

/// Refuse a chart with an action nested deeper than
/// [`crate::MAX_ACTION_DEPTH`] in any state, without recursion.
fn refuse_action_nesting(chart: &Statechart) -> crate::Result<()> {
    for visit in chart.walk() {
        if let Visit::Enter { state, .. } = visit
            && crate::model::action::action_depth_past_bound(
                crate::model::action::state_action_lists(state),
            )
            .is_some()
        {
            return Err(ScxmlError::LimitExceeded {
                what: Limit::ActionNesting,
                limit: MAX_ACTION_DEPTH,
                actual: MAX_ACTION_DEPTH + 1,
            });
        }
    }
    Ok(())
}

/// The machine of `chart`, built from the walk over its states: each node
/// is finished when the walk leaves its state, its children in order.
fn machine(chart: &Statechart, tree: &Tree<'_>) -> XStateMachine {
    let context = if chart.datamodel.items.is_empty() {
        None
    } else {
        let mut map: OrderedMap<serde_json::Value> = OrderedMap::new();
        for item in &chart.datamodel.items {
            let value = match &item.value {
                Some(DataValue::Expr(e)) => data_value(e),
                _ => serde_json::Value::Null,
            };
            map.push(item.id.to_string(), value);
        }
        Some(map)
    };

    let mut open: Vec<(String, XStateNode)> = Vec::new();
    let mut states: OrderedMap<XStateNode> = OrderedMap::new();
    for visit in chart.walk() {
        match visit {
            Visit::Enter { state, .. } => open.push((state.id.to_string(), node(state, tree))),
            Visit::Leave { .. } => {
                if let Some((id, node)) = open.pop() {
                    match open.last_mut() {
                        Some((_, parent)) => parent.states.push(id, node),
                        None => states.push(id, node),
                    }
                }
            }
        }
    }

    XStateMachine {
        id: chart
            .name
            .as_ref()
            .filter(|name| !name.is_empty())
            .map(|n| n.to_string()),
        initial: Some(crate::resolve::chart_entry(chart).to_string()),
        states,
        context,
    }
}

/// The names of the properties of `Object.prototype`, ECMA-262, 15th edition
/// (2024): section 20.1.3 (Properties of the Object Prototype Object) and
/// Annex B.2.2 (Additional Properties of the Object.prototype Object). A
/// plain object answers a lookup of any of them with the inherited value.
/// What XState does with each of them is in [`prototype_name_misuse`].
pub(crate) const OBJECT_PROTOTYPE: [&str; 12] = [
    "constructor",
    "hasOwnProperty",
    "isPrototypeOf",
    "propertyIsEnumerable",
    "toLocaleString",
    "toString",
    "valueOf",
    "__proto__",
    "__defineGetter__",
    "__defineSetter__",
    "__lookupGetter__",
    "__lookupSetter__",
];

/// What XState does wrong with `id` as the id of a state of a chart, when
/// `id` is a property name of `Object.prototype`, or `None` when XState runs
/// it as any other id. `history` says whether the state is a history state.
///
/// The exporter writes a state's id as its key under `states` and as the
/// node's `id`. Each name of [`OBJECT_PROTOTYPE`] was run in XState as a
/// state key, as a node id, as a target that names no state and as an event
/// name:
/// - the key `__proto__` is the one key under which a state does not run:
///   its transitions, delays and completion never run, a region is missing
///   from the configuration, and a history node restores nothing;
/// - as the id of a history node every name puts the machine in the error
///   status when the history state is entered;
/// - every other use runs as any other name: the eleven other names as the
///   key of a state of any kind, all twelve as the id of a state that is
///   not a history state and of the machine, and all twelve as an event
///   name.
///
/// The strict importer and the exporter both refuse by this function, so a
/// name is carried by both or refused by both.
pub(crate) fn prototype_name_misuse(id: &str, history: bool) -> Option<&'static str> {
    if id == "__proto__" {
        Some("is __proto__, a key of states under which XState does not run the state")
    } else if history && OBJECT_PROTOTYPE.contains(&id) {
        Some(
            "is a property name of Object.prototype on a history state, which fails in XState when the history state is entered",
        )
    } else {
        None
    }
}

/// Whether XState reads `id`, as the id of a node, as a wildcard: the text
/// `*`, or a text that ends in the token `*` after a `.`.
///
/// Run in XState, a node with such an id takes, with its own delayed
/// transitions and its `onDone`, the delay and completion events of every
/// node whose id the wildcard matches: a child with the id `*` takes its
/// parent's delay, and a region with the id `x.*` runs its delayed action
/// a second time for the region `x.q` beside it. A node without an `id` of
/// its own has an id that ends as its key does, so a key of that form does
/// the same. A `*` anywhere else in an id (`a*b`, `*.a`, `a.*.b`, `x.**`)
/// is literal text there.
pub(crate) fn wildcard_id(id: &str) -> bool {
    id == "*" || id.ends_with(".*")
}

/// Whether XState cannot use `id` as written as a state id (the empty id
/// is refused before, as an empty id).
///
/// - An id that starts with `#`: the exporter writes the id as the key in
///   `states`, and XState reads a key of the state value that starts with
///   `#` as an id reference when it selects transitions (stateUtils.ts
///   getStateNode, called from transitionAtomicNode, transitionCompoundNode
///   and transitionParallelNode).
/// - An id that is `*` or ends in `.*`: see [`wildcard_id`].
/// - A property name of `Object.prototype` where XState does not run it as
///   any other id: see [`prototype_name_misuse`].
fn unusable_id(id: &str, kind: StateKind) -> bool {
    id.starts_with('#')
        || wildcard_id(id)
        || prototype_name_misuse(id, matches!(kind, StateKind::History(_))).is_some()
}

/// The parent and the kind of every state the exporter writes, by id, to
/// tell where a target lies from a transition's source. The depth refusal
/// comes first, so every walk up the parents stops within the depth limit,
/// `limit`, the one the writer was given.
struct Tree<'a> {
    parent: HashMap<&'a str, &'a str>,
    kind: HashMap<&'a str, StateKind>,
    /// The targets of each history state's default, as a set: a transition
    /// into the history state asks whether the default names its source.
    /// The set is ordered, so that the comparisons a lookup makes do not
    /// depend on a hash.
    defaults: HashMap<&'a str, BTreeSet<DefaultTarget<'a>>>,
    ids: TokenTrie,
    limit: usize,
}

impl<'a> Tree<'a> {
    /// The tree of `chart`, whose states lie no deeper than `limit`.
    fn of(chart: &'a Statechart, limit: usize) -> Self {
        let mut parent = HashMap::new();
        let mut kind = HashMap::new();
        let mut defaults = HashMap::new();
        for visit in chart.walk() {
            let Visit::Enter {
                state,
                parent: above,
                ..
            } = visit
            else {
                continue;
            };
            kind.insert(state.id.as_str(), state.kind);
            if let Some(above) = above {
                parent.insert(state.id.as_str(), above.id.as_str());
            }
            if matches!(state.kind, StateKind::History(_)) {
                let targets = state.transitions.iter().flat_map(|t| &t.targets);
                defaults.insert(
                    state.id.as_str(),
                    targets.map(|x| DefaultTarget(x.as_str())).collect(),
                );
            }
        }
        // The ids of the states that raise a completion event.
        let mut ids = TokenTrie::default();
        for (id, _) in kind
            .iter()
            .filter(|(_, k)| matches!(k, StateKind::Compound | StateKind::Parallel))
        {
            ids.insert(id);
        }
        Self {
            parent,
            kind,
            defaults,
            ids,
            limit,
        }
    }

    /// The parent of history state `id` when it is a proper ancestor of
    /// `source`, with the history kind.
    fn history_parent_above(&self, id: &str, source: &str) -> Option<(&'a str, HistoryKind)> {
        let StateKind::History(kind) = *self.kind.get(id)? else {
            return None;
        };
        let parent = *self.parent.get(id)?;
        self.is_descendant(source, parent).then_some((parent, kind))
    }

    /// XState's least common ancestor of a transition: the nearest proper
    /// ancestor of `source`, of any type, of which every target is a proper
    /// descendant (`findLeastCommonAncestor`); `None` for the machine.
    fn least_common_ancestor(&self, source: &str, targets: &[CompactString]) -> Option<&'a str> {
        let mut current = source;
        for _ in 0..=self.limit {
            let up = *self.parent.get(current)?;
            if targets.iter().all(|t| self.is_descendant(t, up)) {
                return Some(up);
            }
            current = up;
        }
        None
    }

    /// Whether `id` is a proper descendant of `ancestor`. The walk up stops
    /// after as many steps as the tree has levels, so repeated ids cannot
    /// make it loop.
    fn is_descendant(&self, id: &str, ancestor: &str) -> bool {
        let mut current = id;
        for _ in 0..=self.limit {
            match self.parent.get(current) {
                Some(&up) if up == ancestor => return true,
                Some(&up) => current = up,
                None => return false,
            }
        }
        false
    }
}

#[cfg(test)]
thread_local! {
    /// The units of work of the bridge: a state read, a path segment
    /// followed, a token looked up in a trie, a default target compared.
    /// The tests bound its growth by the growth of the input.
    static STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Count `n` units of work; nothing outside the tests.
#[inline]
pub(crate) fn step(n: usize) {
    #[cfg(test)]
    STEPS.with(|steps| steps.set(steps.get() + n as u64));
    #[cfg(not(test))]
    let _ = n;
}

/// The result of `f` and the units of work spent on it.
#[cfg(test)]
pub(crate) fn counted<T>(f: impl FnOnce() -> T) -> (T, u64) {
    STEPS.with(|steps| steps.set(0));
    let result = f();
    (result, STEPS.with(|steps| steps.get()))
}

/// A target of a history state's default, as a member of the set of them.
/// Its comparisons are counted as work, so that a lookup that searches the
/// targets one by one shows in the count where the set compares a few.
#[derive(Clone, Copy)]
struct DefaultTarget<'a>(&'a str);

impl PartialEq for DefaultTarget<'_> {
    fn eq(&self, other: &Self) -> bool {
        step(1);
        self.0 == other.0
    }
}

impl Eq for DefaultTarget<'_> {}

impl PartialOrd for DefaultTarget<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for DefaultTarget<'_> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        step(1);
        self.0.cmp(other.0)
    }
}

/// A trie over the `.`-separated tokens of texts. Inserting or finding a
/// text visits each of its tokens once, so a pass over token prefixes costs
/// time linear in the length of the texts. Each distinct token is stored
/// once and an edge is keyed by the token's number, so a lookup allocates
/// nothing and an insert allocates only for a token not seen before.
#[derive(Default)]
pub(crate) struct TokenTrie {
    tokens: HashMap<Box<str>, usize>,
    edges: HashMap<(usize, usize), usize>,
    /// The number of children of each node; node 0 is the root.
    children: Vec<usize>,
}

impl TokenTrie {
    pub(crate) fn node(&mut self, at: usize, token: &str) -> usize {
        step(1);
        if self.children.is_empty() {
            self.children.push(0);
        }
        let number = match self.tokens.get(token) {
            Some(&number) => number,
            None => {
                let number = self.tokens.len();
                self.tokens.insert(token.into(), number);
                number
            }
        };
        if let Some(&next) = self.edges.get(&(at, number)) {
            return next;
        }
        let next = self.children.len();
        self.edges.insert((at, number), next);
        self.children.push(0);
        self.children[at] += 1;
        next
    }

    pub(crate) fn insert(&mut self, text: &str) -> usize {
        text.split('.').fold(0, |at, token| self.node(at, token))
    }

    pub(crate) fn child(&self, at: usize, token: &str) -> Option<usize> {
        step(1);
        let number = self.tokens.get(token)?;
        self.edges.get(&(at, *number)).copied()
    }

    pub(crate) fn find(&self, text: &str) -> Option<usize> {
        text.split('.')
            .try_fold(0, |at, token| self.child(at, token))
    }

    /// Whether some inserted text extends `text` by one token or more.
    pub(crate) fn extended(&self, text: &str) -> bool {
        self.find(text)
            .is_some_and(|n| self.children.get(n).copied().unwrap_or(0) > 0)
    }
}

/// A reference to the state `id` that XState resolves by id from any source:
/// `#` and the id, with `\` and `.` escaped by a `\`. XState 5 splits the
/// text after `#` at every unescaped `.` and reads `\` as taking the next
/// character literally (its `toStatePath`), and looks the first segment up
/// among the node ids; with both characters escaped the whole id is one
/// segment, whatever else it holds.
fn target_ref(id: &str) -> String {
    let mut out = String::with_capacity(id.len() + 1);
    out.push('#');
    for ch in id.chars() {
        if ch == '\\' || ch == '.' {
            out.push('\\');
        }
        out.push(ch);
    }
    out
}

/// Two targets of one transition that XState does not enter as one
/// configuration.
pub(crate) enum TargetClash<N> {
    /// A target and a target below it.
    Above { ancestor: N, descendant: N },
    /// Two targets in one compound state (or under the machine), neither
    /// above the other.
    Beside { first: N, second: N },
}

/// The first two of `targets` that XState does not enter as one
/// configuration, or that the Recommendation does not allow in one list,
/// if any. `parent` gives a state's parent (`None` under the machine),
/// `parallel` says whether a state is parallel, and `limit` is the depth
/// limit of the tree.
///
/// Run in XState: with two targets in one compound state, with a compound
/// state and a state below it in either order, and with a parallel state
/// listed before a state below it, XState enters two children of one
/// compound state (the state value shows one of them). Targets in separate
/// regions of a parallel state and one target named twice are entered as
/// one configuration. A parallel state listed after the targets below it
/// XState also enters as one configuration, but the Recommendation (3.11)
/// requires the targets of a transition to be a legal state specification,
/// in which no state is an ancestor of another, so a target that lies above
/// another is refused in any order. The targets are accepted when no target
/// lies above another and every compound state, and the machine, is passed
/// through by one child only on the way down to the targets.
///
/// Bound: each distinct target is walked up once, at most `limit + 2`
/// steps, with two map operations a step.
pub(crate) fn target_clash<N: Copy + Eq + std::hash::Hash>(
    targets: &[N],
    parent: impl Fn(N) -> Option<N>,
    parallel: impl Fn(N) -> bool,
    limit: usize,
) -> Option<TargetClash<N>> {
    if targets.len() < 2 {
        return None;
    }
    let mut place: HashMap<N, usize> = HashMap::new();
    for (i, target) in targets.iter().enumerate() {
        place.entry(*target).or_insert(i);
    }
    // For each compound state (`None`: the machine): the child a target was
    // reached through, and that target.
    let mut through: HashMap<Option<N>, (N, N)> = HashMap::new();
    for (i, &target) in targets.iter().enumerate() {
        if place.get(&target) != Some(&i) {
            continue;
        }
        let mut at = target;
        for _ in 0..limit + 2 {
            let up = parent(at);
            if let Some(above) = up
                && place.contains_key(&above)
            {
                return Some(TargetClash::Above {
                    ancestor: above,
                    descendant: target,
                });
            }
            if !up.is_some_and(&parallel) {
                match through.get(&up) {
                    Some(&(child, other)) if child != at => {
                        return Some(TargetClash::Beside {
                            first: other,
                            second: target,
                        });
                    }
                    Some(_) => {}
                    None => {
                        through.insert(up, (at, target));
                    }
                }
            }
            match up {
                Some(above) => at = above,
                None => break,
            }
        }
    }
    None
}

/// The first two of the targets of transition `t` that XState does not
/// enter as one configuration (see [`target_clash`]), as `(first, second)`.
fn clashing_targets(t: &Transition, tree: &Tree<'_>) -> Option<(String, String)> {
    let targets: Vec<&str> = t.targets.iter().map(|x| x.as_str()).collect();
    let clash = target_clash(
        &targets,
        |id| tree.parent.get(id).copied(),
        |id| tree.kind.get(id) == Some(&StateKind::Parallel),
        tree.limit,
    )?;
    Some(match clash {
        TargetClash::Above {
            ancestor,
            descendant,
        } => (ancestor.to_string(), descendant.to_string()),
        TargetClash::Beside { first, second } => (first.to_string(), second.to_string()),
    })
}

fn targets_of(t: &Transition) -> Option<XTarget> {
    let refs: Vec<String> = t.targets.iter().map(|id| target_ref(id)).collect();
    match <[String; 1]>::try_from(refs) {
        Ok([one]) => Some(XTarget::One(one)),
        Err(refs) if refs.is_empty() => None,
        Err(refs) => Some(XTarget::Many(refs)),
    }
}

/// Group transition items under their keys, keeping the order in which each
/// key first appears and the order of the items under a key.
fn grouped(items: Vec<(String, XTransitionItem)>) -> OrderedMap<XTransitionValue> {
    let mut keys: Vec<(String, Vec<XTransitionItem>)> = Vec::new();
    let mut index: HashMap<String, usize> = HashMap::new();
    for (key, item) in items {
        match index.get(&key) {
            Some(&at) => keys[at].1.push(item),
            None => {
                index.insert(key.clone(), keys.len());
                keys.push((key, vec![item]));
            }
        }
    }
    keys.into_iter()
        .map(|(k, v)| (k, simplify_transition_value(v)))
        .collect()
}

/// The node of `state`, without its children, which the walk adds when it
/// leaves the state. The chart passed every refusal, so every key it
/// writes is one the importers read back.
fn node(state: &State, tree: &Tree<'_>) -> XStateNode {
    let state_type = match state.kind {
        StateKind::Final => Some("final".to_string()),
        StateKind::Parallel => Some("parallel".to_string()),
        StateKind::History(_) => Some("history".to_string()),
        _ => None,
    };

    let history = match state.kind {
        StateKind::History(HistoryKind::Deep) => Some("deep".to_string()),
        StateKind::History(HistoryKind::Shallow) => Some("shallow".to_string()),
        _ => None,
    };

    // XState has no implicit initial: a compound state's default entry is
    // written, declared or not, with the initial actions when it has them.
    let initial = crate::resolve::default_entry(state).first().map(|target| {
        match state.initial_actions.as_slice() {
            [] => XInitial::Key(target.to_string()),
            actions => XInitial::Object {
                target: target.to_string(),
                actions: export_actions(actions),
            },
        }
    });

    // A history state's default transition is written as its target, when
    // the target alone says all of it.
    let (target, transitions) = match (state.kind, state.transitions.split_first()) {
        (StateKind::History(_), Some((first, rest))) if is_plain_default(first) => {
            (targets_of(first), rest)
        }
        _ => (None, state.transitions.as_slice()),
    };

    // Partition transitions into event-based, always, and after.
    let mut on: Vec<(String, XTransitionItem)> = Vec::new();
    let mut always_items: Vec<XTransitionItem> = Vec::new();
    let mut after: Vec<(String, XTransitionItem)> = Vec::new();

    for t in transitions {
        let item = export_transition_item(t, state, tree);
        if let Some(delay) = &t.delay {
            let key = delay_key(delay).unwrap_or_else(|| delay.to_string());
            after.push((key, item));
        } else if let Some(event) = &t.event {
            // A name written twice takes no event once does not, so the
            // row is written once under it.
            let mut written: HashSet<&str> = HashSet::new();
            on.extend(xml_tokens(event).filter(|d| written.insert(*d)).map(|d| {
                step(1 + t.actions.len());
                let key = descriptor_key(d, tree).unwrap_or_else(|_| d.to_string());
                (key, item.clone())
            }));
        } else {
            always_items.push(item);
        }
    }

    let always = if always_items.is_empty() {
        None
    } else {
        Some(simplify_transition_value(always_items))
    };

    XStateNode {
        id: Some(state.id.to_string()),
        initial,
        state_type,
        states: OrderedMap::new(),
        on: grouped(on),
        always,
        after: grouped(after),
        // An invocation starts after the entry actions of its macrostep, so
        // the reserved form of each follows them.
        entry: export_actions(&state.on_entry)
            .into_iter()
            .chain(state.invokes.iter().map(invoke_to_xaction))
            .collect(),
        exit: export_actions(&state.on_exit),
        history,
        target,
    }
}

/// The gap of an extension attribute, which XState has no place for.
fn extension_gap(extension: &Extension) -> XStateGap {
    XStateGap::Extension {
        name: extension.name.to_string(),
    }
}

/// A transition that an XState history node's `target` holds whole: no
/// event, guard, delay, quorum or action, at least one target, the default
/// type. Its extension attributes are refused with every transition's.
fn is_plain_default(t: &Transition) -> bool {
    let Transition {
        event,
        guard,
        targets,
        transition_type,
        actions,
        delay,
        quorum,
        extensions: _,
        children_before: _,
    } = t;
    event.is_none()
        && guard.is_none()
        && !targets.is_empty()
        && *transition_type == TransitionType::External
        && actions.is_empty()
        && delay.is_none()
        && quorum.is_none()
}

/// The refusal of the default of history state `history`, when it names a
/// history state, or a state that is not a child (shallow) or descendant
/// (deep) of the history's parent.
///
/// SCXML follows a history default that names a history state to that
/// state's own default and never enters it; XState adds the history node to
/// the configuration (stateUtils.ts addDescendantStatesToEnter) and takes
/// the domain from the end of the chain. A shallow history that restores
/// a state that is not a child of its parent breaks the rule the reenter
/// flag and the parallel-domain check rest on.
fn history_default_reach(history: &State, tree: &Tree<'_>) -> Option<ScxmlError> {
    let parent = tree.parent.get(history.id.as_str())?;
    let shallow = history.kind == StateKind::History(HistoryKind::Shallow);
    for target in history.transitions.iter().flat_map(|t| &t.targets) {
        if matches!(tree.kind.get(target.as_str()), Some(StateKind::History(_))) {
            return Some(mismatch(
                Some(history.id.as_str()),
                None,
                XStateGap::HistoryDefault {
                    state: history.id.to_string(),
                },
            ));
        }
        let inside = if shallow {
            tree.parent.get(target.as_str()) == Some(parent)
        } else {
            tree.is_descendant(target, parent)
        };
        if !inside {
            return Some(ScxmlError::HistoryTargetOutsideParent {
                state: history.id.to_string(),
                target: target.to_string(),
            });
        }
    }
    None
}

/// Whether the transition `t` of `source` is internal from a compound state.
fn internal_of_compound(t: &Transition, source: &State) -> bool {
    t.transition_type == TransitionType::Internal && source.kind == StateKind::Compound
}

/// The deep history state that the internal transition `t` of a compound
/// `source` targets outside the source, when its default names the source.
///
/// SCXML keeps the source of an internal transition only while every
/// effective target is a proper descendant of it; XState does not exit it
/// without `reenter` when every effective target is the source or below it,
/// and exits it with `reenter` (W3C SCXML getTransitionDomain; stateUtils.ts
/// getTransitionDomain). When the effective target is the source itself,
/// XState without `reenter` runs the source's entry actions again without
/// its exit actions ("enters again" below). For a history state outside the
/// source, from inside its parent, the restored states decide. The columns
/// of XState are what it ran; the column of SCXML is the standard as read:
///
/// | history | restored                          | SCXML | no reenter   | reenter |
/// |---------|-----------------------------------|-------|--------------|---------|
/// | deep    | inside the source                 | keeps | enters again | exits   |
/// | deep    | outside the source                | exits | exits        | exits   |
/// | deep    | the source (only as a default)    | exits | enters again | exits   |
/// | shallow | the source, a child of the parent | exits | enters again | exits   |
/// | shallow | another child of the parent       | exits | exits        | exits   |
///
/// A deep record holds atomic states, so it is never the compound source,
/// and a shallow default is a child of the parent (other defaults are
/// refused). So an internal transition into a deep history is written
/// without `reenter`, refused when the history's default names the source;
/// one into a shallow history is written with it. In the first row XState
/// does not exit the source and runs its entry actions again, since the
/// history adds the states between what it restores and its parent to the
/// states entered. Whether an SCXML internal transition runs them as well
/// is not decided by reading: the form is among the cases kept for the
/// comparison with the crate's interpreter.
fn internal_into_history<'t>(
    t: &'t Transition,
    source: &State,
    tree: &Tree<'_>,
) -> Option<&'t str> {
    if !internal_of_compound(t, source) {
        return None;
    }
    t.targets
        .iter()
        .find(|x| {
            tree.kind.get(x.as_str()) == Some(&StateKind::History(HistoryKind::Deep))
                && !tree.is_descendant(x, &source.id)
                && tree
                    .defaults
                    .get(x.as_str())
                    .is_some_and(|d| d.contains(&DefaultTarget(source.id.as_str())))
        })
        .map(|x| x.as_str())
}

/// `Some(true)` when the transition leaves and enters its source again under
/// SCXML while XState's default would not.
///
/// XState 5 takes the source itself as the domain of a transition whose
/// targets are all the source or its descendants, unless `reenter` is true,
/// and then exits and enters only what lies below the source. SCXML keeps
/// the source only for an internal transition of a compound source whose
/// targets are all proper descendants of it; every other transition with
/// targets exits the source when its targets lie inside it.
fn reenter_flag(t: &Transition, source: &State, tree: &Tree<'_>) -> Option<bool> {
    if t.targets.is_empty() {
        return None;
    }
    // A history target restores a state inside its parent; from a source
    // strictly inside that parent the restored state can be the source or a
    // state above it, where XState's default would not exit the source. SCXML
    // exits the source (its domain is the least common compound ancestor of
    // the source and the restored states), so the transition re-enters.
    // An internal transition of a compound source into a deep history state
    // is written without it (see internal_into_history).
    let above: Vec<HistoryKind> = t
        .targets
        .iter()
        .filter_map(|x| {
            tree.history_parent_above(x, &source.id)
                .map(|(_, kind)| kind)
        })
        .collect();
    if !above.is_empty()
        && !(internal_of_compound(t, source) && above.iter().all(|k| *k == HistoryKind::Deep))
    {
        return Some(true);
    }
    let inside = t
        .targets
        .iter()
        .all(|x| *x == source.id || tree.is_descendant(x, &source.id));
    if !inside {
        return None;
    }
    let stays = t.transition_type == TransitionType::Internal
        && source.kind == StateKind::Compound
        && t.targets.iter().all(|x| *x != source.id);
    if stays { None } else { Some(true) }
}

fn export_transition_item(t: &Transition, source: &State, tree: &Tree<'_>) -> XTransitionItem {
    let target = targets_of(t);
    let reenter = reenter_flag(t, source, tree);

    if t.guard.is_none()
        && t.actions.is_empty()
        && reenter.is_none()
        && let Some(XTarget::One(one)) = &target
    {
        return XTransitionItem::Simple(one.clone());
    }

    XTransitionItem::Object(XTransitionObject {
        target,
        guard: t.guard.as_ref().map(|g| g.to_string()),
        actions: export_actions(&t.actions),
        reenter,
    })
}

/// Simplify a list of transition items into the most compact XState form.
///
/// One item is written by itself, a bare target as a string. Every item of
/// an array is written as an object: XState takes a string inside an array
/// under `after` as a transition with no target, which is then taken in
/// place of the items after it.
fn simplify_transition_value(items: Vec<XTransitionItem>) -> XTransitionValue {
    match <[XTransitionItem; 1]>::try_from(items) {
        Ok([XTransitionItem::Simple(s)]) => XTransitionValue::Simple(s),
        Ok([XTransitionItem::Object(o)]) => XTransitionValue::Object(o),
        Err(items) => XTransitionValue::Array(
            items
                .into_iter()
                .map(|item| match item {
                    XTransitionItem::Simple(target) => XTransitionItem::Object(XTransitionObject {
                        target: Some(XTarget::One(target)),
                        guard: None,
                        actions: Vec::new(),
                        reenter: None,
                    }),
                    object => object,
                })
                .collect(),
        ),
    }
}

// ── Actions in the reserved form ───────────────────────────────────────

/// The actions of a list, each as XState holds it. Nested actions are
/// written by a call per level of action nesting, which the action refusal
/// bounds.
fn export_actions(actions: &[Action]) -> Vec<XActionValue> {
    actions.iter().map(action_to_xaction).collect()
}

/// The params of a reserved action, in the order of the form.
#[derive(Default)]
struct Params(OrderedMap<XParam>);

impl Params {
    fn text(&mut self, key: &str, value: impl AsRef<str>) {
        self.0
            .push(key.to_string(), XParam::Text(value.as_ref().to_string()));
    }

    fn option(&mut self, key: &str, value: Option<&CompactString>) {
        if let Some(value) = value {
            self.text(key, value);
        }
    }

    /// One arm of a pair of attributes: `value` for the value arm, `expr`
    /// for the expression arm.
    fn pair(&mut self, value: &str, expr: &str, field: Option<&ValueOrExpr>) {
        match field {
            Some(ValueOrExpr::Value(v)) => self.text(value, v),
            Some(ValueOrExpr::Expr(e)) => self.text(expr, e),
            None => {}
        }
    }

    fn texts(&mut self, key: &str, values: &[CompactString]) {
        self.0.push(
            key.to_string(),
            XParam::Texts(values.iter().map(|v| v.to_string()).collect()),
        );
    }

    fn params(&mut self, key: &str, params: &[Param]) {
        if params.is_empty() {
            return;
        }
        let items = params
            .iter()
            .map(|p| match &p.value {
                ParamValue::Expr(expr) => XParamItem {
                    name: p.name.to_string(),
                    expr: Some(expr.to_string()),
                    location: None,
                },
                ParamValue::Location(location) => XParamItem {
                    name: p.name.to_string(),
                    expr: None,
                    location: Some(location.to_string()),
                },
            })
            .collect();
        self.0.push(key.to_string(), XParam::Params(items));
    }

    fn content(&mut self, key: &str, content: &Content) {
        let content = match content {
            Content::Expr(expr) => XContent {
                expr: Some(expr.to_string()),
                text: None,
            },
            Content::Inline(text) => XContent {
                expr: None,
                text: Some(text.to_string()),
            },
        };
        self.0.push(key.to_string(), XParam::Content(content));
    }

    fn actions(&mut self, key: &str, actions: &[Action]) {
        if !actions.is_empty() {
            self.0
                .push(key.to_string(), XParam::Actions(export_actions(actions)));
        }
    }

    fn object(self, action_type: &str) -> XActionValue {
        XActionValue::Object(XActionObject {
            action_type: action_type.to_string(),
            params: if self.0.is_empty() {
                None
            } else {
                Some(self.0)
            },
        })
    }
}

/// The reserved form of an invocation, `scxml.invoke`: `type` or
/// `typeexpr`; `src` or `srcexpr`, or `content`; `id` or `idlocation`;
/// `autoforward` when true; `namelist` or `params`; `finalize`.
fn invoke_to_xaction(invoke: &Invoke) -> XActionValue {
    let mut params = Params::default();
    params.pair("type", "typeexpr", invoke.invoke_type.as_ref());
    match &invoke.source {
        Some(InvokeSource::Src(src)) => params.pair("src", "srcexpr", Some(src)),
        Some(InvokeSource::Content(content)) => params.content("content", content),
        None => {}
    }
    params.pair("id", "idlocation", invoke.id.as_ref());
    if invoke.autoforward {
        params.0.push("autoforward".to_string(), XParam::Flag(true));
    }
    match &invoke.data {
        InvokeData::Namelist(names) => params.texts("namelist", names),
        InvokeData::Params(list) => params.params("params", list),
    }
    params.actions("finalize", &invoke.finalize);
    params.object("scxml.invoke")
}

/// An action as XState holds it: a custom action as its name or as
/// `{ type, params }` with its parameters as strings, an action of SCXML in
/// the reserved form `{ type: "scxml.<kind>", params }`.
fn action_to_xaction(action: &Action) -> XActionValue {
    let mut params = Params::default();
    match &action.kind {
        ActionKind::Raise { event } => {
            params.text("event", event);
            params.object("scxml.raise")
        }
        ActionKind::Send {
            message,
            target,
            send_type,
            id,
            delay,
        } => {
            match message {
                SendMessage::Event {
                    event,
                    namelist,
                    params: list,
                } => {
                    params.pair("event", "eventexpr", Some(event));
                    if !namelist.is_empty() {
                        params.texts("namelist", namelist);
                    }
                    params.params("params", list);
                }
                SendMessage::Content(content) => params.content("content", content),
            }
            params.pair("target", "targetexpr", target.as_ref());
            params.pair("type", "typeexpr", send_type.as_ref());
            params.pair("id", "idlocation", id.as_ref());
            params.pair("delay", "delayexpr", delay.as_ref());
            params.object("scxml.send")
        }
        ActionKind::Assign { location, value } => {
            params.text("location", location);
            match value {
                Content::Expr(expr) => params.text("expr", expr),
                Content::Inline(text) => params.text("content", text),
            }
            params.object("scxml.assign")
        }
        ActionKind::Log { label, expr } => {
            params.option("label", label.as_ref());
            params.option("expr", expr.as_ref());
            params.object("scxml.log")
        }
        ActionKind::Cancel { sendid } => {
            params.pair("sendid", "sendidexpr", Some(sendid));
            params.object("scxml.cancel")
        }
        ActionKind::If {
            cond,
            actions,
            else_ifs,
            else_actions,
        } => {
            let mut branches = vec![XBranch {
                cond: Some(cond.to_string()),
                actions: export_actions(actions),
            }];
            branches.extend(else_ifs.iter().map(|branch| XBranch {
                cond: Some(branch.cond.to_string()),
                actions: export_actions(&branch.actions),
            }));
            if let Some(actions) = else_actions {
                branches.push(XBranch {
                    cond: None,
                    actions: export_actions(actions),
                });
            }
            params
                .0
                .push("branches".to_string(), XParam::Branches(branches));
            params.object("scxml.if")
        }
        ActionKind::Foreach {
            array,
            item,
            index,
            actions,
        } => {
            params.text("array", array);
            params.text("item", item);
            params.option("index", index.as_ref());
            params.actions("actions", actions);
            params.object("scxml.foreach")
        }
        ActionKind::Script { content } => {
            params.text("content", content);
            params.object("scxml.script")
        }
        ActionKind::Custom { name, params: own } if own.is_empty() => {
            XActionValue::Simple(name.to_string())
        }
        ActionKind::Custom { name, params: own } => {
            for (k, v) in own {
                params.text(k, v);
            }
            params.object(name)
        }
    }
}

// ── Delays ─────────────────────────────────────────────────────────────

/// The greatest whole number of milliseconds a JavaScript number holds
/// exactly (2^53 - 1).
const MAX_EXACT_MS: u128 = 9_007_199_254_740_991;

/// The `after` key that carries `delay`: its milliseconds when it is a
/// duration XState can hold exactly, the delay itself when it is a delay
/// name, and `None` when it is neither.
///
/// The duration is read by [`IsoDuration::parse`], the crate's one reading
/// of a duration, and taken as a clock interval by [`IsoDuration::fixed`],
/// which refuses years and months; a fraction of a millisecond and more
/// milliseconds than [`MAX_EXACT_MS`] are not held exactly. XState 5 reads
/// an `after` key as a number of milliseconds when JavaScript's `+key` is a
/// number, and as the name of a delay in the machine's implementations
/// otherwise. A text that starts as a duration does but that does not
/// convert is refused: written as a name, it would make a delay with no
/// implementation, which XState fires at once.
pub(crate) fn delay_key(delay: &str) -> Option<String> {
    match IsoDuration::parse(delay) {
        Ok(duration) => {
            let interval = duration.fixed().ok()?;
            let nanos = interval.subsec_nanos();
            if nanos % 1_000_000 != 0 {
                return None;
            }
            let ms = u128::from(interval.as_secs()) * 1000 + u128::from(nanos / 1_000_000);
            (ms <= MAX_EXACT_MS).then(|| ms.to_string())
        }
        Err(_) if starts_like_duration(delay) => None,
        Err(_) => is_delay_name(delay).then(|| delay.to_string()),
    }
}

/// Whether a delay text starts like a duration: after an optional sign, the
/// duration designator in either letter case, a digit, a decimal point or a
/// comma. Such a text is converted or refused in both directions; only
/// another text may be a delay name.
pub(crate) fn starts_like_duration(text: &str) -> bool {
    let rest = text.strip_prefix(['+', '-']).unwrap_or(text);
    rest.starts_with(|c: char| matches!(c, 'P' | 'p' | '.' | ',') || c.is_ascii_digit())
}

/// Whether `key` of `after` is read as the name of a delay in both
/// directions: the text starts with an ASCII letter, `_` or `$`, does not
/// start with `Infinity`, holds no `.` and no white space, and does not
/// start like a duration (see [`starts_like_duration`]), which the chart
/// would read as one. XState names a delay's internal event
/// `xstate.after.<delay>.<node id>`, so a `.` in a name could give the
/// delays of two nodes one event.
///
/// JavaScript's string-to-number conversion (ECMAScript, StringToNumber)
/// accepts optional white space around a decimal literal, a signed one,
/// `Infinity`, or a `0x`, `0o` or `0b` literal; the empty string is 0. No such
/// literal starts with a letter, `_` or `$` except `Infinity`, and white
/// space is none of them, so a key of this form is always NaN, a name. Keys
/// outside it are not all numbers; they are not read as names here.
pub(crate) fn is_delay_name(key: &str) -> bool {
    key.chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_' || c == '$')
        && !key.starts_with("Infinity")
        && !key.contains('.')
        && !key.contains(char::is_whitespace)
        && !starts_like_duration(key)
}

// ── What XState JSON cannot carry ──────────────────────────────────────

/// An export refusal of `XStateMismatch`, located in the chart.
fn mismatch(state: Option<&str>, transition: Option<usize>, gap: XStateGap) -> ScxmlError {
    ScxmlError::XStateMismatch {
        state: state.map(str::to_string),
        transition,
        pointer: None,
        gap,
    }
}

/// The first value of `chart` that XState JSON cannot carry, as its
/// refusal, or `None`. The depth and action refusals came first, under the
/// depth limit of `tree`, which every walk below reaches; the walk over the
/// states keeps its own stack, in document order.
fn unrepresentable(chart: &Statechart, tree: &Tree<'_>) -> Option<ScxmlError> {
    if let Some(found) = parallel_selection(chart, tree.limit) {
        return Some(mismatch(
            Some(found.state.as_str()),
            Some(found.transition),
            XStateGap::MatchOrder {
                first: found.first,
                second: found.second,
            },
        ));
    }
    let attribute = |attribute: &'static str, value: &str| {
        Some(mismatch(
            None,
            None,
            XStateGap::ChartAttribute {
                attribute,
                value: value.to_string(),
            },
        ))
    };
    if chart.binding != Binding::Early {
        return attribute("binding", "late");
    }
    if chart.version != "1.0" {
        return attribute("version", &chart.version);
    }
    if chart.script.is_some() {
        return Some(mismatch(None, None, XStateGap::ChartScript));
    }
    if chart.datamodel_language.is_some() {
        return Some(mismatch(None, None, XStateGap::DatamodelLanguage));
    }
    if let Some(extension) = chart.extensions.first() {
        return Some(mismatch(None, None, extension_gap(extension)));
    }
    if chart.xmlns != "http://www.w3.org/2005/07/scxml" {
        return attribute("xmlns", &chart.xmlns);
    }
    // XState's initial names one child.
    if let Some(second) = chart.initial.get(1) {
        return Some(mismatch(
            None,
            None,
            XStateGap::Initial {
                target: second.to_string(),
            },
        ));
    }
    let initial = crate::resolve::chart_entry(chart);
    if !chart.states.iter().any(|s| s.id == initial) {
        return Some(mismatch(
            None,
            None,
            XStateGap::Initial {
                target: initial.to_string(),
            },
        ));
    }

    let mut data_ids: HashSet<&str> = HashSet::new();
    // A data value lies below the machine and its `context`, and the reader
    // at the writer's depth limit reads no deeper than its bound.
    let room = super::import::json_nesting_bound(tree.limit) - 2;
    for item in &chart.datamodel.items {
        let id = item.id.to_string();
        if !data_ids.insert(item.id.as_str()) {
            return Some(ScxmlError::DuplicateId {
                kind: IdKind::Data,
                state: None,
                transition: None,
                id,
            });
        }
        let value = match &item.value {
            Some(DataValue::Src(_)) => {
                return Some(mismatch(None, None, XStateGap::DataSrc { id }));
            }
            Some(DataValue::Content(_)) => {
                return Some(mismatch(None, None, XStateGap::DataValue { id }));
            }
            Some(DataValue::Expr(expr)) => expr,
            None => continue,
        };
        let readable = super::json::nesting_past(value, room).is_none()
            && !matches!(
                super::json::read(value),
                Err(_) | Ok(super::json::Json::Null)
            );
        if !readable {
            return Some(mismatch(None, None, XStateGap::DataValue { id }));
        }
    }

    // SCXML has no history state as a child of the chart, and XState would
    // take the machine's initial state as its default: no state above it
    // tells what a transition into it exits.
    if let Some(history) = chart
        .states
        .iter()
        .find(|s| matches!(s.kind, StateKind::History(_)))
    {
        return Some(ScxmlError::OrphanHistory(history.id.to_string()));
    }
    if let Some((first, second)) = reordered_siblings(&chart.states) {
        return Some(mismatch(
            None,
            None,
            XStateGap::KeyOrder {
                first: first.to_string(),
                second: second.to_string(),
            },
        ));
    }
    // XState takes `config.id ||` its default, so an empty name is none.
    let machine_id = chart
        .name
        .as_deref()
        .filter(|name| !name.is_empty())
        .unwrap_or("(machine)");
    if tree.kind.contains_key(machine_id) {
        return Some(mismatch(
            Some(machine_id),
            None,
            XStateGap::MachineId {
                id: machine_id.to_string(),
            },
        ));
    }

    if let Some((history, _)) = history_into_initial_content(&chart.states) {
        return Some(mismatch(
            Some(history.id.as_str()),
            None,
            XStateGap::HistoryDefault {
                state: history.id.to_string(),
            },
        ));
    }
    if let Some(refusal) = delay_reach(chart) {
        return Some(refusal);
    }
    let mut ids: HashSet<&str> = HashSet::new();
    for visit in chart.walk() {
        let Visit::Enter { state, index, .. } = visit else {
            continue;
        };
        if let Some(refusal) = unrepresentable_state(state, index, tree, &mut ids) {
            return Some(refusal);
        }
    }
    None
}

/// The first value of `state` (at position `index` of the walk) that XState
/// JSON cannot carry, as its refusal; `ids` holds the ids of the states
/// before it.
fn unrepresentable_state<'a>(
    state: &'a State,
    index: usize,
    tree: &Tree<'_>,
    ids: &mut HashSet<&'a str>,
) -> Option<ScxmlError> {
    let id = state.id.as_str();
    if !ids.insert(id) {
        return Some(ScxmlError::DuplicateStateId {
            id: id.to_string(),
            index,
        });
    }
    if state.kind == StateKind::Compound {
        if let Some(second) = state.initial.get(1) {
            return Some(mismatch(
                Some(id),
                None,
                XStateGap::Initial {
                    target: second.to_string(),
                },
            ));
        }
        match crate::resolve::default_entry(state).first() {
            None => return Some(ScxmlError::CompoundNoInitial(id.to_string())),
            Some(entry) if !state.children.iter().any(|c| c.id == *entry) => {
                return Some(mismatch(
                    Some(id),
                    None,
                    XStateGap::Initial {
                        target: entry.to_string(),
                    },
                ));
            }
            Some(_) => {}
        }
        // XState enters a history node without a target, before a record
        // exists, through its parent's initial with the initial's actions;
        // the chart's default entry of a history state without a default
        // runs no initial content, and passes over an initial that is a
        // history state, which XState enters as a state.
        let enters_history = crate::resolve::default_entry(state)
            .iter()
            .any(|entry| matches!(tree.kind.get(entry.as_str()), Some(StateKind::History(_))));
        if (enters_history || !state.initial_actions.is_empty())
            && let Some(history) = state
                .children
                .iter()
                .find(|c| matches!(c.kind, StateKind::History(_)) && c.transitions.is_empty())
        {
            return Some(mismatch(
                Some(history.id.as_str()),
                None,
                XStateGap::HistoryDefault {
                    state: history.id.to_string(),
                },
            ));
        }
    } else if !state.initial.is_empty() || !state.initial_actions.is_empty() {
        return Some(ScxmlError::InitialNotAllowed(id.to_string()));
    }
    if let Some((first, second)) = reordered_siblings(&state.children) {
        return Some(mismatch(
            Some(id),
            None,
            XStateGap::KeyOrder {
                first: first.to_string(),
                second: second.to_string(),
            },
        ));
    }
    if id.is_empty() {
        return Some(ScxmlError::EmptyStateId { index });
    }
    if unusable_id(id, state.kind) {
        return Some(mismatch(
            Some(id),
            None,
            XStateGap::UnusableId { id: id.to_string() },
        ));
    }
    if state.kind == StateKind::Parallel
        && state.children.iter().any(|c| c.kind == StateKind::Final)
    {
        return Some(mismatch(
            Some(id),
            None,
            XStateGap::Completion {
                state: id.to_string(),
            },
        ));
    }
    if matches!(state.kind, StateKind::History(_)) {
        match state.transitions.as_slice() {
            [] => {}
            [only] if is_plain_default(only) => {}
            [_, _, ..] => return Some(ScxmlError::HistorySeveralTransitions(id.to_string())),
            [only] if only.event.is_some() || only.guard.is_some() => {
                return Some(ScxmlError::HistoryTransitionConditional(id.to_string()));
            }
            [only] if only.targets.is_empty() => {
                return Some(ScxmlError::HistoryTransitionWithoutTarget(id.to_string()));
            }
            [_] => {
                return Some(mismatch(
                    Some(id),
                    None,
                    XStateGap::HistoryDefault {
                        state: id.to_string(),
                    },
                ));
            }
        }
        if let Some(refusal) = history_default_reach(state, tree) {
            return Some(refusal);
        }
    }
    if let Some(item) = state.datamodel.items.first() {
        return Some(mismatch(
            Some(id),
            None,
            XStateGap::StateData {
                id: item.id.to_string(),
            },
        ));
    }
    if state.donedata != DoneData::default() {
        return Some(mismatch(
            Some(id),
            None,
            XStateGap::DoneData {
                state: id.to_string(),
            },
        ));
    }
    if let Some(extension) = state.extensions.first() {
        return Some(mismatch(Some(id), None, extension_gap(extension)));
    }
    if let Some(refusal) = unrepresentable_events(state, tree) {
        return Some(refusal);
    }
    for (n, t) in state.transitions.iter().enumerate() {
        let at = |gap| Some(mismatch(Some(id), Some(n), gap));
        let known = |target: &&CompactString| tree.kind.contains_key(target.as_str());
        if let Some(target) = t.targets.iter().find(|target| !known(target)) {
            return Some(ScxmlError::UnknownTarget {
                state: id.to_string(),
                transition: n,
                target: target.to_string(),
            });
        }
        if let Some((first, second)) = clashing_targets(t, tree) {
            return at(XStateGap::TargetSet { first, second });
        }
        if let Some(history) = internal_into_history(t, state, tree) {
            return at(XStateGap::HistoryDefault {
                state: history.to_string(),
            });
        }
        if let Some(domain) = parallel_domain(t, state, tree) {
            return at(XStateGap::Domain {
                domain: domain.to_string(),
            });
        }
        if t.event.is_some() && t.delay.is_some() {
            return at(XStateGap::EventWithDelay);
        }
        if t.quorum.is_some() {
            return at(XStateGap::Quorum);
        }
        if let Some(extension) = t.extensions.first() {
            return at(extension_gap(extension));
        }
        if let Some(delay) = &t.delay
            && delay_key(delay).is_none()
        {
            return at(XStateGap::Delay {
                delay: delay.to_string(),
            });
        }
    }
    let lists = [
        (None, state.on_entry.as_slice()),
        (None, state.on_exit.as_slice()),
    ]
    .into_iter()
    .chain([(None, state.initial_actions.as_slice())])
    .chain(
        state
            .transitions
            .iter()
            .enumerate()
            .map(|(n, t)| (Some(n), t.actions.as_slice())),
    )
    .chain(state.invokes.iter().map(|i| (None, i.finalize.as_slice())));
    for (transition, list) in lists {
        if let Some(gap) = unrepresentable_actions(list) {
            return Some(mismatch(Some(id), transition, gap));
        }
    }
    None
}

/// The first custom action in `list`, or in the actions it holds at any
/// depth, that XState JSON cannot carry: a name in the `scxml.` space,
/// which the reserved form keeps for SCXML's own actions, or a repeated
/// parameter name. The walk keeps its own stack.
fn unrepresentable_actions(list: &[Action]) -> Option<XStateGap> {
    let mut stack: Vec<&Action> = list.iter().rev().collect();
    while let Some(action) = stack.pop() {
        match &action.kind {
            ActionKind::Custom { name, .. } if name.starts_with("scxml.") => {
                return Some(XStateGap::ReservedAction {
                    name: name.to_string(),
                });
            }
            ActionKind::Custom { name, params } => {
                let mut seen: HashSet<&str> = HashSet::new();
                if let Some((k, _)) = params.iter().find(|(k, _)| !seen.insert(k.as_str())) {
                    return Some(XStateGap::RepeatedParam {
                        action: name.to_string(),
                        param: k.to_string(),
                    });
                }
            }
            ActionKind::If {
                actions,
                else_ifs,
                else_actions,
                ..
            } => {
                let inner = actions
                    .iter()
                    .chain(else_ifs.iter().flat_map(|branch| &branch.actions))
                    .chain(else_actions.iter().flatten());
                let inner: Vec<&Action> = inner.collect();
                stack.extend(inner.into_iter().rev());
            }
            ActionKind::Foreach { actions, .. } => stack.extend(actions.iter().rev()),
            _ => {}
        }
    }
    None
}

/// The value of a data item's expression for the machine's `context`. The
/// expression was checked to nest within the reader's bound and to read, so
/// the crate's reader reads it again, with a stack of its own, and the value
/// is built from its tree: an object is written with the keys it was read
/// with, whichever features of serde_json the build turns on (see
/// `Json::to_value`).
fn data_value(expr: &str) -> serde_json::Value {
    super::json::read(expr).map_or(serde_json::Value::Null, |tree| tree.to_value())
}

/// Whether `id` is an integer-like key, which JavaScript lists before every
/// other key of an object, in ascending order: a canonical array index, `0`
/// or a decimal without a leading zero, at most 4294967294 (ECMAScript,
/// array index and OrdinaryOwnPropertyKeys).
pub(crate) fn is_array_index(id: &str) -> bool {
    let canonical = id == "0" || (!id.starts_with('0') && !id.is_empty());
    canonical
        && id.bytes().all(|b| b.is_ascii_digit())
        && id.parse::<u64>().is_ok_and(|n| n <= 4_294_967_294)
}

/// The order in which JavaScript lists the keys `ids` of one object, as
/// indices into `ids`: integer-like keys first, ascending, then the others
/// as given.
pub(crate) fn javascript_order_indices<T: AsRef<str>>(ids: &[T]) -> Vec<usize> {
    let mut integers: Vec<(u64, usize)> = ids
        .iter()
        .enumerate()
        .filter(|(_, id)| is_array_index(id.as_ref()))
        .map(|(i, id)| (id.as_ref().parse::<u64>().unwrap_or(u64::MAX), i))
        .collect();
    integers.sort_unstable();
    let mut order: Vec<usize> = integers.into_iter().map(|(_, i)| i).collect();
    order.extend((0..ids.len()).filter(|&i| !is_array_index(ids[i].as_ref())));
    order
}

/// The keys `ids` in the order JavaScript lists them.
pub(crate) fn javascript_order<T: AsRef<str>>(ids: &[T]) -> Vec<&T> {
    javascript_order_indices(ids)
        .into_iter()
        .map(|i| &ids[i])
        .collect()
}

/// The first two children of a state, or of the machine, whose order
/// XState would change, as `(written first, listed first)`.
fn reordered_siblings(states: &[State]) -> Option<(&str, &str)> {
    let ids: Vec<&str> = states.iter().map(|s| s.id.as_str()).collect();
    let order = javascript_order(&ids);
    ids.iter()
        .zip(order)
        .find(|(a, b)| a != b)
        .map(|(a, b)| (*a, *b))
}

/// The XState key of one SCXML event descriptor: `*` stays, and any other
/// descriptor `a`, `a.` or `a.*` becomes the wildcard key `a.*`, which XState
/// 5 matches against `a`, `a.b`, `a.b.c` as SCXML matches `a` (its
/// `matchesEventDescriptor`). A `*` anywhere else matches only its literal
/// text in XState, and is refused with what XState reads otherwise.
fn descriptor_key(descriptor: &str, tree: &Tree<'_>) -> Result<String, XStateGap> {
    if descriptor == "*" {
        return Ok("*".to_string());
    }
    let base = descriptor_base(descriptor);
    if base.is_empty() || base.contains('*') {
        return Err(XStateGap::EventKey {
            key: descriptor.to_string(),
        });
    }
    let first = base.split('.').next().unwrap_or("");
    let completion = |id: &str| XStateGap::Completion {
        state: id.to_string(),
    };
    let platform = || XStateGap::PlatformEvent {
        key: descriptor.to_string(),
    };
    match first {
        // SCXML raises done.state.<id> when state <id> completes; XState
        // raises xstate.done.state.<id> for the same node (eventUtils.ts
        // createDoneStateEvent), where the exporter writes the state id as
        // the node id. The exact key is the one XState files onDone under
        // (formatTransitions), and getCandidates takes an exact key first
        // whatever its place among the keys, so the key keeps the chart's
        // order among the state's transitions. The SCXML descriptor also
        // takes the completion of a state whose id extends the id by a
        // token, which the exact key does not.
        "done" => match base.strip_prefix("done.state.") {
            // The completion of a parallel state, or of a state in a
            // parallel state, is refused whatever the chart's shape: XState
            // counts a final child of a parallel state as a complete region
            // (stateUtils.ts isInFinalState), which SCXML does not have.
            // Through a parallel child both formats complete a parallel
            // state alike (stateUtils.ts enterStates walks up the completed
            // parallel ancestors, as the chart does).
            Some(id)
                if tree.kind.get(id) == Some(&StateKind::Parallel)
                    || tree
                        .parent
                        .get(id)
                        .is_some_and(|p| tree.kind.get(p) == Some(&StateKind::Parallel)) =>
            {
                Err(completion(id))
            }
            Some(id) if tree.kind.contains_key(id) && !tree.ids.extended(id) => {
                Ok(format!("xstate.done.state.{id}"))
            }
            Some(id) if tree.kind.contains_key(id) => Err(completion(id)),
            // `done.state` alone, and a descriptor naming no state: the
            // wildcard `xstate.done.state.*` would take every completion
            // XState raises, and those differ from SCXML's for parallel
            // states as above. (XState also raises the machine's own
            // completion, but stops the machine in the same step, so no
            // transition can take it.)
            _ => Err(platform()),
        },
        "error" | "xstate" => Err(platform()),
        _ => Ok(format!("{base}.*")),
    }
}

/// The tokens a descriptor matches as a prefix: `a` for `a`, `a.` and `a.*`,
/// and the empty text for `*`.
fn descriptor_base(descriptor: &str) -> &str {
    if descriptor == "*" {
        return "";
    }
    descriptor
        .strip_suffix(".*")
        .or_else(|| descriptor.strip_suffix('.'))
        .unwrap_or(descriptor)
}

/// What a subtree holds for the delay check: a `*` transition, a delayed
/// transition, and a delayed transition whose event can pass its state by
/// (each of its delays has only guarded transitions), each with the state
/// that holds it.
#[derive(Clone, Copy, Default)]
struct DelayReach<'a> {
    star: Option<&'a str>,
    delay: Option<&'a str>,
    passing_delay: Option<&'a str>,
}

impl<'a> DelayReach<'a> {
    fn join(self, other: DelayReach<'a>) -> DelayReach<'a> {
        DelayReach {
            star: self.star.or(other.star),
            delay: self.delay.or(other.delay),
            passing_delay: self.passing_delay.or(other.passing_delay),
        }
    }
}

/// The index of the first `*` transition of `state`, if it has one.
fn star_transition(state: &State) -> Option<usize> {
    state.transitions.iter().position(|t| {
        t.event
            .as_deref()
            .is_some_and(|e| xml_tokens(e).any(|d| d == "*"))
    })
}

/// Whether a delayed transition of `state` can let its event pass to the
/// next candidate: XState files the transitions of one delay under one key
/// and tries the next candidate only when all of them fail their guards.
fn passing_delay(state: &State) -> bool {
    let mut delays: HashMap<&str, bool> = HashMap::new();
    for t in &state.transitions {
        if let Some(delay) = t.delay.as_deref() {
            let unguarded = delays.entry(delay).or_insert(false);
            *unguarded |= t.guard.is_none();
        }
    }
    delays.values().any(|unguarded| !unguarded)
}

/// The first history state that enters directly a compound state whose
/// initial holds actions, with that state: a target of its default, or,
/// for one without a default, a state of its parent's default entry.
///
/// XState enters the states a history state enters as its targets, and
/// runs no initial actions of theirs; SCXML enters each of them by default
/// (Appendix D's `addDescendantStatesToEnter`) and runs the content of its
/// `<initial>`. Bound: one visit per state to index them, then for each
/// history state its default's targets, and for each parent its default
/// entry or its children once, read for its first history state without a
/// default: every other one enters the same states.
pub(super) fn history_into_initial_content(states: &[State]) -> Option<(&State, &State)> {
    let mut by_id: HashMap<&str, &State> = HashMap::new();
    let mut stack: Vec<&State> = states.iter().collect();
    while let Some(state) = stack.pop() {
        by_id.insert(state.id.as_str(), state);
        stack.extend(&state.children);
    }
    let mut stack: Vec<&State> = states.iter().rev().collect();
    while let Some(parent) = stack.pop() {
        let mut parents_entry_read = false;
        for history in &parent.children {
            if !matches!(history.kind, StateKind::History(_)) {
                continue;
            }
            if history.transitions.is_empty() {
                if parents_entry_read {
                    continue;
                }
                parents_entry_read = true;
            }
            let targets: Vec<&str> = match history.transitions.first() {
                Some(t) => t.targets.iter().map(CompactString::as_str).collect(),
                None if parent.kind == StateKind::Compound => crate::resolve::default_entry(parent)
                    .iter()
                    .map(CompactString::as_str)
                    .collect(),
                None => parent
                    .children
                    .iter()
                    .filter(|c| {
                        step(1);
                        !matches!(c.kind, StateKind::History(_))
                    })
                    .map(|c| c.id.as_str())
                    .collect(),
            };
            let entered = targets.into_iter().filter_map(|t| by_id.get(t).copied());
            for target in entered {
                if target.kind == StateKind::Compound && !target.initial_actions.is_empty() {
                    return Some((history, target));
                }
            }
        }
        stack.extend(parent.children.iter().rev());
    }
    None
}

/// Refuse a `*` transition that XState can select for a delay's event.
///
/// XState 5 raises `xstate.after.<delay>.<id>` for a delayed transition of
/// state D and selects for it like for any event (`transitionNode`): from
/// every active atomic state upward, a child before its parent, and in a
/// parallel state every region before the parallel state. The descriptors
/// that match that event are `*` and those whose first token is `xstate`,
/// which the exporter refuses anyway. So a `*` transition is selected for
/// the delay's event when it lies on a descendant of D (asked before D), on
/// D or an ancestor of D when the delay's transitions can all fail their
/// guards (asked after them), or in another region of a parallel ancestor of
/// D (every region is asked). SCXML raises no event for a delay, so none of
/// these runs there.
///
/// The walk keeps its own stack: what each subtree holds is gathered when
/// the walk leaves its state. Bound: one visit per state and one read per
/// transition.
fn delay_reach(chart: &Statechart) -> Option<ScxmlError> {
    // For each state on the walk's path: what its subtree holds so far, the
    // reach of each child (its regions, for a parallel state), and the
    // nearest delayed state above or at it.
    struct Open<'a> {
        state: &'a State,
        below: DelayReach<'a>,
        regions: Vec<DelayReach<'a>>,
        delayed: Option<&'a str>,
    }
    let mut path: Vec<Open<'_>> = Vec::new();
    let mut top: Vec<DelayReach<'_>> = Vec::new();
    for visit in chart.walk() {
        match visit {
            Visit::Enter { state, .. } => {
                let above = path.last().and_then(|o| o.delayed);
                if let (Some(star), Some(delayed)) = (star_transition(state), above) {
                    return Some(mismatch(
                        Some(state.id.as_str()),
                        Some(star),
                        XStateGap::WildcardBelowDelay {
                            delayed: delayed.to_string(),
                        },
                    ));
                }
                let own_delay = state.transitions.iter().any(|t| t.delay.is_some());
                path.push(Open {
                    state,
                    below: DelayReach::default(),
                    regions: Vec::new(),
                    delayed: if own_delay {
                        Some(state.id.as_str())
                    } else {
                        above
                    },
                });
            }
            Visit::Leave { .. } => {
                let open = path.pop()?;
                let state = open.state;
                let id = state.id.as_str();
                let star = star_transition(state);
                let own = DelayReach {
                    star: star.map(|_| id),
                    delay: state
                        .transitions
                        .iter()
                        .any(|t| t.delay.is_some())
                        .then_some(id),
                    passing_delay: passing_delay(state).then_some(id),
                };
                let reach = own.join(open.below);
                if let (Some(star), Some(delayed)) = (star, reach.passing_delay) {
                    return Some(mismatch(
                        Some(id),
                        Some(star),
                        XStateGap::WildcardTakesDelay {
                            wildcard: id.to_string(),
                            delayed: delayed.to_string(),
                        },
                    ));
                }
                if state.kind == StateKind::Parallel
                    && let Some(refusal) = regions_apart(&open.regions)
                {
                    return Some(refusal);
                }
                match path.last_mut() {
                    Some(parent) => {
                        parent.below = parent.below.join(reach);
                        parent.regions.push(reach);
                    }
                    None => top.push(reach),
                }
            }
        }
    }
    None
}

/// The refusal of a parallel state whose regions `regions` hold a delay in
/// one region and a `*` transition in another: XState hands the delay's
/// event to every region. One region with both hides no other.
fn regions_apart(regions: &[DelayReach<'_>]) -> Option<ScxmlError> {
    let delays = regions.iter().filter(|r| r.delay.is_some()).count();
    let stars = regions.iter().filter(|r| r.star.is_some()).count();
    let both = regions
        .iter()
        .filter(|r| r.delay.is_some() && r.star.is_some())
        .count();
    if delays == 0 || stars == 0 || (delays == 1 && stars == 1 && both == 1) {
        return None;
    }
    // A region with a delay and another with a `*`, so the refusal stays
    // bounded whatever the number of regions.
    let first = |want: &dyn Fn(&DelayReach<'_>) -> bool, not: Option<usize>| {
        (0..regions.len()).find(|&i| Some(i) != not && want(&regions[i]))
    };
    let (d, s) = match (
        first(&|r| r.delay.is_some(), None),
        first(&|r| r.star.is_some(), None),
    ) {
        (Some(d), Some(s)) if d != s => (d, s),
        (Some(d), Some(_)) => first(&|r| r.delay.is_some(), Some(d))
            .map(|other| (other, d))
            .or_else(|| first(&|r| r.star.is_some(), Some(d)).map(|other| (d, other)))?,
        _ => return None,
    };
    let (wildcard, delayed) = (regions[s].star?, regions[d].delay?);
    Some(mismatch(
        Some(wildcard),
        None,
        XStateGap::WildcardTakesDelay {
            wildcard: wildcard.to_string(),
            delayed: delayed.to_string(),
        },
    ))
}

/// The first event descriptor of `state` that XState would read otherwise,
/// as its refusal.
///
/// The attribute is split on the four XML white space characters, as the
/// chart reads it; a descriptor that still holds white space is refused, as
/// the importer refuses such a key. XState 5 tries the longest matching key
/// first (`getCandidates`), SCXML the first transition in document order,
/// so they differ exactly when a descriptor comes before a later one of
/// which it is a token prefix.
fn unrepresentable_events(state: &State, tree: &Tree<'_>) -> Option<ScxmlError> {
    let id = state.id.as_str();
    // The earlier bases of the state by token, so each base is walked once
    // whatever the number of its token prefixes.
    let mut earlier = TokenTrie::default();
    let mut ends: HashMap<usize, &str> = HashMap::new();
    let mut star: Option<&str> = None;
    for (n, t) in state.transitions.iter().enumerate() {
        let Some(event) = &t.event else {
            continue;
        };
        let descriptors: Vec<&str> = xml_tokens(event).collect();
        if descriptors.is_empty() {
            return Some(ScxmlError::EmptyEventDescriptor {
                state: id.to_string(),
                transition: n,
                event: event.to_string(),
            });
        }
        for descriptor in &descriptors {
            if descriptor.contains(char::is_whitespace) {
                return Some(mismatch(
                    Some(id),
                    Some(n),
                    XStateGap::EventKey {
                        key: descriptor.to_string(),
                    },
                ));
            }
            if let Err(gap) = descriptor_key(descriptor, tree) {
                return Some(mismatch(Some(id), Some(n), gap));
            }
            let base = descriptor_base(descriptor);
            if let Some(prefix) = earlier_prefix(base, &earlier, &ends, star) {
                return Some(mismatch(
                    Some(id),
                    Some(n),
                    XStateGap::MatchOrder {
                        first: prefix.to_string(),
                        second: descriptor.to_string(),
                    },
                ));
            }
        }
        for descriptor in descriptors {
            match descriptor_base(descriptor) {
                "" => star = star.or(Some(descriptor)),
                base => {
                    let node = earlier.insert(base);
                    ends.entry(node).or_insert(descriptor);
                }
            }
        }
    }
    None
}

/// An earlier descriptor whose base is a proper token prefix of `base` (`*`
/// is a prefix of every other base), found by one walk over the tokens.
fn earlier_prefix<'a>(
    base: &str,
    earlier: &TokenTrie,
    ends: &HashMap<usize, &'a str>,
    star: Option<&'a str>,
) -> Option<&'a str> {
    if base.is_empty() {
        return None;
    }
    if star.is_some() {
        return star;
    }
    let mut tokens = base.split('.').peekable();
    let mut at = 0;
    while let Some(token) = tokens.next() {
        tokens.peek()?;
        at = earlier.child(at, token)?;
        if let Some(found) = ends.get(&at) {
            return Some(found);
        }
    }
    None
}

/// The descriptors on the walk's current path (a state and its ancestors),
/// by token, with counts, so a state's descriptors are added when the walk
/// enters it and taken away when it leaves.
#[derive(Default)]
struct PathDescriptors {
    trie: TokenTrie,
    /// For each trie node: the descriptors that end there, and those that
    /// end there or below it.
    ends: Vec<usize>,
    within: Vec<usize>,
    stars: usize,
    total: usize,
}

impl PathDescriptors {
    fn change(&mut self, base: &str, add: bool) {
        let step = |n: &mut usize| {
            if add {
                *n += 1;
            } else {
                *n -= 1;
            }
        };
        step(&mut self.total);
        if base.is_empty() {
            step(&mut self.stars);
            return;
        }
        let mut at = 0;
        for token in base.split('.') {
            at = self.trie.node(at, token);
            if self.within.len() <= at {
                self.within.resize(at + 1, 0);
                self.ends.resize(at + 1, 0);
            }
            step(&mut self.within[at]);
        }
        step(&mut self.ends[at]);
    }

    /// A descriptor on the path that can match an event `base` can match:
    /// `*`, a token prefix of `base`, or a descriptor `base` is a token
    /// prefix of; the walk visits each token of `base` once. For the base
    /// of `*` it is any descriptor on the path, given as the empty text.
    fn overlapping(&self, base: &str) -> Option<String> {
        if self.stars > 0 {
            return Some("*".to_string());
        }
        if base.is_empty() {
            // A `*` below matches whatever a descriptor above matches: the
            // empty text stands for any one of them.
            return (self.total > 0).then(String::new);
        }
        let mut at = 0;
        for (i, token) in base.split('.').enumerate() {
            at = self.trie.child(at, token)?;
            if self.ends.get(at).copied().unwrap_or(0) > 0 {
                return Some(base.split('.').take(i + 1).collect::<Vec<_>>().join("."));
            }
        }
        (self.within.get(at).copied().unwrap_or(0) > 0).then(|| format!("{base}.*"))
    }
}

/// A state of the chart in document order, with its depth, the end of its
/// subtree in that order, and the distinct bases of its event descriptors.
struct Flat<'a> {
    state: &'a State,
    depth: usize,
    end: usize,
    bases: Vec<&'a str>,
}

/// The states of `chart` down to depth `limit` in document order.
fn flatten(chart: &Statechart, limit: usize) -> Vec<Flat<'_>> {
    let mut flat: Vec<Flat<'_>> = Vec::new();
    let mut open: Vec<usize> = Vec::new();
    let mut stack: Vec<(&State, usize)> = chart.states.iter().rev().map(|s| (s, 0)).collect();
    while let Some((state, depth)) = stack.pop() {
        while let Some(&i) = open.last() {
            if flat[i].depth < depth {
                break;
            }
            flat[i].end = flat.len();
            open.pop();
        }
        let mut seen: HashSet<&str> = HashSet::new();
        let bases = state
            .transitions
            .iter()
            .flat_map(|t| t.event.iter().flat_map(|e| xml_tokens(e)))
            .map(descriptor_base)
            .filter(|b| seen.insert(b))
            .collect();
        open.push(flat.len());
        flat.push(Flat {
            state,
            depth,
            end: 0,
            bases,
        });
        if depth < limit {
            stack.extend(state.children.iter().rev().map(|c| (c, depth + 1)));
        }
    }
    for i in open {
        flat[i].end = flat.len();
    }
    flat
}

/// A descriptor below a parallel state that can match an event a
/// descriptor on the parallel state or an ancestor matches: the state below
/// and the transition that holds it, the descriptor below (`first`) and the
/// one on or above (`second`).
pub(crate) struct Selection {
    pub(crate) state: String,
    pub(crate) transition: usize,
    pub(crate) first: String,
    pub(crate) second: String,
}

/// The first parallel state where a descriptor on it or above it can match
/// an event a descriptor below it can match.
///
/// SCXML selects a transition for each active atomic state, walking up from
/// it, and keeps every selected transition whose exit set meets no other
/// (W3C SCXML, selectTransitions and removeConflictingTransitions). XState 5
/// asks every region of a parallel state and asks the parallel state and its
/// ancestors only when no region selected anything (`transitionParallelNode`).
/// The two can differ only when, for one event, a transition below a
/// parallel state P and a transition of P or above it are both candidates:
/// SCXML reaches the upper one from a region that selected nothing, where
/// XState asks P only when no region selected. When no event can match on
/// both levels, each format asks exactly one level, and they agree. So the
/// refusal takes every pair of descriptors on the two levels that can match
/// one event (one base a token prefix of the other, or either `*`), and does
/// not weigh targets, transition types, guards or what the other regions
/// hold; it is wider than the difference by exactly those. A completion
/// event is matched like any descriptor; the event of a delay is matched
/// only by `*` and the `xstate` namespace, which the delay and namespace
/// refusals take.
///
/// Each state is compared once, with the path of the lowest parallel state
/// above it, and each of its distinct descriptors is walked once: at most
/// the bytes of the descriptors of the chart's states, a state's own
/// counted once (2.7e7 for the 100,000 transitions of the strict entry's
/// default limits, a completion descriptor being at most 267 bytes).
pub(crate) fn parallel_selection(chart: &Statechart, limit: usize) -> Option<Selection> {
    let flat = flatten(chart, limit);
    let mut path = PathDescriptors::default();
    let mut on_path: Vec<usize> = Vec::new();
    for (i, here) in flat.iter().enumerate() {
        while let Some(&j) = on_path.last() {
            if flat[j].depth < here.depth {
                break;
            }
            for base in &flat[j].bases {
                path.change(base, false);
            }
            on_path.pop();
        }
        for base in &here.bases {
            path.change(base, true);
        }
        on_path.push(i);
        if here.state.kind != StateKind::Parallel {
            continue;
        }
        // The states below a parallel state that lies below this one are
        // compared when the walk reaches that state, whose path holds this
        // one's descriptors as well; so each state is compared once, with
        // the path of the lowest parallel state above it.
        let mut j = i + 1;
        while j < here.end {
            let below = &flat[j];
            for base in &below.bases {
                if let Some(other) = path.overlapping(base) {
                    // The other descriptor, named: `*` below matches any
                    // descriptor on the path.
                    let other = if other.is_empty() {
                        on_path
                            .iter()
                            .flat_map(|&k| &flat[k].bases)
                            .find(|b| !b.is_empty())
                            .map_or("*".to_string(), |b| b.to_string())
                    } else {
                        other
                    };
                    let transition = below
                        .state
                        .transitions
                        .iter()
                        .position(|t| {
                            t.event
                                .as_deref()
                                .is_some_and(|e| xml_tokens(e).any(|d| descriptor_base(d) == *base))
                        })
                        .unwrap_or(0);
                    return Some(Selection {
                        state: below.state.id.to_string(),
                        transition,
                        first: if base.is_empty() { "*" } else { *base }.to_string(),
                        second: other,
                    });
                }
            }
            j = if below.state.kind == StateKind::Parallel {
                below.end
            } else {
                j + 1
            };
        }
    }
    None
}

/// The parallel state XState would take as the domain of transition `t` of
/// `source`.
///
/// XState 5's domain is the least common ancestor of the source and the
/// targets whatever its type (`getTransitionDomain`,
/// `findLeastCommonAncestor`); SCXML's skips parallel states. When that
/// ancestor is parallel, XState exits and enters its regions but not the
/// parallel state itself, where SCXML exits and enters it too. A transition
/// into a history state from inside its parent can have a parallel state
/// between the source and the parent as its domain as well.
fn parallel_domain<'a>(t: &Transition, source: &State, tree: &Tree<'a>) -> Option<&'a str> {
    if t.targets.is_empty() || matches!(source.kind, StateKind::History(_)) {
        return None;
    }
    let inside = t
        .targets
        .iter()
        .all(|x| *x == source.id || tree.is_descendant(x, &source.id));
    let stays = inside
        && t.transition_type == TransitionType::Internal
        && source.kind == StateKind::Compound
        && t.targets.iter().all(|x| *x != source.id);
    if stays {
        return None;
    }
    // A history target from inside its parent: with reenter: true the
    // domain is the least common ancestor of the source and the restored
    // state, the parent for shallow history, any state between the source
    // and the parent for deep history.
    for target in &t.targets {
        let Some((parent, kind)) = tree.history_parent_above(target, &source.id) else {
            continue;
        };
        let mut current = source.id.as_str();
        for _ in 0..=tree.limit {
            let Some(&up) = tree.parent.get(current) else {
                break;
            };
            let reached = up == parent || kind == HistoryKind::Deep;
            if reached && tree.kind.get(up) == Some(&StateKind::Parallel) {
                return Some(up);
            }
            if up == parent {
                break;
            }
            current = up;
        }
    }
    let domain = tree.least_common_ancestor(&source.id, &t.targets)?;
    (tree.kind.get(domain) == Some(&StateKind::Parallel)).then_some(domain)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::state::State;
    use crate::model::statechart::Statechart;
    use crate::model::transition::Transition;

    /// `n` history states without a default beside `n` atomic states, in a
    /// parallel state, or, with `compound`, ahead of them in a compound
    /// state with no initial.
    fn histories_without_defaults(n: usize, compound: bool) -> Vec<State> {
        let mut children: Vec<State> = (0..n)
            .map(|i| State::history(format!("h{i}"), HistoryKind::Shallow))
            .collect();
        children.extend((0..n).map(|i| State::atomic(format!("a{i}"))));
        if compound {
            let mut c = State::compound("c", "a0", children);
            c.initial = Vec::new();
            vec![c]
        } else {
            vec![State::parallel("p", children)]
        }
    }

    #[test]
    fn the_defaults_of_history_states_without_one_are_read_once_per_parent() {
        // Each history state without a default enters its parent's default
        // entry, the same for all of them: it is read once per parent, so
        // twice the history states cost at most twice the work, and a
        // constant, where a read for each history state is quadratic.
        let [small, large] = [500_u64, 1_000].map(|n| {
            let states = histories_without_defaults(n as usize, false);
            let (found, steps) = counted(|| history_into_initial_content(&states).is_some());
            assert!(!found);
            assert!(steps >= n, "{steps} steps for {n} regions");
            steps
        });
        println!("steps: {small} at 500 history states, {large} at 1,000");
        assert!(large <= 2 * small + 4, "{large} at 1,000 against {small}");
        let [small, large] = [500_u64, 1_000].map(|n| {
            let states = histories_without_defaults(n as usize, true);
            crate::resolve::DEFAULT_SCANS.with(|v| v.set(0));
            assert!(history_into_initial_content(&states).is_none());
            let scans = crate::resolve::DEFAULT_SCANS.with(std::cell::Cell::get);
            assert!(scans >= n, "{scans} scans for {n} history states");
            scans
        });
        println!("scans: {small} at 500 leading history states, {large} at 1,000");
        assert!(large <= 2 * small + 4, "{large} at 1,000 against {small}");
    }

    /// One state whose row takes the event `a` written `n` times and holds
    /// `n` raises.
    fn one_name_written_often(n: usize) -> Statechart {
        let mut row = Transition::new(vec!["a"; n].join(" "), "s");
        row.actions = (0..n).map(|_| Action::raise("x")).collect();
        let mut s = State::atomic("s");
        s.transitions.push(row);
        Statechart::new("s", vec![s])
    }

    /// A state with one row on `n` names, `a0` to `a{n - 1}`, and `n`
    /// actions.
    fn many_names_and_actions(n: usize) -> Statechart {
        let names: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
        let mut row = Transition::new(names.join(" "), "s");
        row.actions = (0..n).map(|_| Action::raise("x")).collect();
        let mut s = State::atomic("s");
        s.transitions.push(row);
        Statechart::new("s", vec![s])
    }

    #[test]
    fn a_row_written_under_many_names_with_many_actions_is_refused_in_linear_work() {
        // The row is written once under each name, with its actions: 316
        // names and actions write 99,540 copies of an action past the first
        // row, within the bound, and 400 write 159,600, past it. The
        // refusal counts the names and the actions once, so twice them cost
        // at most twice the work, and a constant, where writing the copies
        // is quadratic.
        assert!(build(&many_names_and_actions(316), Depth::DEFAULT).is_ok());
        let [small, large] = [400_u64, 800].map(|n| {
            let chart = many_names_and_actions(n as usize);
            let (built, steps) = counted(|| build(&chart, Depth::DEFAULT).map(|_| ()));
            assert!(
                matches!(
                    built,
                    Err(ScxmlError::LimitExceeded {
                        what: Limit::Actions,
                        limit: 100_000,
                        ..
                    })
                ),
                "{built:?}"
            );
            steps
        });
        println!("steps: {small} at 400 names and actions, {large} at 800");
        assert!(large <= 2 * small + 4, "{large} at 800 against {small}");
    }

    #[test]
    fn a_name_written_twice_in_one_event_attribute_is_exported_once() {
        // The row is written once under `a`, with its actions, however many
        // times the attribute repeats the name, so twice the names and the
        // actions cost at most twice the work, and a constant, where a copy
        // of the row for each time the name is written is quadratic.
        let [small, large] = [200_u64, 400].map(|n| {
            let chart = one_name_written_often(n as usize);
            let (built, steps) = counted(|| build(&chart, Depth::DEFAULT).map(|_| ()));
            assert!(built.is_ok(), "{built:?}");
            assert!(steps >= n, "{steps} steps for {n} names");
            steps
        });
        println!("steps: {small} at 200 names and actions, {large} at 400");
        assert!(large <= 2 * small + 4, "{large} at 400 against {small}");
    }

    #[test]
    fn export_simple_chart() {
        let chart = Statechart::new(
            "green",
            vec![
                State {
                    id: "green".into(),
                    kind: StateKind::Atomic,
                    transitions: vec![Transition::new("TIMER", "yellow")],
                    on_entry: vec![],
                    on_exit: vec![],
                    children: vec![],
                    initial: Vec::new(),
                    initial_actions: Vec::new(),
                    invokes: Vec::new(),
                    datamodel: Default::default(),
                    donedata: Default::default(),
                    extensions: Vec::new(),
                },
                State {
                    id: "yellow".into(),
                    kind: StateKind::Atomic,
                    transitions: vec![Transition::new("TIMER", "red")],
                    on_entry: vec![],
                    on_exit: vec![],
                    children: vec![],
                    initial: Vec::new(),
                    initial_actions: Vec::new(),
                    invokes: Vec::new(),
                    datamodel: Default::default(),
                    donedata: Default::default(),
                    extensions: Vec::new(),
                },
                State::final_state("red"),
            ],
        )
        .with_name("light");

        let json = to_xstate(&chart).unwrap();
        assert!(json.contains("\"id\": \"light\""));
        assert!(json.contains("\"initial\": \"green\""));
        assert!(json.contains("\"TIMER.*\""));
    }

    #[test]
    fn export_final_state() {
        let chart = Statechart::new(
            "a",
            vec![
                State {
                    id: "a".into(),
                    kind: StateKind::Atomic,
                    transitions: vec![Transition::new("GO", "b")],
                    on_entry: vec![],
                    on_exit: vec![],
                    children: vec![],
                    initial: Vec::new(),
                    initial_actions: Vec::new(),
                    invokes: Vec::new(),
                    datamodel: Default::default(),
                    donedata: Default::default(),
                    extensions: Vec::new(),
                },
                State::final_state("b"),
            ],
        );
        let json = to_xstate(&chart).unwrap();
        assert!(json.contains("\"type\": \"final\""));
    }

    #[test]
    fn export_with_guard() {
        let chart = Statechart::new(
            "idle",
            vec![
                State {
                    id: "idle".into(),
                    kind: StateKind::Atomic,
                    transitions: vec![Transition::new("GO", "done").with_guard("isReady")],
                    on_entry: vec![],
                    on_exit: vec![],
                    children: vec![],
                    initial: Vec::new(),
                    initial_actions: Vec::new(),
                    invokes: Vec::new(),
                    datamodel: Default::default(),
                    donedata: Default::default(),
                    extensions: Vec::new(),
                },
                State::final_state("done"),
            ],
        );
        let json = to_xstate(&chart).unwrap();
        assert!(json.contains("\"guard\": \"isReady\""));
    }
}
