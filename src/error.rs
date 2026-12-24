use std::fmt::{self, Write as _};
use std::sync::Arc;

use serde::{Deserialize, Serialize};

use crate::resolve::{EventDescriptor, IrError, IsoDuration};

/// All errors this crate returns for a chart: reading, checking, lowering, writing and simulating it.
///
/// The text of a variant that holds input (an id, an event, a guard, a
/// value) shows that input escaped as `Debug` escapes it and cut to 64
/// characters, so an error message never carries control characters or an
/// unbounded amount of the input. A plain identifier prints as written.
/// `Xml`, `Json`, `XState` and `Archive` print their prefix and then their
/// payload unaltered. No other text is API.
///
/// A typed refusal of the XML reader carries no position itself: each names
/// the state or the parent element it stands in, and `parse_xml_located`
/// returns it with its range in the source.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum ScxmlError {
    // ── Parse and format errors ─────────────────────────────────────
    /// The input is not well-formed XML 1.0 or not namespace-well-formed, and the text ends with the line and the column.
    #[error("XML parse error: {0}")]
    Xml(String),

    /// The JSON of a chart or of a resolved chart does not read, or could not be written.
    #[error("JSON parse error: {0}")]
    Json(String),

    /// A required XML attribute is missing.
    #[error("missing required attribute '{attribute}' on <{element}>")]
    MissingAttribute {
        /// The local name of the element.
        element: &'static str,
        /// The local name of the missing attribute.
        attribute: &'static str,
    },

    /// An XML attribute holds a value it does not allow, or the XML writer cannot write the chart's namespace; a quorum of zero from another format is `ZeroQuorum` instead.
    #[error("invalid value '{}' for attribute '{}' on <{}>", bounded(.value), .attribute, .element)]
    InvalidAttribute {
        /// The local name of the element.
        element: &'static str,
        /// The local name of the attribute.
        attribute: &'static str,
        /// The value as written.
        value: String,
    },

    /// An XState text is not JSON or repeats a key in one object, or a chart could not be serialised as XState.
    #[error("XState JSON error: {0}")]
    XState(String),

    /// The bounded validator refused the bytes of an archive.
    #[error("archive error: {0}")]
    Archive(String),

    /// The `fmt::Write` a writer was given returned an error; nothing about the chart is wrong.
    #[error("the output refused a write")]
    OutputRefused,

    /// The input holds a document type declaration and the call refuses one.
    #[error("a document type declaration is not allowed in this input")]
    ForbiddenDeclaration,

    /// An element stands where the XML reader does not allow it, the document element included.
    #[error("element <{}> is not allowed{}", bounded(.element), element_place(.namespace, .parent, .state))]
    UnexpectedElement {
        /// The name as written, or the canonical `gnomes:` name of an element of the extension namespace.
        element: String,
        /// The namespace the element is in, `None` for none.
        namespace: Option<String>,
        /// The name of the element it stands in, `None` for the document element.
        parent: Option<String>,
        /// The id of the state it stands in, `None` outside a state.
        state: Option<String>,
    },

    /// An attribute stands on an element that the XML reader does not allow it on: one the element's vocabulary does not define, the second of a pair the element takes one of, or an extension attribute where the untrusted reading neither reads nor keeps it. Validation and the XML writer refuse with it an extension attribute named `quorum` or one that an element carries twice.
    #[error("attribute '{}' is not allowed on <{}>{}", bounded(.attribute), bounded(.element), in_state(.state))]
    UnexpectedAttribute {
        /// The element's name as written.
        element: String,
        /// The attribute's name as written, or its canonical `gnomes:` name in the extension namespace.
        attribute: String,
        /// The id of the state the element is or stands in, `None` outside a state.
        state: Option<String>,
    },

    /// A required child element is absent: the `<transition>` of an `<initial>`, or the `<content>` or `<param>` of a `<donedata>`, which names `param`; a required attribute is `MissingAttribute` instead.
    #[error("<{parent}> holds no <{element}>{}", in_state(.state))]
    MissingElement {
        /// The local name of the missing element.
        element: &'static str,
        /// The local name of the element that should hold it.
        parent: &'static str,
        /// The id of the state the parent stands in, `None` outside a state.
        state: Option<String>,
    },

    /// A key stands in an XState object where the reader does not allow it.
    #[error("key '{}' is not allowed in the object at '{}'", bounded(.key), bounded(.pointer))]
    UnexpectedKey {
        /// The JSON Pointer of the object that holds the key, empty for the machine.
        pointer: String,
        /// The key as written.
        key: String,
    },

    /// A required key of an XState object is absent.
    #[error("missing required key '{key}' in the object at '{}'", bounded(.pointer))]
    MissingKey {
        /// The JSON Pointer of the object, empty for the machine.
        pointer: String,
        /// The missing key.
        key: &'static str,
    },

    /// A value of an XState document is not one its key allows, a wrong JSON type included.
    #[error("invalid value {} at '{}'", bounded(.value), bounded(.pointer))]
    InvalidValue {
        /// The JSON Pointer of the value.
        pointer: String,
        /// The value's JSON text as written.
        value: String,
    },

    /// XState and SCXML hold or run this part of the chart differently, so the bridge refuses it.
    ///
    /// On export, `state` and `transition` locate the difference in the
    /// chart and `pointer` is `None`. When an XState reader refuses, the
    /// pointer is `Some`: the JSON Pointer of the input where the difference
    /// stands, and `state` and `transition` name the state and the
    /// transition the reading would have built.
    #[error("{gap}{}", place(.state, .transition, .pointer))]
    XStateMismatch {
        /// The state the difference stands in, `None` for the chart or the machine.
        state: Option<String>,
        /// The transition of that state, `None` for the state's own content.
        transition: Option<usize>,
        /// The JSON Pointer of the input, `Some` whenever an XState reader refuses, `None` on export.
        pointer: Option<String>,
        /// What differs.
        gap: XStateGap,
    },

    // ── Limits and untrusted input ──────────────────────────────────
    /// A state is nested deeper than the depth limit of the call.
    #[error("state tree exceeds maximum depth of {} at state '{}'", .limit, bounded(.state))]
    DepthLimitExceeded {
        /// The state where the limit was hit.
        state: String,
        /// The depth limit of the call.
        limit: usize,
    },

    /// The input passed a bound on its size, on its nesting or on a count, and a string over its length bound in a chart the sanitiser checks is `UnsafeIdentifier` or `UnsafeText` instead.
    #[error("{what} over the limit: {actual} (limit: {limit})")]
    LimitExceeded {
        /// The quantity that was bounded.
        what: Limit,
        /// The bound.
        limit: usize,
        /// The value met when the refusal was made, `limit + 1` where the check stops at the first value over the bound.
        actual: usize,
    },

    /// A string in an identifier position is refused.
    ///
    /// The sanitiser refuses an identifier that is empty, over its length bound or outside its
    /// ASCII identifier set.
    ///
    /// `validate` refuses a state or data id that is not an NCName, and a send id, invoke id or
    /// `sendid` written as a non-empty value that is not one. It leaves the ids an initial list or
    /// a target names to the rule that each names a state. Its structural pass, and `resolve`,
    /// refuse a state id that holds XML white space.
    ///
    /// The XML reader refuses the same ids, and an initial or target id reference that is not an
    /// NCName. It trims the white space around a send id, invoke id or `sendid`, keeps one that is
    /// then empty as the empty value, and refuses one with white space inside. It refuses an
    /// over-long id earlier as `LimitExceeded`, and a state or data `id` that is empty or holds
    /// white space inside as `InvalidAttribute`.
    ///
    /// The XML writer refuses the ids and id references the reader refuses, and an id that is
    /// empty, holds XML white space or holds a character XML 1.0 cannot hold (U+0000 to U+001F
    /// except tab, line feed and carriage return; U+FFFE; U+FFFF).
    ///
    /// An NCName is an XML name without a colon, the type the Recommendation gives ids.
    /// [`TextFault::Character`] names the first character that breaks the rule: one that cannot
    /// start a name (a digit, `-`, `.`, U+00B7, a combining mark), or one a name cannot hold (such
    /// as a colon or `@`).
    #[error("{} '{}' {}", .context, bounded(.id), .fault)]
    UnsafeIdentifier {
        /// The field of the model the string stands in.
        context: Field,
        /// The state that holds the string, `None` for the chart.
        state: Option<String>,
        /// The transition of that state that holds the string, `None` for the state's own content.
        transition: Option<usize>,
        /// The string as the model holds it.
        id: String,
        /// What is wrong with it.
        fault: TextFault,
    },

    /// A string in a free-text position is refused by the sanitiser, or holds a character XML 1.0 cannot hold (U+0000 to U+001F except tab, line feed and carriage return; U+FFFE; U+FFFF), which the XML writer refuses; the XML parser refuses an over-long attribute earlier as `LimitExceeded`. The XML writer also refuses, as [`TextFault::NotElementContent`], inline content that is not well-formed element content where it stands or does not read back as itself there. The XML and JSON writers refuse, as [`TextFault::WhiteSpaceAtEnd`], a chart name, a param name, a custom action name or a custom action param name that begins or ends with XML white space, which every reader of the crate reads without it.
    #[error("{} '{}' {}", .context, bounded(.text), .fault)]
    UnsafeText {
        /// The field of the model the string stands in.
        context: Field,
        /// The state that holds the string, `None` for the chart.
        state: Option<String>,
        /// The transition of that state that holds the string, `None` for the state's own content.
        transition: Option<usize>,
        /// The string as the model holds it.
        text: String,
        /// What is wrong with it.
        fault: TextFault,
    },

    // ── Structural rules, shared by validate and resolve ────────────
    /// A transition targets a state that does not exist.
    #[error("transition in state '{}' targets unknown state '{}'", bounded(.state), bounded(.target))]
    UnknownTarget {
        /// The source state of the transition.
        state: String,
        /// The index of the transition in that state's transitions.
        transition: usize,
        /// The target that names no state.
        target: String,
    },

    /// Two states, or two nodes of a machine, have one id, reported once for every repeat; a repeated id of a data item, a send or an invoke is `DuplicateId` instead.
    #[error("duplicate state id '{}'", bounded(.id))]
    DuplicateStateId {
        /// The repeated id.
        id: String,
        /// The position of the repeating state in a depth-first pre-order walk of the chart, counted from 0.
        index: usize,
    },

    /// A state has an empty id, and the error is reported once for every such state.
    #[error("the state at position {index} has an empty id")]
    EmptyStateId {
        /// The position of the state in a depth-first pre-order walk of the chart, counted from 0.
        index: usize,
    },

    /// An id of the chart's initial list names no state, or the chart has no state, when the id is the first of the list or the empty string for an empty list.
    #[error("initial state '{}' does not exist", bounded(.0))]
    InvalidInitial(String),

    /// An id of a state's initial list names no state.
    #[error("initial '{}' of state '{}' names no state", bounded(.initial), bounded(.state))]
    UnknownInitial {
        /// The state whose initial list holds the id.
        state: String,
        /// The id that names no state.
        initial: String,
    },

    /// An id of a state's initial list names a state outside that state.
    #[error("initial '{}' of state '{}' is not a descendant of it", bounded(.initial), bounded(.state))]
    InitialNotDescendant {
        /// The state whose initial list holds the id.
        state: String,
        /// The id of the state outside it.
        initial: String,
    },

    /// Two targets of an initial list are not a legal state specification
    /// (W3C SCXML 3.11) for some record state: one is an ancestor of the
    /// other or they cannot be active together, once each history state of
    /// the list is replaced by a record it can hold or by its default (W3C
    /// SCXML 3.10.2). `first` and `second` name the listed states the two
    /// come from, in the order written.
    #[error("initial targets '{}' and '{}' are not a legal state specification", bounded(.first), bounded(.second))]
    IllegalInitialSet {
        /// The state whose initial list it is, `None` for the chart's.
        state: Option<String>,
        /// The first of the two targets in the list.
        first: String,
        /// The second of the two targets in the list.
        second: String,
    },

    /// Two targets of a transition, a history state's default among them,
    /// are not a legal state specification (W3C SCXML 3.11) for some record
    /// state: one is an ancestor of the other or they cannot be active
    /// together, once each history state of the list is replaced by a record
    /// it can hold or by its default (W3C SCXML 3.10.2). `first` and
    /// `second` name the listed states the two come from, in the order
    /// written; both name one history state when two states its default
    /// names, with a record of a history state that default names, are the
    /// pair.
    #[error("transition in state '{}' targets '{}' and '{}', which are not a legal state specification", bounded(.state), bounded(.first), bounded(.second))]
    IllegalTargetSet {
        /// The source state of the transition.
        state: String,
        /// The index of the transition in that state's transitions.
        transition: usize,
        /// The first of the two targets.
        first: String,
        /// The second of the two targets.
        second: String,
    },

    /// A final state has outgoing transitions.
    #[error("final state '{}' has outgoing transitions", bounded(.0))]
    FinalHasTransitions(String),

    /// A compound state has no child it can enter.
    #[error("compound state '{}' has no initial child", bounded(.0))]
    CompoundNoInitial(String),

    /// A parallel state has no region: no child that is not a history
    /// state. One region or more is a parallel state.
    #[error(
        "parallel state '{}' has no region (a child that is not a history state)",
        bounded(.0)
    )]
    ParallelWithoutRegion(String),

    /// A final state is a child of a parallel state. SCXML gives
    /// `<parallel>` no `<final>` child: a final state stands in `<scxml>`
    /// or in a compound state, and a parallel state completes when each of
    /// its regions has reached a final state of its own.
    #[error(
        "final state '{}' is a child of parallel state '{}', which holds no final state",
        bounded(.state),
        bounded(.parallel)
    )]
    FinalInParallel {
        /// The final state.
        state: String,
        /// The parallel state it is a child of.
        parallel: String,
    },

    /// A history state has no parent compound or parallel state.
    #[error("history state '{}' has no parent compound/parallel state", bounded(.0))]
    OrphanHistory(String),

    /// An atomic, final or history state has child states.
    #[error("state '{}' has child states, which its kind does not allow", bounded(.0))]
    ChildrenNotAllowed(String),

    /// A state whose kind takes no initial (atomic, parallel, final or history) declares one, as an initial list or as initial content, in a chart from any reader, the `initial` attribute on `<parallel>` and `<final>` included.
    #[error("state '{}' declares an initial, which its kind does not allow", bounded(.0))]
    InitialNotAllowed(String),

    /// A compound state holds initial actions and an empty initial list: SCXML writes initial actions only inside the transition of `<initial>`, which needs a target, so the shape has no document. `validate` refuses such a chart, and with it the untrusted readers, and the XML and JSON writers refuse it.
    #[error("state '{}' has initial actions and no initial target", bounded(.0))]
    InitialActionsWithoutTarget(String),

    /// A history state has entry or exit actions.
    #[error("history state '{}' has entry or exit actions", bounded(.0))]
    HistoryHasActions(String),

    /// A state holds content its kind does not allow: an invoke or a data model on a final or history state, or done data on a state that is not final.
    #[error("state '{}' holds <{}>, which its kind does not allow", bounded(.state), .element)]
    ContentNotAllowed {
        /// The state that holds the content.
        state: String,
        /// The local name of the element the content is written as.
        element: &'static str,
    },

    // ── Semantic rules of validation ────────────────────────────────
    /// A delay of a transition or of a send is not a duration the crate parses.
    #[error("state '{}' has invalid delay '{}'", bounded(.state), bounded(.delay))]
    InvalidDelay {
        /// The state that holds the delay.
        state: String,
        /// The transition whose delay it is or whose actions hold the send, `None` for a send in the state's own content.
        transition: Option<usize>,
        /// The delay as written.
        delay: String,
    },

    /// An event attribute is empty or holds an empty descriptor.
    #[error("transition in state '{}' has an empty event descriptor in '{}'", bounded(.state), bounded(.event))]
    EmptyEventDescriptor {
        /// The source state of the transition.
        state: String,
        /// The index of the transition in that state's transitions.
        transition: usize,
        /// The event attribute as written.
        event: String,
    },

    /// An internal transition targets a state that is not a descendant of its source.
    #[error("internal transition in state '{}' targets '{}' which is not a descendant", bounded(.state), bounded(.target))]
    InternalTargetNotDescendant {
        /// The source state of the transition.
        state: String,
        /// The index of the transition in that state's transitions.
        transition: usize,
        /// The target that is not a descendant.
        target: String,
    },

    /// A transition requires a quorum of zero, which the XML parser refuses earlier as `InvalidAttribute`.
    #[error("transition in state '{}' has quorum=0 (must be >= 1)", bounded(.state))]
    ZeroQuorum {
        /// The source state of the transition.
        state: String,
        /// The index of the transition in that state's transitions.
        transition: usize,
    },

    /// Two guardless transitions of one state match the same event and delay, so the later one never fires.
    #[error("state '{}' has conflicting guardless transitions{}", bounded(.state), conflict_key(.event, .delay))]
    ConflictingTransitions {
        /// The source state of both transitions.
        state: String,
        /// The index of the later of the two in that state's transitions.
        transition: usize,
        /// The descriptor both transitions match, `None` for two eventless transitions.
        event: Option<EventDescriptor>,
        /// The delay both transitions share, `None` for none.
        delay: Option<IsoDuration>,
    },

    /// A history state has more than one transition.
    #[error("history state '{}' has more than one transition", bounded(.0))]
    HistorySeveralTransitions(String),

    /// The transition of a history state carries an event or a condition.
    #[error("the transition of history state '{}' carries an event or a condition", bounded(.0))]
    HistoryTransitionConditional(String),

    /// The transition of a history state names no target, which SCXML requires of the default of `<history>`.
    #[error("the transition of history state '{}' names no target", bounded(.0))]
    HistoryTransitionWithoutTarget(String),

    /// The default target of a history state lies outside its parent, or is no child of it for a shallow history.
    #[error("history state '{}' has default target '{}' outside its parent", bounded(.state), bounded(.target))]
    HistoryTargetOutsideParent {
        /// The history state.
        state: String,
        /// The target outside the parent.
        target: String,
    },

    /// A cycle of defaults can be reached from a history state: its default
    /// names a history state whose default names another in turn, until one
    /// comes back. Replacing the history state by its default (W3C SCXML
    /// 3.13) never ends, so the default is no valid state specification (W3C
    /// SCXML 3.10.2), whatever other states it names.
    #[error(
        "the default of history state '{}' reaches a cycle of defaults, so replacing it never ends",
        bounded(.0)
    )]
    HistoryDefaultCycle(String),

    /// Two data items, two sends or two invokes share an id, and a repeated state id is `DuplicateStateId` instead.
    #[error("duplicate {} id '{}'", .kind, bounded(.id))]
    DuplicateId {
        /// What the id belongs to.
        kind: IdKind,
        /// The state that holds the second occurrence, `None` for the chart's own data model.
        state: Option<String>,
        /// The transition whose actions hold the second occurrence, `None` for the state's own content.
        transition: Option<usize>,
        /// The repeated id.
        id: String,
    },

    /// An if or an elseif has a blank condition.
    #[error("an if or elseif in state '{}' has a blank condition", bounded(.state))]
    BlankIfCondition {
        /// The state that holds the if.
        state: String,
        /// The transition whose actions hold the if, `None` for the state's own content.
        transition: Option<usize>,
    },

    // ── Liveness ────────────────────────────────────────────────────
    /// A state cannot be reached from the initial configuration.
    #[error("state '{}' is unreachable from the initial configuration", bounded(.0))]
    Unreachable(String),

    /// A non-final atomic state that no transition can leave: it, its
    /// ancestors and the other regions of each parallel ancestor have none.
    #[error("non-final state '{}' has no outgoing transitions (potential deadlock)", bounded(.0))]
    Deadlock(String),

    // ── The end of a capped list ────────────────────────────────────
    /// The last element of a capped list of errors, which says how many were left out and is no fault of the chart.
    #[error(
        "validation stopped listing after {listed} errors; {omitted} further errors were omitted"
    )]
    ErrorsOmitted {
        /// The number of errors listed before this element.
        listed: usize,
        /// The number of errors left out.
        omitted: usize,
    },

    // ── The resolved chart ──────────────────────────────────────────
    /// A resolved chart read from outside the crate failed its check or its envelope.
    #[error("invalid resolved chart: {0}")]
    Ir(#[from] IrError),

    // ── Simulation (returned only with the interpret feature) ───────
    /// No transition matches the event in the current state.
    #[error("no transition for event '{}' in state '{}'", bounded(.event), bounded(.state))]
    SimNoTransition {
        /// The current state.
        state: String,
        /// The event that was sent.
        event: String,
    },

    /// The machine is halted in a final state and takes no further transitions.
    #[error("state '{}' is final; no further transitions", bounded(.state))]
    SimFinal {
        /// The final state.
        state: String,
    },

    /// A guard that answered false blocked the transition the event matched.
    #[error("guard '{}' blocked transition on '{}' in state '{}'", bounded(.guard), bounded(.event), bounded(.state))]
    SimGuardBlocked {
        /// The current state.
        state: String,
        /// The event that was sent.
        event: String,
        /// The guard that blocked the transition.
        guard: String,
    },

    /// A quorum answer that was false blocked the transition the event matched.
    ///
    /// `Simulator::send` returns it when the event enabled nothing and the
    /// last transition that matched it was blocked by its quorum.
    #[error("quorum of {} not met for transition on '{}' in state '{}'", .quorum, bounded(.event), bounded(.state))]
    SimQuorumBlocked {
        /// The current state.
        state: String,
        /// The event that was sent.
        event: String,
        /// The quorum the transition requires.
        quorum: u32,
    },

    /// The interpreter refused the step, and the cause is the error it returned, which `source()` returns; the text shows that error's text escaped and cut.
    #[error("simulation stopped: {}", bounded(&.0.to_string()))]
    SimStep(#[source] Cause),
}

/// The variants of the error list of 0.2 that carried a kind or a type as
/// text are gone: those refusals are `InvalidAttribute`.
///
/// ```compile_fail
/// let _ = scxml::ScxmlError::InvalidHistoryKind(String::new());
/// ```
mod the_removed_variants_are_gone {}

/// Convenience alias.
pub type Result<T> = std::result::Result<T, ScxmlError>;

/// The quantity a `LimitExceeded` reports.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Limit {
    /// Bytes of one input document or archive.
    InputBytes,
    /// States of the chart.
    States,
    /// Transitions of the chart, which are also the rows of the resolved chart.
    Transitions,
    /// Actions of the chart, counted through if and foreach. The XState
    /// writers count with it the copies of actions a machine would write:
    /// a row's actions once more for each distinct name of its event past
    /// the first.
    Actions,
    /// Nesting of actions through if and foreach.
    ActionNesting,
    /// The sum over all states of the transitions effective on each.
    EffectiveTransitions,
    /// The actions of those effective transitions that a state inherits.
    InheritedActions,
    /// The targets of those effective transitions that a state inherits.
    InheritedTargets,
    /// Transition targets and initial ids in the whole chart.
    Targets,
    /// Targets of one transition, or ids of one initial list.
    TransitionTargets,
    /// Bytes of one attribute value.
    AttributeBytes,
    /// Bytes of one element or attribute name in the untrusted path.
    NameBytes,
    /// Namespace declarations in scope at once.
    NamespaceBindings,
    /// Nesting of elements of any kind, skipped elements included.
    ElementNesting,
    /// Nesting of arrays and objects in a JSON document.
    JsonNesting,
    /// The total of entry-set ids of the resolved chart: bounded by
    /// `ResolveLimits::max_entry_ids` in `resolve` and `resolve_with`, all
    /// entry sets together. In the limit pass of the untrusted entries the
    /// entry sets of the transitions and of the history defaults are bounded
    /// by `InputLimits::max_transitions`; `actual` is their count, or the
    /// limit plus one when the build stopped before the count ended.
    EntryIds,
    /// Steps through the defaults of history states, over every list of the
    /// chart that names one: bounded by `InputLimits::max_history_steps` in
    /// the untrusted entries and by `ResolveLimits::max_history_steps` in
    /// `ResolvedChart::from_json_with`. `actual` is the limit plus one, since
    /// the count stops there.
    HistorySteps,
}

impl fmt::Display for Limit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InputBytes => "input bytes",
            Self::States => "states",
            Self::Transitions => "transitions",
            Self::Actions => "actions",
            Self::ActionNesting => "action nesting",
            Self::EffectiveTransitions => "effective transitions",
            Self::InheritedActions => "inherited actions",
            Self::InheritedTargets => "inherited transition targets",
            Self::Targets => "targets",
            Self::TransitionTargets => "targets of one transition",
            Self::AttributeBytes => "attribute bytes",
            Self::NameBytes => "name bytes",
            Self::NamespaceBindings => "namespace declarations in scope",
            Self::ElementNesting => "element nesting",
            Self::JsonNesting => "JSON nesting",
            Self::EntryIds => "states listed by entry sets",
            Self::HistorySteps => "steps through history defaults",
        })
    }
}

/// What a repeated id that `DuplicateId` reports belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum IdKind {
    /// A data item.
    Data,
    /// A send.
    Send,
    /// An invoke.
    Invoke,
}

impl fmt::Display for IdKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Data => "data",
            Self::Send => "send",
            Self::Invoke => "invoke",
        })
    }
}

/// The field of the model a string that the sanitiser refused stands in.
///
/// Where a field holds either a value or an expression, each arm is a value
/// of its own: the value arm is an identifier or literal text, the
/// expression arm an expression, and a caller acts on them differently.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Field {
    /// An id of the chart's initial list.
    ChartInitial,
    /// The chart's name.
    ChartName,
    /// The chart's version.
    ChartVersion,
    /// The chart's namespace.
    ChartXmlns,
    /// The chart's data model language.
    ChartDatamodel,
    /// The id of a data item.
    DataId,
    /// The expression of a data item.
    DataExpr,
    /// The source of a data item.
    DataSrc,
    /// The inline content of a data item.
    DataContent,
    /// The id of a state.
    StateId,
    /// An id of a state's initial list.
    StateInitial,
    /// A descriptor of a transition's event attribute.
    TransitionEvent,
    /// The condition of a transition.
    TransitionCond,
    /// A target of a transition.
    TransitionTarget,
    /// The delay of a transition.
    TransitionDelay,
    /// The event of a raise.
    RaiseEvent,
    /// The event of a send, the value arm.
    SendEvent,
    /// The event of a send, the expression arm.
    SendEventExpr,
    /// The id of a send, the value arm.
    SendId,
    /// The location a send writes its id to, the expression arm of its id.
    SendIdLocation,
    /// The target of a send, the value arm.
    SendTarget,
    /// The target of a send, the expression arm.
    SendTargetExpr,
    /// The delay of a send, the value arm.
    SendDelay,
    /// The delay of a send, the expression arm.
    SendDelayExpr,
    /// The type of a send, the value arm.
    SendType,
    /// The type of a send, the expression arm.
    SendTypeExpr,
    /// A name of the namelist of a send.
    SendNamelist,
    /// The content of a send, the inline arm.
    SendContent,
    /// The content of a send, the expression arm.
    SendContentExpr,
    /// The name of a param of a send, an invoke or done data.
    ParamName,
    /// The expression of a param of a send, an invoke or done data.
    ParamExpr,
    /// The location of a param of a send, an invoke or done data.
    ParamLocation,
    /// The location of an assign.
    AssignLocation,
    /// The value of an assign, the expression arm.
    AssignExpr,
    /// The value of an assign, the inline content arm.
    AssignContent,
    /// The label of a log.
    LogLabel,
    /// The expression of a log.
    LogExpr,
    /// The send id of a cancel, the value arm.
    CancelSendId,
    /// The send id of a cancel, the expression arm.
    CancelSendIdExpr,
    /// The condition of an if or an elseif.
    IfCond,
    /// The array of a foreach.
    ForeachArray,
    /// The item of a foreach.
    ForeachItem,
    /// The index of a foreach.
    ForeachIndex,
    /// The content of a script, the chart's script included.
    ScriptContent,
    /// The id of an invoke, the value arm.
    InvokeId,
    /// The location an invoke writes its id to, the expression arm of its id.
    InvokeIdLocation,
    /// The type of an invoke, the value arm.
    InvokeType,
    /// The type of an invoke, the expression arm.
    InvokeTypeExpr,
    /// The source of an invoke, the value arm.
    InvokeSrc,
    /// The source of an invoke, the expression arm.
    InvokeSrcExpr,
    /// A name of the namelist of an invoke.
    InvokeNamelist,
    /// The content of an invoke, the inline arm.
    InvokeContent,
    /// The content of an invoke, the expression arm.
    InvokeContentExpr,
    /// The content of done data, the inline arm.
    DoneDataContent,
    /// The content of done data, the expression arm.
    DoneDataContentExpr,
    /// The name of a custom action.
    CustomActionName,
    /// The name of a param of a custom action.
    CustomActionParamName,
    /// The value of a param of a custom action.
    CustomActionParamValue,
    /// The name of an extension attribute.
    ExtensionName,
    /// The value of an extension attribute.
    ExtensionValue,
}

impl fmt::Display for Field {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ChartInitial => "chart initial",
            Self::ChartName => "chart name",
            Self::ChartVersion => "chart version",
            Self::ChartXmlns => "chart xmlns",
            Self::ChartDatamodel => "chart datamodel",
            Self::DataId => "data item id",
            Self::DataExpr => "data expr",
            Self::DataSrc => "data src",
            Self::DataContent => "data content",
            Self::StateId => "state id",
            Self::StateInitial => "state initial",
            Self::TransitionEvent => "event name",
            Self::TransitionCond => "guard name",
            Self::TransitionTarget => "transition target",
            Self::TransitionDelay => "delay",
            Self::RaiseEvent => "raise event",
            Self::SendEvent => "send event",
            Self::SendEventExpr => "send eventexpr",
            Self::SendId => "send id",
            Self::SendIdLocation => "send idlocation",
            Self::SendTarget => "send target",
            Self::SendTargetExpr => "send targetexpr",
            Self::SendDelay => "send delay",
            Self::SendDelayExpr => "send delayexpr",
            Self::SendType => "send type",
            Self::SendTypeExpr => "send typeexpr",
            Self::SendNamelist => "send namelist",
            Self::SendContent => "send content",
            Self::SendContentExpr => "send content expr",
            Self::ParamName => "param name",
            Self::ParamExpr => "param expr",
            Self::ParamLocation => "param location",
            Self::AssignLocation => "assign location",
            Self::AssignExpr => "assign expr",
            Self::AssignContent => "assign content",
            Self::LogLabel => "log label",
            Self::LogExpr => "log expr",
            Self::CancelSendId => "cancel sendid",
            Self::CancelSendIdExpr => "cancel sendidexpr",
            Self::IfCond => "if cond",
            Self::ForeachArray => "foreach array",
            Self::ForeachItem => "foreach item",
            Self::ForeachIndex => "foreach index",
            Self::ScriptContent => "script content",
            Self::InvokeId => "invoke id",
            Self::InvokeIdLocation => "invoke idlocation",
            Self::InvokeType => "invoke type",
            Self::InvokeTypeExpr => "invoke typeexpr",
            Self::InvokeSrc => "invoke src",
            Self::InvokeSrcExpr => "invoke srcexpr",
            Self::InvokeNamelist => "invoke namelist",
            Self::InvokeContent => "invoke content",
            Self::InvokeContentExpr => "invoke content expr",
            Self::DoneDataContent => "donedata content",
            Self::DoneDataContentExpr => "donedata content expr",
            Self::CustomActionName => "custom action name",
            Self::CustomActionParamName => "custom action param name",
            Self::CustomActionParamValue => "custom action param value",
            Self::ExtensionName => "extension attribute name",
            Self::ExtensionValue => "extension attribute value",
        })
    }
}

/// What is wrong with a string that the sanitiser refused.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TextFault {
    /// The string is empty, which an identifier position does not allow.
    Empty,
    /// The string holds this character, the first one its position does not allow.
    Character(char),
    /// The string is longer than its bound.
    TooLong {
        /// The bound, in bytes.
        limit: usize,
        /// The length of the string, in bytes.
        actual: usize,
    },
    /// An event token made of allowed characters is no event descriptor.
    NotEventDescriptor,
    /// Inline content the XML writer writes as itself, between the tags of its element, is not well-formed element content there, or does not read back as itself: markup that does not balance or that names an undeclared prefix, a `&` that starts no reference to a character or to one of the five predefined entities, `]]>` outside a CDATA section, a malformed comment or processing instruction, a declaration, or only XML white space where the reader keeps none.
    NotElementContent,
    /// A name begins or ends with XML white space (space, tab, line feed, carriage return), which the readers read without: the writers refuse it, since it would not read back as itself.
    WhiteSpaceAtEnd,
}

impl fmt::Display for TextFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("is empty"),
            Self::Character(c) if c.is_control() => {
                write!(f, "holds the character U+{:04X}", u32::from(*c))
            }
            Self::Character(c) => {
                let mut text = [0u8; 4];
                write!(
                    f,
                    "holds the character '{}'",
                    bounded(c.encode_utf8(&mut text))
                )
            }
            Self::TooLong { limit, actual } => {
                write!(f, "is longer than {limit} bytes ({actual})")
            }
            Self::NotEventDescriptor => f.write_str("is not an event descriptor"),
            Self::NotElementContent => {
                f.write_str("is not element content that reads back as written")
            }
            Self::WhiteSpaceAtEnd => f.write_str("begins or ends with XML white space"),
        }
    }
}

/// What XState and SCXML hold or run differently, the `gap` of `XStateMismatch`.
///
/// Each value says which direction finds it: the exporter (`to_xstate`),
/// the importer (the XState readers), or both.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum XStateGap {
    /// An event key or descriptor that is not one descriptor in both formats: empty, holding white space, or with a `*` that is not the whole key or its last token. Found by both.
    EventKey {
        /// The key or descriptor as written.
        key: String,
    },
    /// Two event keys or descriptors that XState matches in another order, or over other events, than SCXML. Found by both.
    MatchOrder {
        /// The earlier, or the exact, key.
        first: String,
        /// The later, the longer, or the wildcard key.
        second: String,
    },
    /// A wildcard transition below a state with a delayed transition, whose event XState hands to the child first. Found by both.
    WildcardBelowDelay {
        /// The state with the delayed transition.
        delayed: String,
    },
    /// A transition whose domain XState takes as a parallel state, which XState keeps where SCXML exits and enters it. Found by both.
    Domain {
        /// The parallel state XState keeps.
        domain: String,
    },
    /// A delay that XState holds otherwise or not exactly. Found by both.
    Delay {
        /// The delay or the `after` key as written.
        delay: String,
    },
    /// Two delays of one state that XState reads as one number of milliseconds. Found by import.
    DelayCollision {
        /// The first of the two keys.
        first: String,
        /// The second of the two keys.
        second: String,
    },
    /// Siblings that JavaScript lists in another order than written. Found by export.
    KeyOrder {
        /// The state written first.
        first: String,
        /// The state JavaScript lists first.
        second: String,
    },
    /// The machine id is also a state id. Found by both.
    MachineId {
        /// The machine id: the chart's name, or `(machine)`.
        id: String,
    },
    /// An initial that XState's `initial` cannot name: below the top level, below a child, or a second target. Found by export.
    Initial {
        /// The target that cannot be named.
        target: String,
    },
    /// A transition with both an event and a delay. Found by export.
    EventWithDelay,
    /// A transition with a quorum. Found by export.
    Quorum,
    /// A data item with a `src`. Found by export.
    DataSrc {
        /// The data item's id.
        id: String,
    },
    /// A data item whose value is not a JSON value the machine's context holds. Found by export.
    DataValue {
        /// The data item's id.
        id: String,
    },
    /// A data item declared in a state. Found by export.
    StateData {
        /// The data item's id.
        id: String,
    },
    /// A custom action that repeats a parameter name. Found by export.
    RepeatedParam {
        /// The action's name.
        action: String,
        /// The repeated parameter name.
        param: String,
    },
    /// A custom action whose name is in the `scxml.` space of the reserved form. Found by export.
    ReservedAction {
        /// The action's name.
        name: String,
    },
    /// A chart attribute XState JSON has no form for. Found by export.
    ChartAttribute {
        /// `binding`, `version` or `xmlns`.
        attribute: &'static str,
        /// The value the chart holds.
        value: String,
    },
    /// A transition that stays inside its source without `reenter`, which SCXML cannot express. Found by import.
    NoReenter {
        /// The source of the transition.
        state: String,
    },
    /// A state id or key that XState reads otherwise than as the id of one state: `*` or an id ending in `.*`, `__proto__`, an id that starts with `#`, or a property name of `Object.prototype` on a history state. Found by both.
    UnusableId {
        /// The id or key as written.
        id: String,
    },
    /// The chart's script, which XState JSON has no place for. Found by export.
    ChartScript,
    /// The done data of a final state, which XState evaluates in its own runtime. Found by export.
    DoneData {
        /// The final state.
        state: String,
    },
    /// The chart's data model language, which an XState machine has no place for. Found by export.
    DatamodelLanguage,
    /// A transition on the completion of a state that the bridge does not carry: the completion of a parallel state or of a state in one, refused whatever the chart's shape because XState counts a final child of a parallel state as a complete region, which SCXML does not have; a completion descriptor that also takes the completion of another state; a chart id no completion descriptor can name; a final state in a parallel state; and a `*` transition active together with a parallel state that has a final child, whose completion the chart raises when that child is entered and XState when the other regions complete. Found by both.
    Completion {
        /// The state whose completion it is.
        state: String,
    },
    /// The default of a history state that XState enters otherwise than SCXML: a default that names a history state, one with actions, a delay or the internal type, one that names the source of an internal transition into the history state, one that enters directly a compound state whose initial holds actions, which XState enters without running them, and the parent's default entry of a history state without a default when the parent's initial holds actions, which XState runs. Found by both.
    HistoryDefault {
        /// The history state.
        state: String,
    },
    /// An event key or descriptor in a namespace one of the two formats raises its own events in: `done`, `error` and `xstate`. Found by both.
    PlatformEvent {
        /// The key or descriptor as written.
        key: String,
    },
    /// Two targets of one transition or one history default that XState does not enter as one configuration, or that the Recommendation does not allow in one list: two states in one compound state, or a state and a state below it in either order. Found by both.
    TargetSet {
        /// The first of the two targets.
        first: String,
        /// The second of the two targets.
        second: String,
    },
    /// A wildcard transition that can take the event of a delayed transition XState hands to it otherwise than SCXML: a delay at or below it whose transitions all have guards, or a delay in another region of a parallel state. Found by export.
    WildcardTakesDelay {
        /// The state with the wildcard transition.
        wildcard: String,
        /// The state with the delayed transition.
        delayed: String,
    },
    /// An extension attribute of the chart, a state or a transition, which XState has no place for. Found by export.
    Extension {
        /// The attribute's local name in the extension namespace.
        name: String,
    },
    /// Eventless transitions in two regions of a parallel state, which XState selects in the order their states were entered where SCXML selects in document order, so that it runs their actions in another order or takes another of two that conflict. Found by the strict import; the lenient readers read it.
    EventlessOrder {
        /// The parallel state.
        state: String,
    },
    /// A compound state in a region of a parallel state whose `initial` holds actions, which XState enters without running them when a transition enters the parallel state through a target in another region, where SCXML enters the region by default and runs them. Found by the strict import; the lenient readers read it.
    RegionInitial {
        /// The compound state.
        state: String,
    },
    /// A compound state whose `initial` holds actions beside a shallow history state, which XState restores without running them, where SCXML enters it by default and runs them. Found by the strict import; the lenient readers read it.
    RestoredInitial {
        /// The compound state.
        state: String,
    },
}

impl fmt::Display for XStateGap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EventKey { key } => write!(
                f,
                "the event key '{}' is not one event descriptor in both formats",
                bounded(key)
            ),
            Self::MatchOrder { first, second } => write!(
                f,
                "the event keys '{}' and '{}' are matched in another order or over other events by XState",
                bounded(first),
                bounded(second)
            ),
            Self::WildcardBelowDelay { delayed } => write!(
                f,
                "a wildcard transition lies below state '{}', whose delay event XState hands to it first",
                bounded(delayed)
            ),
            Self::Domain { domain } => write!(
                f,
                "XState runs the transition with the parallel domain '{}', where SCXML exits and enters it",
                bounded(domain)
            ),
            Self::Delay { delay } => {
                write!(
                    f,
                    "the delay '{}' has no exact form in XState",
                    bounded(delay)
                )
            }
            Self::DelayCollision { first, second } => write!(
                f,
                "the delays '{}' and '{}' are one delay to XState",
                bounded(first),
                bounded(second)
            ),
            Self::KeyOrder { first, second } => write!(
                f,
                "JavaScript lists the state '{}' before '{}'",
                bounded(second),
                bounded(first)
            ),
            Self::MachineId { id } => {
                write!(f, "the machine id '{}' is also a state id", bounded(id))
            }
            Self::Initial { target } => write!(
                f,
                "the initial '{}' is not the one child XState's initial names",
                bounded(target)
            ),
            Self::EventWithDelay => f.write_str("a transition has both an event and a delay"),
            Self::Quorum => f.write_str("a quorum has no form in XState"),
            Self::Extension { name } => write!(
                f,
                "the extension attribute 'gnomes:{}' has no form in XState",
                bounded(name)
            ),
            Self::DataSrc { id } => write!(
                f,
                "the src of data item '{}' has no form in XState",
                bounded(id)
            ),
            Self::DataValue { id } => write!(
                f,
                "the value of data item '{}' is not a JSON value XState's context holds",
                bounded(id)
            ),
            Self::StateData { id } => write!(
                f,
                "data item '{}' belongs to a state, and XState's context to the machine",
                bounded(id)
            ),
            Self::RepeatedParam { action, param } => write!(
                f,
                "the custom action '{}' repeats the parameter '{}'",
                bounded(action),
                bounded(param)
            ),
            Self::ReservedAction { name } => write!(
                f,
                "the custom action '{}' has a name in the scxml. space",
                bounded(name)
            ),
            Self::ChartAttribute { attribute, value } => write!(
                f,
                "the {attribute} '{}' of the chart has no form in XState",
                bounded(value)
            ),
            Self::NoReenter { state } => write!(
                f,
                "a transition of state '{}' stays inside it without reenter, which SCXML cannot express",
                bounded(state)
            ),
            Self::UnusableId { id } => write!(
                f,
                "the id '{}' is one XState reads otherwise than as the id of one state",
                bounded(id)
            ),
            Self::ChartScript => f.write_str("the chart's script has no form in XState"),
            Self::DoneData { state } => write!(
                f,
                "the done data of state '{}' has no form in XState",
                bounded(state)
            ),
            Self::DatamodelLanguage => {
                f.write_str("the chart's data model language has no form in XState")
            }
            Self::Completion { state } => write!(
                f,
                "a transition on the completion of state '{}' is taken in other runs by XState than by SCXML",
                bounded(state)
            ),
            Self::HistoryDefault { state } => write!(
                f,
                "XState enters the default of history state '{}' otherwise than SCXML",
                bounded(state)
            ),
            Self::PlatformEvent { key } => write!(
                f,
                "the event key '{}' is in a namespace whose events one of the two formats raises for itself",
                bounded(key)
            ),
            Self::TargetSet { first, second } => write!(
                f,
                "XState does not enter the targets '{}' and '{}' as one configuration",
                bounded(first),
                bounded(second)
            ),
            Self::WildcardTakesDelay { wildcard, delayed } => write!(
                f,
                "the wildcard transition of state '{}' can take the delay event of state '{}', which XState hands to it otherwise than SCXML",
                bounded(wildcard),
                bounded(delayed)
            ),
            Self::EventlessOrder { state } => write!(
                f,
                "XState selects the eventless transitions of the regions of parallel state '{}' in the order their states were entered, where SCXML selects in document order",
                bounded(state)
            ),
            Self::RegionInitial { state } => write!(
                f,
                "XState enters state '{}', a region of a parallel state, without its initial's actions when a target lies in another region, where SCXML runs them",
                bounded(state)
            ),
            Self::RestoredInitial { state } => write!(
                f,
                "XState restores state '{}' through a shallow history without its initial's actions, where SCXML runs them",
                bounded(state)
            ),
        }
    }
}

/// An error kept as the cause of another, compared by identity or by its `Debug` text.
///
/// It dereferences to the error it holds and does not implement
/// `std::error::Error` itself, so `source()` of the error that holds it
/// returns the held error and a caller can downcast that.
#[derive(Clone)]
pub struct Cause(Arc<dyn std::error::Error + Send + Sync + 'static>);

impl Cause {
    /// Keep `error` as a cause.
    pub fn new(error: impl std::error::Error + Send + Sync + 'static) -> Self {
        Self(Arc::new(error))
    }

    /// The error held.
    pub fn get(&self) -> &(dyn std::error::Error + Send + Sync + 'static) {
        &*self.0
    }

    /// The error held, as a `T` when it is one.
    pub fn downcast_ref<T: std::error::Error + 'static>(&self) -> Option<&T> {
        let held: &(dyn std::error::Error + 'static) = &*self.0;
        held.downcast_ref::<T>()
    }
}

impl std::ops::Deref for Cause {
    type Target = dyn std::error::Error + Send + Sync + 'static;

    fn deref(&self) -> &Self::Target {
        &*self.0
    }
}

impl fmt::Debug for Cause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&*self.0, f)
    }
}

impl fmt::Display for Cause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&*self.0, f)
    }
}

impl PartialEq for Cause {
    /// Equal when both hold one allocation, or when the `Debug` texts of the
    /// two held errors are equal.
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0) || format!("{:?}", self.0) == format!("{:?}", other.0)
    }
}

impl Eq for Cause {}

/// Something a reader or a check noticed in a chart that it does not refuse.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum Warning {
    /// An element the XML reader does not read was skipped.
    SkippedElement {
        /// The element's name as written.
        element: String,
        /// The id of the state it stands in, `None` outside a state.
        state: Option<String>,
    },
    /// A transition's event attribute holds more than one descriptor.
    SeveralEventDescriptors {
        /// The source state of the transition.
        state: String,
        /// The index of the transition in that state's transitions.
        transition: usize,
    },
    /// A descriptor of a transition's event attribute matches the events of another one.
    EventPrefixOverlap {
        /// The source state of the transition.
        state: String,
        /// The index of the transition in that state's transitions.
        transition: usize,
    },
    /// A raise, or a send to the internal queue, stands inside an if or a foreach.
    NestedRaise {
        /// The state that holds it.
        state: String,
        /// The transition whose actions hold it, `None` for the state's own content.
        transition: Option<usize>,
    },
    /// A history state has no default transition of its own.
    HistoryWithoutDefault(String),
    /// An attribute the XML reader does not read was skipped.
    SkippedAttribute {
        /// The element's name as written.
        element: String,
        /// The attribute's name as written, or its canonical `gnomes:` name in the extension namespace.
        attribute: String,
        /// The id of the state the element is or stands in, `None` outside a state.
        state: Option<String>,
    },
    /// A key a lenient XState reader does not keep was dropped.
    DroppedKey {
        /// The JSON Pointer of the object that holds the key, empty for the machine.
        pointer: String,
        /// The key as written.
        key: String,
    },
    /// A lenient XState reader dropped a parallel state that a transition or a history default lists after every target below it. XState enters it as the configuration the other targets name, and those targets enter it anyway; the list left holds no state that is an ancestor of another, as the Recommendation requires. It is the one such list the lenient readers read.
    RedundantTarget {
        /// The JSON Pointer of the transition or the history default.
        pointer: String,
        /// The chart id of the target dropped.
        target: String,
    },
}

impl fmt::Display for Warning {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SkippedElement { element, state } => write!(
                f,
                "element <{}> was skipped{}",
                bounded(element),
                in_state(state)
            ),
            Self::SeveralEventDescriptors { state, transition } => write!(
                f,
                "transition {transition} of state '{}' names several event descriptors",
                bounded(state)
            ),
            Self::EventPrefixOverlap { state, transition } => write!(
                f,
                "a descriptor of transition {transition} of state '{}' matches the events of another",
                bounded(state)
            ),
            Self::NestedRaise { state, transition } => {
                write!(
                    f,
                    "an event is raised inside an if or a foreach in state '{}'",
                    bounded(state)
                )?;
                if let Some(transition) = transition {
                    write!(f, " (transition {transition})")?;
                }
                Ok(())
            }
            Self::HistoryWithoutDefault(state) => write!(
                f,
                "history state '{}' has no default transition",
                bounded(state)
            ),
            Self::SkippedAttribute {
                element,
                attribute,
                state,
            } => write!(
                f,
                "attribute '{}' on <{}> was skipped{}",
                bounded(attribute),
                bounded(element),
                in_state(state)
            ),
            Self::DroppedKey { pointer, key } => write!(
                f,
                "key '{}' in the object at '{}' was dropped",
                bounded(key),
                bounded(pointer)
            ),
            Self::RedundantTarget { pointer, target } => write!(
                f,
                "parallel state '{}' of the targets at '{}' was dropped, since the targets below it, listed before it, enter it",
                bounded(target),
                bounded(pointer)
            ),
        }
    }
}

/// The number of characters of input an error message shows by default.
pub(crate) const SHOWN_CHARS: usize = 64;

/// Input text as an error message shows it: every character escaped as
/// `Debug` escapes it, cut on a character boundary once the escaped text
/// would exceed the bound, with `...` marking the cut.
pub(crate) struct Bounded<'a> {
    text: &'a str,
    max: usize,
}

impl<'a> Bounded<'a> {
    /// Show `text` escaped and cut at `max` characters of escaped text.
    pub(crate) fn with_max(text: &'a str, max: usize) -> Self {
        Self { text, max }
    }
}

/// Show input text escaped and cut at [`SHOWN_CHARS`] characters.
pub(crate) fn bounded(text: &str) -> Bounded<'_> {
    Bounded::with_max(text, SHOWN_CHARS)
}

impl fmt::Display for Bounded<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut shown = 0usize;
        for ch in self.text.chars() {
            let escaped = ch.escape_debug();
            let width = escaped.len();
            if shown + width > self.max {
                return f.write_str("...");
            }
            shown += width;
            for c in escaped {
                f.write_char(c)?;
            }
        }
        Ok(())
    }
}

/// One optional part of an error's text, written by the helpers below.
struct Part<F: Fn(&mut fmt::Formatter<'_>) -> fmt::Result>(F);

impl<F: Fn(&mut fmt::Formatter<'_>) -> fmt::Result> fmt::Display for Part<F> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        (self.0)(f)
    }
}

/// ` on event 'x'` or ` without an event`, then ` with delay '..'` when
/// there is a delay.
pub(crate) fn conflict_key<'a>(
    event: &'a Option<EventDescriptor>,
    delay: &'a Option<IsoDuration>,
) -> impl fmt::Display + 'a {
    Part(move |f: &mut fmt::Formatter<'_>| {
        match event {
            Some(event) => write!(f, " on event '{}'", bounded(&event.to_string()))?,
            None => f.write_str(" without an event")?,
        }
        if let Some(delay) = delay {
            write!(f, " with delay '{delay}'")?;
        }
        Ok(())
    })
}

/// ` as the document element` (with ` in the namespace '..'` when there is
/// one) or ` inside <..>`, then ` in state '..'`.
pub(crate) fn element_place<'a>(
    namespace: &'a Option<String>,
    parent: &'a Option<String>,
    state: &'a Option<String>,
) -> impl fmt::Display + 'a {
    Part(move |f: &mut fmt::Formatter<'_>| {
        match parent {
            Some(parent) => write!(f, " inside <{}>", bounded(parent))?,
            None => {
                f.write_str(" as the document element")?;
                if let Some(namespace) = namespace {
                    write!(f, " in the namespace '{}'", bounded(namespace))?;
                }
            }
        }
        write!(f, "{}", in_state(state))
    })
}

/// ` in state '..'`, or nothing.
pub(crate) fn in_state(state: &Option<String>) -> impl fmt::Display + '_ {
    Part(move |f: &mut fmt::Formatter<'_>| match state {
        Some(state) => write!(f, " in state '{}'", bounded(state)),
        None => Ok(()),
    })
}

/// ` in state '..'`, then ` (transition i)`, then ` at '..'` for a JSON
/// Pointer, each when it is given.
pub(crate) fn place<'a>(
    state: &'a Option<String>,
    transition: &'a Option<usize>,
    pointer: &'a Option<String>,
) -> impl fmt::Display + 'a {
    Part(move |f: &mut fmt::Formatter<'_>| {
        write!(f, "{}", in_state(state))?;
        if let Some(transition) = transition {
            write!(f, " (transition {transition})")?;
        }
        if let Some(pointer) = pointer {
            write!(f, " at '{}'", bounded(pointer))?;
        }
        Ok(())
    })
}

/// The text of a serde_json error with the input it quotes escaped and cut:
/// serde writes unknown variant and field names as given, so its message is
/// shown through [`bounded`], followed by the position it reports.
#[cfg(any(feature = "json", feature = "xstate"))]
pub(crate) fn serde_message(error: &serde_json::Error) -> String {
    let text = error.to_string();
    let position = format!(" at line {} column {}", error.line(), error.column());
    match text.strip_suffix(position.as_str()) {
        Some(message) => format!("{}{position}", bounded(message)),
        None => bounded(&text).to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{State, Statechart};
    use crate::resolve::{DerivedField, IrTable, StateId, TransitionId};

    #[test]
    fn plain_identifier_is_shown_as_written() {
        assert_eq!(
            bounded("approval.quant-review_2").to_string(),
            "approval.quant-review_2"
        );
        assert_eq!(
            ScxmlError::DuplicateStateId {
                id: "draft".into(),
                index: 0
            }
            .to_string(),
            "duplicate state id 'draft'"
        );
    }

    #[test]
    fn control_characters_are_escaped_and_long_text_is_cut() {
        let text = format!("a\nb\u{1b}{}", "x".repeat(10_000));
        let shown = bounded(&text).to_string();
        assert!(!shown.contains('\n'));
        assert!(!shown.contains('\u{1b}'));
        assert!(shown.starts_with("a\\nb\\u{1b}"));
        assert!(shown.ends_with("..."));
        assert!(shown.chars().count() <= SHOWN_CHARS + 3);
    }

    #[test]
    fn cut_never_splits_a_character() {
        let text = "\u{e9}".repeat(100);
        let shown = bounded(&text).to_string();
        assert_eq!(shown, format!("{}...", "\u{e9}".repeat(SHOWN_CHARS)));
    }

    /// An input text with a line break and 10,000 characters after it.
    fn hostile() -> String {
        format!("\n{}", "x".repeat(10_000))
    }

    fn fingerprint(id: &str) -> crate::resolve::Fingerprint {
        crate::resolve::resolve(&Statechart::new(id, vec![State::atomic(id)]))
            .unwrap()
            .fingerprint()
    }

    /// One value of every variant whose fields hold input, each input field
    /// hostile.
    fn every_bounded_variant() -> Vec<ScxmlError> {
        let h = hostile;
        let gaps = vec![
            XStateGap::EventKey { key: h() },
            XStateGap::MatchOrder {
                first: h(),
                second: h(),
            },
            XStateGap::WildcardBelowDelay { delayed: h() },
            XStateGap::Domain { domain: h() },
            XStateGap::Delay { delay: h() },
            XStateGap::DelayCollision {
                first: h(),
                second: h(),
            },
            XStateGap::KeyOrder {
                first: h(),
                second: h(),
            },
            XStateGap::MachineId { id: h() },
            XStateGap::Initial { target: h() },
            XStateGap::EventWithDelay,
            XStateGap::Quorum,
            XStateGap::DataSrc { id: h() },
            XStateGap::DataValue { id: h() },
            XStateGap::StateData { id: h() },
            XStateGap::RepeatedParam {
                action: h(),
                param: h(),
            },
            XStateGap::ReservedAction { name: h() },
            XStateGap::ChartAttribute {
                attribute: "version",
                value: h(),
            },
            XStateGap::NoReenter { state: h() },
            XStateGap::UnusableId { id: h() },
            XStateGap::ChartScript,
            XStateGap::DoneData { state: h() },
            XStateGap::DatamodelLanguage,
            XStateGap::Completion { state: h() },
            XStateGap::HistoryDefault { state: h() },
            XStateGap::PlatformEvent { key: h() },
            XStateGap::TargetSet {
                first: h(),
                second: h(),
            },
            XStateGap::WildcardTakesDelay {
                wildcard: h(),
                delayed: h(),
            },
            XStateGap::Extension { name: h() },
            XStateGap::EventlessOrder { state: h() },
            XStateGap::RegionInitial { state: h() },
            XStateGap::RestoredInitial { state: h() },
        ];
        let mut all = vec![
            ScxmlError::MissingAttribute {
                element: "send",
                attribute: "event",
            },
            ScxmlError::InvalidAttribute {
                element: "transition",
                attribute: "type",
                value: h(),
            },
            ScxmlError::OutputRefused,
            ScxmlError::ForbiddenDeclaration,
            ScxmlError::UnexpectedElement {
                element: h(),
                namespace: Some(h()),
                parent: None,
                state: Some(h()),
            },
            ScxmlError::UnexpectedElement {
                element: h(),
                namespace: None,
                parent: Some(h()),
                state: None,
            },
            ScxmlError::UnexpectedAttribute {
                element: h(),
                attribute: h(),
                state: Some(h()),
            },
            ScxmlError::MissingElement {
                element: "transition",
                parent: "initial",
                state: Some(h()),
            },
            ScxmlError::UnexpectedKey {
                pointer: h(),
                key: h(),
            },
            ScxmlError::MissingKey {
                pointer: h(),
                key: "initial",
            },
            ScxmlError::InvalidValue {
                pointer: h(),
                value: h(),
            },
            ScxmlError::DepthLimitExceeded {
                state: h(),
                limit: 64,
            },
            ScxmlError::LimitExceeded {
                what: Limit::JsonNesting,
                limit: 1,
                actual: 2,
            },
            ScxmlError::UnsafeIdentifier {
                context: Field::StateId,
                state: Some(h()),
                transition: Some(1),
                id: h(),
                fault: TextFault::Character('\n'),
            },
            ScxmlError::UnsafeText {
                context: Field::LogExpr,
                state: None,
                transition: None,
                text: h(),
                fault: TextFault::TooLong {
                    limit: 4096,
                    actual: 10_001,
                },
            },
            ScxmlError::UnknownTarget {
                state: h(),
                transition: 0,
                target: h(),
            },
            ScxmlError::DuplicateStateId { id: h(), index: 3 },
            ScxmlError::InvalidInitial(h()),
            ScxmlError::UnknownInitial {
                state: h(),
                initial: h(),
            },
            ScxmlError::InitialNotDescendant {
                state: h(),
                initial: h(),
            },
            ScxmlError::IllegalInitialSet {
                state: Some(h()),
                first: h(),
                second: h(),
            },
            ScxmlError::IllegalTargetSet {
                state: h(),
                transition: 2,
                first: h(),
                second: h(),
            },
            ScxmlError::FinalHasTransitions(h()),
            ScxmlError::CompoundNoInitial(h()),
            ScxmlError::ParallelWithoutRegion(h()),
            ScxmlError::FinalInParallel {
                state: h(),
                parallel: h(),
            },
            ScxmlError::OrphanHistory(h()),
            ScxmlError::ChildrenNotAllowed(h()),
            ScxmlError::InitialNotAllowed(h()),
            ScxmlError::InitialActionsWithoutTarget(h()),
            ScxmlError::HistoryHasActions(h()),
            ScxmlError::ContentNotAllowed {
                state: h(),
                element: "invoke",
            },
            ScxmlError::EmptyStateId { index: 4 },
            ScxmlError::InvalidDelay {
                state: h(),
                transition: Some(0),
                delay: h(),
            },
            ScxmlError::EmptyEventDescriptor {
                state: h(),
                transition: 0,
                event: h(),
            },
            ScxmlError::InternalTargetNotDescendant {
                state: h(),
                transition: 0,
                target: h(),
            },
            ScxmlError::ZeroQuorum {
                state: h(),
                transition: 0,
            },
            ScxmlError::ConflictingTransitions {
                state: h(),
                transition: 1,
                event: Some(EventDescriptor::Prefix(h().into())),
                delay: IsoDuration::parse("PT1S").ok(),
            },
            ScxmlError::ConflictingTransitions {
                state: h(),
                transition: 1,
                event: None,
                delay: None,
            },
            ScxmlError::HistorySeveralTransitions(h()),
            ScxmlError::HistoryTransitionConditional(h()),
            ScxmlError::HistoryTransitionWithoutTarget(h()),
            ScxmlError::HistoryTargetOutsideParent {
                state: h(),
                target: h(),
            },
            ScxmlError::HistoryDefaultCycle(h()),
            ScxmlError::DuplicateId {
                kind: IdKind::Send,
                state: Some(h()),
                transition: None,
                id: h(),
            },
            ScxmlError::BlankIfCondition {
                state: h(),
                transition: Some(0),
            },
            ScxmlError::Unreachable(h()),
            ScxmlError::Deadlock(h()),
            ScxmlError::ErrorsOmitted {
                listed: 100,
                omitted: 5,
            },
            ScxmlError::Ir(IrError::UnknownFormat { found: h() }),
            ScxmlError::Ir(IrError::FingerprintMismatch {
                stated: fingerprint("a"),
                computed: fingerprint("b"),
            }),
            ScxmlError::Ir(IrError::OutOfRange {
                table: IrTable::Guards,
                index: 9,
                state: Some(StateId::new(1)),
                transition: Some(TransitionId::new(2)),
            }),
            ScxmlError::Ir(IrError::DerivedMismatch {
                field: DerivedField::HistoryDefault,
                state: None,
                transition: None,
            }),
            ScxmlError::SimNoTransition {
                state: h(),
                event: h(),
            },
            ScxmlError::SimFinal { state: h() },
            ScxmlError::SimGuardBlocked {
                state: h(),
                event: h(),
                guard: h(),
            },
            ScxmlError::SimQuorumBlocked {
                state: h(),
                event: h(),
                quorum: 3,
            },
            ScxmlError::SimStep(Cause::new(std::io::Error::other(h()))),
        ];
        for gap in gaps {
            all.push(ScxmlError::XStateMismatch {
                state: Some(h()),
                transition: Some(0),
                pointer: Some(h()),
                gap: gap.clone(),
            });
            all.push(ScxmlError::XStateMismatch {
                state: None,
                transition: None,
                pointer: None,
                gap,
            });
        }
        all
    }

    #[test]
    fn every_variant_displays_one_bounded_line() {
        let all = every_bounded_variant();
        for error in &all {
            let text = error.to_string();
            assert!(!text.chars().any(char::is_control), "{text:?}");
            assert!(!text.contains(&"x".repeat(SHOWN_CHARS)), "{text:?}");
        }
        // Every variant is built once above, the format variants aside.
        let mut names: Vec<String> = all
            .iter()
            .map(|e| {
                let debug = format!("{e:?}");
                debug
                    .split(|c: char| !c.is_ascii_alphanumeric())
                    .next()
                    .unwrap_or_default()
                    .to_string()
            })
            .collect();
        names.sort();
        names.dedup();
        assert_eq!(names.len(), 58 - 4, "{names:?}");
        // The format variants print their payload as given: the crate's
        // own constructions bound it.
        for (error, prefix) in [
            (ScxmlError::Xml("p".into()), "XML parse error: p"),
            (ScxmlError::Json("p".into()), "JSON parse error: p"),
            (ScxmlError::XState("p".into()), "XState JSON error: p"),
            (ScxmlError::Archive("p".into()), "archive error: p"),
        ] {
            assert_eq!(error.to_string(), prefix);
        }
    }

    #[test]
    fn xstate_mismatch_shows_its_pointer() {
        let at = |pointer: Option<&str>| ScxmlError::XStateMismatch {
            state: Some("a".into()),
            transition: Some(1),
            pointer: pointer.map(str::to_string),
            gap: XStateGap::Quorum,
        };
        let with = at(Some("/states/a")).to_string();
        assert!(with.contains(" at '/states/a'"), "{with}");
        assert_eq!(
            with,
            "a quorum has no form in XState in state 'a' (transition 1) at '/states/a'"
        );
        let without = at(None).to_string();
        assert!(!without.contains(" at "), "{without}");
    }

    #[test]
    fn sim_step_source_reaches_the_held_error() {
        use std::error::Error as _;
        let error = ScxmlError::SimStep(Cause::new(std::io::Error::other("x")));
        let source = error.source().expect("a source");
        assert!(source.downcast_ref::<std::io::Error>().is_some());
        let ScxmlError::SimStep(cause) = &error else {
            unreachable!()
        };
        assert_eq!(
            cause
                .downcast_ref::<std::io::Error>()
                .map(ToString::to_string),
            Some("x".to_string())
        );
        assert_eq!(cause.get().to_string(), "x");
    }

    #[test]
    fn causes_are_equal_by_pointer_or_by_debug_text() {
        let one = Cause::new(std::io::Error::other("x"));
        assert_eq!(one, one.clone());
        assert_eq!(
            Cause::new(std::io::Error::other("x")),
            Cause::new(std::io::Error::other("x"))
        );
        let long = "y".repeat(SHOWN_CHARS);
        let a = ScxmlError::SimStep(Cause::new(std::io::Error::other(format!("{long}a"))));
        let b = ScxmlError::SimStep(Cause::new(std::io::Error::other(format!("{long}b"))));
        assert_eq!(a.to_string(), b.to_string());
        assert_ne!(a, b);
    }

    #[test]
    fn ir_error_converts_into_the_chart_error() {
        use std::error::Error as _;
        let error = ScxmlError::from(IrError::UnknownLayout { found: 2 });
        assert!(matches!(
            error,
            ScxmlError::Ir(IrError::UnknownLayout { found: 2 })
        ));
        let source = error.source().expect("a source");
        assert_eq!(
            source.downcast_ref::<IrError>(),
            Some(&IrError::UnknownLayout { found: 2 })
        );
    }

    #[test]
    fn the_error_fits_the_size_clippy_allows() {
        let size = std::mem::size_of::<ScxmlError>();
        println!("size_of::<ScxmlError>() = {size}");
        assert!(size <= 128, "{size}");
    }
}
