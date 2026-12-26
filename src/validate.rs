#[cfg(feature = "xml")]
mod diagnose;
/// Liveness checks: reachability and deadlock detection.
pub mod liveness;
/// Structural well-formedness checks.
pub mod structural;

use std::collections::{HashMap, HashSet};

use serde::{Deserialize, Serialize};

use crate::Depth;
use crate::error::{Field, IdKind, Limit, Result, ScxmlError, TextFault, Warning};
use crate::model::action::MAX_ACTION_DEPTH;
use crate::model::statechart::Extension;
use crate::model::{
    Action, ActionKind, State, StateKind, Statechart, Transition, TransitionType, ValueOrExpr,
    Visit,
};
use crate::parse::xml_syntax::{ExtensionFault, extension_fault, first_non_ncname_char};
pub(crate) use crate::resolve::structure::{PreOrder, Sink, Stop};
use crate::resolve::{EventDescriptor, Fingerprint, IsoDuration};

#[cfg(feature = "xml")]
pub use diagnose::{Diagnosis, diagnose};

/// A persistable validation report for audit and governance evidence.
///
/// Contains the validation outcome, the errors found (as many as
/// [`validate_all`] returns), summary statistics, and metadata. Callers can
/// serialize this to JSON and store it alongside the workflow definition.
/// The report carries no signature. `validate_report_for_input`, with the
/// `xml` feature, binds it to the bytes it read and to the fingerprint of the resolved chart;
/// [`validate_report_with_hash`] records a caller's hash as given.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ValidationReport {
    /// Whether the chart passed all validation checks.
    pub valid: bool,
    /// The validation errors found (empty if valid), as listed by
    /// [`validate_all`].
    pub errors: Vec<String>,
    /// Number of states in the chart.
    pub state_count: usize,
    /// Number of transitions in the chart.
    pub transition_count: usize,
    /// Chart name, if present.
    pub chart_name: Option<String>,
    /// The chart's initial list, or, when it is empty, the first top-level
    /// state, which the chart enters by default; empty for a chart with no
    /// state.
    pub chart_initial: Vec<String>,
    /// Version of the scxml crate that performed the validation.
    pub crate_version: String,
    /// SHA-256 hex digest of the input: computed from the bytes read by
    /// `validate_report_for_input`, or the value a caller passed to
    /// [`validate_report_with_hash`], recorded as given and not verified.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub input_sha256: Option<String>,
    /// The fingerprint of the chart's resolved form, when the chart is valid
    /// and resolves; `None` otherwise.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ir_fingerprint: Option<Fingerprint>,
    /// The version of the canonical form behind `ir_fingerprint`, `None`
    /// when there is no fingerprint.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fingerprint_version: Option<u8>,
    /// What deserves a look and is not refused: the XML reader's warnings
    /// (from `validate_report_for_input`), then those of [`warnings`].
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub warnings: Vec<Warning>,
}

/// Validate a chart and produce a [`ValidationReport`].
///
/// To record which input was validated, use [`validate_report_with_hash`]
/// and provide the SHA-256 hex digest of the original input. It validates
/// under [`crate::DEFAULT_MAX_DEPTH`]; [`validate_report_with`] takes
/// another depth limit.
pub fn validate_report(chart: &Statechart) -> ValidationReport {
    validate_report_with_hash(chart, None)
}

/// Validate a chart and produce a [`ValidationReport`] with an input hash.
///
/// The `input_sha256` should be the hex-encoded SHA-256 digest of the original
/// SCXML or JSON input, computed by the caller before parsing. It is copied
/// into the report as supplied: this function neither computes nor checks
/// it, so the report names an input only as far as the caller's hash does.
/// It validates under [`crate::DEFAULT_MAX_DEPTH`];
/// [`validate_report_with`] takes another depth limit.
pub fn validate_report_with_hash(
    chart: &Statechart,
    input_sha256: Option<String>,
) -> ValidationReport {
    validate_report_with(chart, input_sha256, Depth::DEFAULT)
}

/// [`validate_report_with_hash`] with `max_depth` in place of
/// [`crate::DEFAULT_MAX_DEPTH`]: the errors are those of
/// [`validate_all_with`] at `max_depth`, and the fingerprint that of
/// [`resolve_with`](crate::resolve_with) under that depth limit. At
/// [`Depth::DEFAULT`] it is `validate_report_with_hash`, and with
/// `input_sha256` `None` it is [`validate_report`].
pub fn validate_report_with(
    chart: &Statechart,
    input_sha256: Option<String>,
    max_depth: Depth,
) -> ValidationReport {
    let order = PreOrder::new(chart);
    let errors = collect_errors(chart, &order, max_depth);
    let texts = errors.iter().map(ToString::to_string).collect();
    let found = warnings_in(&order);
    build_report(
        chart,
        &order,
        &errors,
        texts,
        input_sha256,
        found,
        max_depth,
    )
}

/// Read an XML document with `options`, validate the chart, and produce a
/// [`ValidationReport`] bound to the input: `input_sha256` is the SHA-256 of
/// the bytes of `xml`, computed here, and `ir_fingerprint` the fingerprint
/// of the resolved chart when it is valid. The warnings are the reader's,
/// then those of [`warnings`]. An error ends with the line and column of the
/// text it is about, as ` (line L, column C)`; the reader's error about the
/// markup ends with them in its own words.
///
/// The chart is validated, as [`validate_all_with`] does, and resolved for
/// its fingerprint under the depth limit it was read with,
/// [`XmlOptions::max_depth`](crate::parse::xml::XmlOptions::max_depth), so a
/// chart the reader keeps is not refused for its depth.
///
/// For an input that does not read, the report is not valid, holds the
/// read error as its one entry, counts no state and no transition, and
/// still carries `input_sha256`.
#[cfg(feature = "xml")]
pub fn validate_report_for_input(
    xml: &str,
    options: &crate::parse::xml::XmlOptions,
) -> ValidationReport {
    use sha2::{Digest, Sha256};
    use std::fmt::Write;

    let mut input_sha256 = String::with_capacity(64);
    for byte in Sha256::digest(xml.as_bytes()) {
        let _ = write!(input_sha256, "{byte:02x}");
    }
    let parsed = match crate::parse::xml::parse_xml_located(xml, options) {
        Ok(parsed) => parsed,
        Err(refusal) => {
            let text = match &refusal.item {
                // The text of such an error ends with its line and column.
                error @ ScxmlError::Xml(_) => error.to_string(),
                error => placed(error, refusal.span),
            };
            return ValidationReport {
                valid: false,
                errors: vec![text],
                state_count: 0,
                transition_count: 0,
                chart_name: None,
                chart_initial: Vec::new(),
                crate_version: crate::VERSION.to_string(),
                input_sha256: Some(input_sha256),
                ir_fingerprint: None,
                fingerprint_version: None,
                warnings: Vec::new(),
            };
        }
    };
    let order = diagnose::order_under(&parsed.chart, options);
    let (errors, texts): (Vec<ScxmlError>, Vec<String>) =
        diagnose::placed_errors(&parsed.chart, &order, &parsed.spans, options)
            .into_iter()
            .map(|error| {
                let text = placed(&error.item, error.span);
                (error.item, text)
            })
            .unzip();
    let mut found = parsed.warnings;
    found.extend(warnings_in(&order));
    build_report(
        &parsed.chart,
        &order,
        &errors,
        texts,
        Some(input_sha256),
        found,
        options.max_depth(),
    )
}

/// The text of `error` with the line and column where `span` starts.
#[cfg(feature = "xml")]
fn placed(error: &ScxmlError, span: crate::parse::xml::Span) -> String {
    format!("{error} (line {}, column {})", span.line, span.column)
}

/// The report of a chart, its errors and their texts. The states and the
/// transitions are counted over `order`, the chart's states in pre-order,
/// which the errors and the warnings were found over, and the fingerprint is
/// that of `resolve_with` under the depth limit `max_depth` when there is no
/// error.
fn build_report(
    chart: &Statechart,
    order: &PreOrder<'_>,
    errors: &[ScxmlError],
    texts: Vec<String>,
    input_sha256: Option<String>,
    warnings: Vec<Warning>,
    max_depth: Depth,
) -> ValidationReport {
    let state_count = order.nodes.len();
    let transition_count = order
        .nodes
        .iter()
        .map(|node| node.state.transitions.len())
        .sum();
    let ir_fingerprint = if errors.is_empty() {
        crate::resolve::resolve_with(
            chart,
            &crate::resolve::ResolveLimits::default().with_max_depth(max_depth),
        )
        .ok()
        .map(|resolved| resolved.fingerprint())
    } else {
        None
    };
    ValidationReport {
        valid: errors.is_empty(),
        errors: texts,
        state_count,
        transition_count,
        chart_name: chart.name.as_ref().map(|n| n.to_string()),
        chart_initial: crate::resolve::chart_default_entry(chart)
            .iter()
            .map(ToString::to_string)
            .collect(),
        crate_version: crate::VERSION.to_string(),
        input_sha256,
        fingerprint_version: ir_fingerprint
            .as_ref()
            .map(|_| crate::resolve::FINGERPRINT_VERSION),
        ir_fingerprint,
        warnings,
    }
}

/// Run all validation passes (structural, liveness, semantic). Fails on the
/// first error.
///
/// Its depth limit is [`crate::DEFAULT_MAX_DEPTH`]: a state deeper than it is
/// [`DepthLimitExceeded`](ScxmlError::DepthLimitExceeded).
/// [`validate_with`] runs the same rules with a depth limit the caller
/// gives, and `sanitize::check` with the caller's `InputLimits::max_depth`.
///
/// The error is the first entry [`validate_all`] would return: both run the
/// same rules in the same order (empty and duplicate ids, the chart's
/// initial state, per-state structure, transition targets, liveness,
/// semantic rules, the data model).
///
/// Beyond the standard's structure, it refuses what the XML form cannot
/// carry, so a chart that passes reads back from its XML:
///
/// - a state, history or data id that is empty or holds white space;
/// - an id of a state, a data item, a send or an invocation, or the
///   `sendid` of a cancel, written as a value, that is not an NCName, the
///   type the Recommendation gives ids (`xsd:ID`, `xsd:IDREF`), as
///   [`UnsafeIdentifier`](ScxmlError::UnsafeIdentifier) naming its first
///   character that breaks the rule. An empty send, invoke or cancel id is
///   not checked, nor is a target or initial id, which must name a state;
/// - a data id declared twice;
/// - a history state with entry or exit actions, children or an initial;
/// - an action nested deeper than [`MAX_ACTION_DEPTH`] below a top-level
///   action, as [`LimitExceeded`](ScxmlError::LimitExceeded) of
///   [`Limit::ActionNesting`], once per state;
/// - last, in document order, extension data of the chart, a state or a
///   transition that one element cannot carry: a name that is not an XML
///   name without a colon ([`UnsafeIdentifier`](ScxmlError::UnsafeIdentifier)
///   of [`Field::ExtensionName`]), and the name `quorum` or a name one
///   element carries twice
///   ([`UnexpectedAttribute`](ScxmlError::UnexpectedAttribute)).
///
/// It also refuses, each by its variant: a transition delay that
/// [`IsoDuration::parse`] refuses, or a send delay (its value) that both it
/// and [`IsoDuration::parse_css_time`] refuse
/// ([`InvalidDelay`](ScxmlError::InvalidDelay)); an event attribute that
/// [`EventDescriptor::parse_list`] refuses, one that holds no token or a
/// `.` or `.*` token, as `resolve` does
/// ([`EmptyEventDescriptor`](ScxmlError::EmptyEventDescriptor)); two
/// guardless transitions of one state that share a descriptor and a delay
/// ([`ConflictingTransitions`](ScxmlError::ConflictingTransitions)); an
/// `<if>` or `<elseif>` with a blank condition
/// ([`BlankIfCondition`](ScxmlError::BlankIfCondition)); and a send id or an
/// invoke id written twice ([`DuplicateId`](ScxmlError::DuplicateId)).
/// Expressions are the caller's to evaluate and are not checked.
pub fn validate(chart: &Statechart) -> Result<()> {
    validate_with(chart, Depth::DEFAULT)
}

/// [`validate`] with `max_depth` in place of [`crate::DEFAULT_MAX_DEPTH`]:
/// the same rules in the same order, and a state deeper than `max_depth` is
/// [`DepthLimitExceeded`](ScxmlError::DepthLimitExceeded) with that limit.
/// No other rule depends on the depth, so a chart it accepts at a limit
/// above the default is one `validate` accepts but for the depth of its
/// states. At [`Depth::DEFAULT`] it is `validate`.
///
/// A chart deeper than the default, checked at its own depth:
///
/// ```rust
/// use scxml::model::{State, Statechart, Transition};
/// use scxml::{Depth, ScxmlError, validate, validate_with};
///
/// // l0 (depth 0) to l100 (depth 100), each the child of the one before,
/// // and l100 leads back to l0.
/// let mut state = State::atomic("l100");
/// state.transitions.push(Transition::new("go", "l0"));
/// for i in (0..100).rev() {
///     let child = state.id.clone();
///     state = State::compound(format!("l{i}"), child, vec![state]);
/// }
/// let chart = Statechart::new("l0", vec![state]);
///
/// assert!(matches!(
///     validate(&chart),
///     Err(ScxmlError::DepthLimitExceeded { limit: 64, .. })
/// ));
/// let deep = Depth::new(100).expect("within the ceiling");
/// assert_eq!(validate_with(&chart, deep), Ok(()));
/// ```
pub fn validate_with(chart: &Statechart, max_depth: Depth) -> Result<()> {
    validate_to_depth(chart, max_depth.get(), IdRule::NcName)
}

/// The rule, beyond the white-space rule, that validation applies to the id
/// of a state, a data item, a send or an invocation, and to the `sendid` of
/// a cancel.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum IdRule {
    /// An NCName, the type the Recommendation gives ids. [`validate`] applies
    /// it.
    NcName,
    /// No rule beyond white space. The untrusted JSON entry and the strict
    /// XState entry apply it, so they keep the ids the lenient readers keep:
    /// a chart JSON id such as `2`, and an XState state key, a JavaScript
    /// property name such as `0` or `10`.
    #[cfg(any(feature = "json", feature = "xstate"))]
    Key,
}

impl IdRule {
    /// The first character of `id` this rule refuses.
    fn fault(self, id: &str) -> Option<char> {
        if self == Self::NcName {
            first_non_ncname_char(id)
        } else {
            None
        }
    }
}

/// [`validate`] with `max_depth` in place of its depth limit and `ids` as
/// its rule for written ids.
pub(crate) fn validate_to_depth(chart: &Statechart, max_depth: usize, ids: IdRule) -> Result<()> {
    let mut sink = Sink::first_error();
    let _ = run_all(chart, &PreOrder::new(chart), max_depth, ids, &mut sink);
    sink.into_result()
}

/// Run all validation passes and collect the errors found.
///
/// Returns an empty `Vec` if the chart is valid. Unlike [`validate`], this
/// does not stop at the first error; it reports structural, liveness and
/// semantic issues in one pass, in the order [`validate`] checks them, so
/// its first entry is the error [`validate`] returns. Every unreachable
/// state and every deadlocked state is listed. A guardless conflict is
/// reported once per state, event and delay.
///
/// The list is bounded: after 1,000 errors it stops collecting and ends
/// with one [`ScxmlError::ErrorsOmitted`] that says how many further errors
/// were omitted.
///
/// Its depth limit is [`crate::DEFAULT_MAX_DEPTH`];
/// [`validate_all_with`] takes another.
pub fn validate_all(chart: &Statechart) -> Vec<ScxmlError> {
    validate_all_with(chart, Depth::DEFAULT)
}

/// [`validate_all`] with `max_depth` in place of
/// [`crate::DEFAULT_MAX_DEPTH`]: the same rules in the same order, and a
/// state deeper than `max_depth` is
/// [`DepthLimitExceeded`](ScxmlError::DepthLimitExceeded) with that limit.
/// Its first entry is the error [`validate_with`] returns at `max_depth`,
/// and at [`Depth::DEFAULT`] it is `validate_all`.
pub fn validate_all_with(chart: &Statechart, max_depth: Depth) -> Vec<ScxmlError> {
    collect_errors(chart, &PreOrder::new(chart), max_depth)
}

/// [`validate_all_with`] under the depth limit of `limits`, with the steps
/// through the defaults of history states bounded by its
/// [`max_history_steps`](crate::sanitize::InputLimits::max_history_steps),
/// as the untrusted readers bound them: the rules on the lists of `initial`
/// and `target` follow those defaults, and a chart that needs more steps
/// than the bound ends the list, where the rules stopped, with
/// [`LimitExceeded`](ScxmlError::LimitExceeded) of
/// [`Limit::HistorySteps`]. With `usize::MAX` as the bound it is
/// `validate_all_with` at the depth limit of `limits`.
///
/// ```rust
/// use scxml::model::{HistoryKind, State, Statechart, Transition};
/// use scxml::sanitize::InputLimits;
/// use scxml::{Limit, ScxmlError, validate_all_within};
///
/// // Entering `h` takes two steps through defaults: to `g`, then to `a`.
/// let mut h = State::history("h", HistoryKind::Shallow);
/// h.transitions.push(Transition::eventless("g"));
/// let mut g = State::history("g", HistoryKind::Shallow);
/// g.transitions.push(Transition::eventless("a"));
/// let mut a = State::atomic("a");
/// a.transitions.push(Transition::new("go", "h"));
/// let chart = Statechart::new("p", vec![State::compound("p", "a", vec![h, g, a])]);
///
/// assert_eq!(validate_all_within(&chart, &InputLimits::default()), Vec::new());
/// let one = InputLimits::default().with_max_history_steps(1);
/// assert_eq!(
///     validate_all_within(&chart, &one),
///     vec![ScxmlError::LimitExceeded { what: Limit::HistorySteps, limit: 1, actual: 2 }]
/// );
/// ```
#[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
pub fn validate_all_within(
    chart: &Statechart,
    limits: &crate::sanitize::InputLimits,
) -> Vec<ScxmlError> {
    let order = PreOrder::new(chart).with_max_history_steps(limits.max_history_steps());
    collect_errors(chart, &order, limits.max_depth())
}

/// Every rule, once, in the order both [`validate`] and [`validate_all`]
/// report them, with the depth limit `max_depth`, over the states of
/// `order`, the chart's states in pre-order.
fn run_all<'a>(
    chart: &'a Statechart,
    order: &PreOrder<'a>,
    max_depth: usize,
    ids: IdRule,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    crate::resolve::structure::check_structure(chart, order, max_depth, sink)?;
    liveness::check_liveness(chart, order, sink)?;
    let repeated = check_semantics(order, ids, sink)?;
    check_data_model(chart, order, ids, sink)?;
    report_repeated_ids(repeated, sink)?;
    check_extensions(chart, order, sink)
}

/// The errors of [`validate_all_with`] at `max_depth`, over the states of
/// `order`, the chart's states in pre-order.
fn collect_errors<'a>(
    chart: &'a Statechart,
    order: &PreOrder<'a>,
    max_depth: Depth,
) -> Vec<ScxmlError> {
    let mut sink = Sink::collect();
    let _ = run_all(chart, order, max_depth.get(), IdRule::NcName, &mut sink);
    sink.into_list()
}

/// Extension data one element of the XML form cannot carry: of the chart,
/// then of each state and each of its transitions in document order, the
/// first fault of each element's list.
fn check_extensions(
    chart: &Statechart,
    tree: &PreOrder<'_>,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    sink.at(None);
    report_extensions("scxml", None, None, &chart.extensions, sink)?;
    for (i, node) in tree.nodes.iter().enumerate() {
        sink.at(Some(i));
        let state = node.state;
        let element = match state.kind {
            StateKind::Final => "final",
            StateKind::Parallel => "parallel",
            StateKind::History(_) => "history",
            StateKind::Atomic | StateKind::Compound => "state",
        };
        let id = Some(state.id.as_str());
        report_extensions(element, id, None, &state.extensions, sink)?;
        for (transition, t) in state.transitions.iter().enumerate() {
            report_extensions("transition", id, Some(transition), &t.extensions, sink)?;
        }
    }
    Ok(())
}

/// The first fault of the extension data of one element, `element` the
/// element's name and `state` and `transition` its place.
fn report_extensions(
    element: &str,
    state: Option<&str>,
    transition: Option<usize>,
    list: &[Extension],
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    match extension_fault(list) {
        Some((extension, ExtensionFault::Name(fault))) => sink.push(ScxmlError::UnsafeIdentifier {
            context: Field::ExtensionName,
            state: state.map(str::to_string),
            transition,
            id: extension.name.to_string(),
            fault,
        }),
        Some((extension, ExtensionFault::Unexpected)) => {
            sink.push(ScxmlError::UnexpectedAttribute {
                element: element.to_string(),
                attribute: format!("gnomes:{}", extension.name),
                state: state.map(str::to_string),
            })
        }
        None => Ok(()),
    }
}

// ── Semantic rules ─────────────────────────────────────────────────────────────

/// One transition of a state as the semantic rules read it: its delay and
/// its event attribute, each parsed once, for the rule that reports it and
/// for the conflict rule.
struct Row {
    /// The delay as the conflict rule compares it, with its value; `None`
    /// when the delay does not parse.
    delay: Option<(DelayKey, Option<IsoDuration>)>,
    /// The event attribute.
    events: Events,
}

/// The event attribute of a [`Row`].
enum Events {
    /// No attribute: the row is eventless.
    Eventless,
    /// An attribute that [`EventDescriptor::parse_list`] refuses.
    Refused,
    /// The canonical descriptors of the attribute.
    Listed(Vec<EventDescriptor>),
}

impl Row {
    /// The keys the conflict rule compares the row by: `None` for an
    /// eventless row, else each canonical descriptor; `None` in place of the
    /// keys when the attribute does not parse.
    fn keys(&self) -> Option<impl Iterator<Item = Option<&EventDescriptor>>> {
        let (eventless, listed): (bool, &[EventDescriptor]) = match &self.events {
            Events::Eventless => (true, &[]),
            Events::Refused => return None,
            Events::Listed(list) => (false, list),
        };
        Some(
            eventless
                .then_some(None)
                .into_iter()
                .chain(listed.iter().map(Some)),
        )
    }
}

/// A send id or an invoke id written a second time: its kind, the state
/// that writes it with its pre-order position, the transition whose actions hold it (`None` for the
/// state's own content and for an invoke) and the id.
type Repeat<'a> = (IdKind, (usize, &'a State), Option<usize>, &'a str);

/// The send ids and invoke ids written as values so far, and the ones
/// written a second time, in document order. Also the send ids and cancel
/// `sendid`s written as values in the state the walk is in that the id rule
/// refuses, each with its field, its transition and its first character
/// that breaks the rule.
#[derive(Default)]
struct WrittenIds<'a> {
    sends: HashSet<&'a str>,
    invokes: HashSet<&'a str>,
    repeated: Vec<Repeat<'a>>,
    refused_ids: Vec<(Field, Option<usize>, &'a str, char)>,
}

/// Semantic rules beyond structural well-formedness, per state in document
/// order: its id, the send ids, cancel `sendid`s and invoke ids it writes as
/// values, each against `rule`; per transition its delay, its event,
/// internal targets and quorum; the delays of its sends; guardless
/// conflicts; the nesting of its actions. An empty id, white space in a
/// state id and a blank condition are rules of the structural pass, which
/// `resolve` runs as well.
///
/// Each delay and each event attribute is parsed once, for its own rule and
/// for the conflict rule, and one walk over each state's actions serves the
/// send delays, the nesting and the send ids. It returns the send ids and
/// invoke ids written a second time, which [`report_repeated_ids`] reports
/// after the data model.
fn check_semantics<'a>(
    tree: &PreOrder<'a>,
    rule: IdRule,
    sink: &mut Sink,
) -> std::result::Result<Vec<Repeat<'a>>, Stop> {
    let mut rows: Vec<Row> = Vec::new();
    let mut stack: ActionStack<'a> = Vec::new();
    let mut delays: Vec<(Option<usize>, &'a str)> = Vec::new();
    let mut ids = WrittenIds::default();
    for (i, node) in tree.nodes.iter().enumerate() {
        sink.at(Some(i));
        let state = node.state;
        // White space in an id is the structural pass's to report.
        if white_space_in(&state.id).is_none()
            && let Some(c) = rule.fault(&state.id)
        {
            sink.push(ScxmlError::UnsafeIdentifier {
                context: Field::StateId,
                state: Some(state.id.to_string()),
                transition: None,
                id: state.id.to_string(),
                fault: TextFault::Character(c),
            })?;
        }

        rows.clear();
        for (transition, t) in state.transitions.iter().enumerate() {
            let delay = delay_key(t);
            if let (None, Some(text)) = (&delay, &t.delay) {
                sink.push(ScxmlError::InvalidDelay {
                    state: state.id.to_string(),
                    transition: Some(transition),
                    delay: text.to_string(),
                })?;
            }
            let events = match &t.event {
                None => Events::Eventless,
                Some(event) => match EventDescriptor::parse_list(event) {
                    Some(list) => Events::Listed(list),
                    None => {
                        sink.push(ScxmlError::EmptyEventDescriptor {
                            state: state.id.to_string(),
                            transition,
                            event: event.to_string(),
                        })?;
                        Events::Refused
                    }
                },
            };
            // Internal transitions must target proper descendants of the source.
            if t.transition_type == TransitionType::Internal {
                for target in &t.targets {
                    if !tree.is_proper_descendant(i, target) {
                        sink.push(ScxmlError::InternalTargetNotDescendant {
                            state: state.id.to_string(),
                            transition,
                            target: target.to_string(),
                        })?;
                    }
                }
            }

            if t.quorum == Some(0) {
                sink.push(ScxmlError::ZeroQuorum {
                    state: state.id.to_string(),
                    transition,
                })?;
            }
            rows.push(Row { delay, events });
        }

        let past_bound = walk_actions((i, state), &mut stack, &mut delays, &mut ids, rule);
        for (transition, delay) in delays.drain(..) {
            sink.push(ScxmlError::InvalidDelay {
                state: state.id.to_string(),
                transition,
                delay: delay.to_string(),
            })?;
        }
        for (context, transition, id, c) in ids.refused_ids.drain(..) {
            sink.push(ScxmlError::UnsafeIdentifier {
                context,
                state: Some(state.id.to_string()),
                transition,
                id: id.to_string(),
                fault: TextFault::Character(c),
            })?;
        }
        check_conflicts(state, &rows, sink)?;
        if let Some(actual) = past_bound {
            sink.push(ScxmlError::LimitExceeded {
                what: Limit::ActionNesting,
                limit: MAX_ACTION_DEPTH,
                actual,
            })?;
        }
        for invoke in &state.invokes {
            let Some(ValueOrExpr::Value(id)) = &invoke.id else {
                continue;
            };
            if let Some(c) = rule.fault(id) {
                sink.push(ScxmlError::UnsafeIdentifier {
                    context: Field::InvokeId,
                    state: Some(state.id.to_string()),
                    transition: None,
                    id: id.to_string(),
                    fault: TextFault::Character(c),
                })?;
            }
            if !ids.invokes.insert(id.as_str()) {
                ids.repeated
                    .push((IdKind::Invoke, (i, state), None, id.as_str()));
            }
        }
    }
    Ok(ids.repeated)
}

/// The first XML white space character of `id`, which the XML reader trims
/// or refuses.
fn white_space_in(id: &str) -> Option<char> {
    id.chars().find(|c| matches!(c, ' ' | '\t' | '\n' | '\r'))
}

/// The stack of the action walk: each open list of actions, with the depth
/// of its actions (0 for a top-level list). One stack serves every state of
/// a pass.
type ActionStack<'a> = Vec<(std::slice::Iter<'a, Action>, usize)>;

/// Every action of a state, with the transition whose actions hold it
/// (`None` for the state's own content) and its depth below a top-level
/// action (0 for a top-level action, more inside an `<if>` or a
/// `<foreach>`), in the order of the state's action lists and in pre-order
/// within each. The walk keeps its own stack, `stack`, which it leaves
/// empty, so a deep tree costs no call depth; a list without actions is
/// passed over.
fn for_each_action<'a>(
    state: &'a State,
    stack: &mut ActionStack<'a>,
    mut visit: impl FnMut(&'a Action, Option<usize>, usize),
) {
    let lists = [
        (state.on_entry.as_slice(), None),
        (state.initial_actions.as_slice(), None),
        (state.on_exit.as_slice(), None),
    ]
    .into_iter()
    .chain(
        state
            .transitions
            .iter()
            .enumerate()
            .map(|(i, t)| (t.actions.as_slice(), Some(i))),
    )
    .chain(
        state
            .invokes
            .iter()
            .map(|invoke| (invoke.finalize.as_slice(), None)),
    );
    for (list, transition) in lists {
        if list.is_empty() {
            continue;
        }
        stack.push((list.iter(), 0));
        while let Some((iter, depth)) = stack.last_mut() {
            let depth = *depth;
            let Some(action) = iter.next() else {
                stack.pop();
                continue;
            };
            note_rule_step();
            visit(action, transition, depth);
            let inner = depth.saturating_add(1);
            match &action.kind {
                ActionKind::If {
                    actions,
                    else_ifs,
                    else_actions,
                    ..
                } => {
                    // Pushed last first, so the branches are visited in order.
                    if let Some(list) = else_actions {
                        stack.push((list.iter(), inner));
                    }
                    for branch in else_ifs.iter().rev() {
                        stack.push((branch.actions.iter(), inner));
                    }
                    stack.push((actions.iter(), inner));
                }
                ActionKind::Foreach { actions, .. } => stack.push((actions.iter(), inner)),
                _ => {}
            }
        }
    }
}

/// One walk over the actions of `state`, at the pre-order position `index`,
/// for three rules: it pushes onto
/// `delays` each send delay, its value arm, that is neither a CSS2 time nor
/// an ISO 8601 duration, with its transition (an expression is the caller's
/// to evaluate); it records each send id written as a value in `ids`, a
/// repeat of one, and each send id and cancel `sendid`, written as a
/// value, that `rule` refuses; and it returns the depth of the first action nested deeper
/// than [`MAX_ACTION_DEPTH`] below a top-level action, which is always
/// `MAX_ACTION_DEPTH + 1`, or `None` when every action lies within the
/// bound, as `action_depth_past_bound` finds it.
fn walk_actions<'a>(
    (index, state): (usize, &'a State),
    stack: &mut ActionStack<'a>,
    delays: &mut Vec<(Option<usize>, &'a str)>,
    ids: &mut WrittenIds<'a>,
    rule: IdRule,
) -> Option<usize> {
    let mut past_bound = None;
    for_each_action(state, stack, |action, transition, depth| {
        if depth > MAX_ACTION_DEPTH && past_bound.is_none() {
            past_bound = Some(depth);
        }
        if let ActionKind::Cancel {
            sendid: ValueOrExpr::Value(id),
        } = &action.kind
            && let Some(c) = rule.fault(id)
        {
            ids.refused_ids
                .push((Field::CancelSendId, transition, id.as_str(), c));
        }
        if let ActionKind::Send { id, delay, .. } = &action.kind {
            if let Some(ValueOrExpr::Value(id)) = id
                && let Some(c) = rule.fault(id)
            {
                ids.refused_ids
                    .push((Field::SendId, transition, id.as_str(), c));
            }
            if let Some(ValueOrExpr::Value(delay)) = delay
                && IsoDuration::parse_css_time(delay).is_err()
                && IsoDuration::parse(delay).is_err()
            {
                delays.push((transition, delay.as_str()));
            }
            if let Some(ValueOrExpr::Value(id)) = id
                && !ids.sends.insert(id.as_str())
            {
                ids.repeated
                    .push((IdKind::Send, (index, state), transition, id.as_str()));
            }
        }
    });
    past_bound
}

/// The delay of a row as two rows are compared: by interval when it has a
/// fixed length, else by its value.
#[derive(Clone, PartialEq, Eq, Hash)]
enum DelayKey {
    None,
    Interval(std::time::Duration),
    Value(IsoDuration),
}

/// The delay of a transition as a key, with its value; `None` when the
/// delay does not parse, which the delay rule reports.
fn delay_key(t: &Transition) -> Option<(DelayKey, Option<IsoDuration>)> {
    match &t.delay {
        None => Some((DelayKey::None, None)),
        Some(text) => {
            let delay = IsoDuration::parse(text).ok()?;
            let key = match delay.fixed() {
                Ok(interval) => DelayKey::Interval(interval),
                Err(_) => DelayKey::Value(delay),
            };
            Some((key, Some(delay)))
        }
    }
}

/// Conflicting transitions: two guardless rows of one state whose canonical
/// descriptor lists share a descriptor (or which are both eventless), with
/// equal delays: compared by interval when both have a fixed length, else by
/// value. The first of them always wins, so the second can never fire for
/// that descriptor. The later row is reported once per state and shared
/// key, in the order the keys first occur. A row whose delay or event does
/// not parse is left out: the delay rule reports the delay, and the
/// descriptor rule the event. `rows` holds each transition of the state as
/// [`check_semantics`] parsed it. One map per state keyed by descriptor and
/// delay, which borrows its keys from `rows`, keeps the rule linear in the
/// state's descriptors; a state with fewer than two rows compared has no
/// conflict and builds no map.
fn check_conflicts(state: &State, rows: &[Row], sink: &mut Sink) -> std::result::Result<(), Stop> {
    let compared = || {
        rows.iter()
            .zip(&state.transitions)
            .enumerate()
            .filter_map(|(row, (r, t))| {
                let delay = r.delay.as_ref().filter(|_| t.guard.is_none())?;
                Some((row, delay, r.keys()?))
            })
    };
    if compared().nth(1).is_none() {
        return Ok(());
    }
    type Key<'k> = (Option<&'k EventDescriptor>, &'k DelayKey);
    let mut first: HashMap<Key<'_>, usize> = HashMap::new();
    let mut found: Vec<(usize, usize, Option<&EventDescriptor>, Option<IsoDuration>)> = Vec::new();
    let mut reported: HashSet<Key<'_>> = HashSet::new();
    for (row, (delay, value), descriptors) in compared() {
        for descriptor in descriptors {
            note_rule_step();
            let key = (descriptor, delay);
            match first.get(&key) {
                Some(&earlier) if reported.insert(key) => {
                    found.push((earlier, row, descriptor, *value));
                }
                Some(_) => {}
                None => {
                    first.insert(key, row);
                }
            }
        }
    }
    found.sort_by_key(|(earlier, ..)| *earlier);
    for (_, transition, event, delay) in found {
        sink.push(ScxmlError::ConflictingTransitions {
            state: state.id.to_string(),
            transition,
            event: event.cloned(),
            delay,
        })?;
    }
    Ok(())
}

/// The data model: every data id, of the chart's data model and of every
/// state's, in document order, is non-empty, holds no white space, is not
/// refused by `rule`, and is declared once across them all.
fn check_data_model(
    chart: &Statechart,
    tree: &PreOrder<'_>,
    rule: IdRule,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    let mut seen: HashSet<&str> = HashSet::new();
    let items = chart.datamodel.items.iter().map(|item| (None, item)).chain(
        tree.nodes.iter().enumerate().flat_map(|(i, node)| {
            let state = node.state.id.as_str();
            node.state
                .datamodel
                .items
                .iter()
                .map(move |item| (Some((i, state)), item))
        }),
    );
    for (state, item) in items {
        let id = item.id.as_str();
        sink.at(state.map(|(i, _)| i));
        let owner = || state.map(|(_, id)| id.to_string());
        if id.is_empty() {
            sink.push(ScxmlError::UnsafeIdentifier {
                context: Field::DataId,
                state: owner(),
                transition: None,
                id: String::new(),
                fault: TextFault::Empty,
            })?;
        } else if let Some(c) = white_space_in(id).or_else(|| rule.fault(id)) {
            sink.push(ScxmlError::UnsafeIdentifier {
                context: Field::DataId,
                state: owner(),
                transition: None,
                id: id.to_string(),
                fault: TextFault::Character(c),
            })?;
        }
        if !seen.insert(id) {
            sink.push(ScxmlError::DuplicateId {
                kind: IdKind::Data,
                state: owner(),
                transition: None,
                id: id.to_string(),
            })?;
        }
    }
    Ok(())
}

/// The ids of sends and invokes: a send id or an invoke id written as a
/// value is declared once in the chart. `repeated` holds every repeat, in
/// document order, as [`check_semantics`] found them. Expressions are the
/// caller's to evaluate and are not checked.
fn report_repeated_ids(
    repeated: Vec<Repeat<'_>>,
    sink: &mut Sink,
) -> std::result::Result<(), Stop> {
    for (kind, (i, state), transition, id) in repeated {
        sink.at(Some(i));
        sink.push(ScxmlError::DuplicateId {
            kind,
            state: Some(state.id.to_string()),
            transition,
            id: id.to_string(),
        })?;
    }
    Ok(())
}

// ── Warnings ───────────────────────────────────────────────────────────────────

/// What a chart holds that validation does not refuse but that deserves a
/// look, per state in document order: a transition whose event attribute
/// holds several descriptors ([`Warning::SeveralEventDescriptors`]); one with
/// a descriptor that a descriptor of an earlier guardless row of the state,
/// with the same delay, properly covers, `x` before `x.y` or `*` before `a`
/// ([`Warning::EventPrefixOverlap`]): document order makes the earlier row
/// win for the events they share; a `<raise>`, or a `<send>` to
/// `#_internal`, inside an `<if>` or a `<foreach>`
/// ([`Warning::NestedRaise`]); a history state without a default transition
/// ([`Warning::HistoryWithoutDefault`]). The list is linear in the chart
/// and has no cap.
pub fn warnings(chart: &Statechart) -> Vec<Warning> {
    warnings_of(chart.walk().filter_map(|visit| match visit {
        Visit::Enter { state, .. } => Some(state),
        Visit::Leave { .. } => None,
    }))
}

/// The warnings of [`warnings`] for the states of `order`, a chart's states
/// in pre-order, which is document order.
fn warnings_in(order: &PreOrder<'_>) -> Vec<Warning> {
    warnings_of(order.nodes.iter().map(|node| node.state))
}

/// The warnings of [`warnings`] for `states`, a chart's states in document
/// order.
fn warnings_of<'a>(states: impl Iterator<Item = &'a State>) -> Vec<Warning> {
    let mut out = Vec::new();
    let mut scan = WarningScan::default();
    for state in states {
        scan.state(state, &mut out);
    }
    out
}

/// Scratch space of the warnings of one state after another.
#[derive(Default)]
struct WarningScan<'a> {
    rows: Vec<EventRow>,
    stack: ActionStack<'a>,
}

impl<'a> WarningScan<'a> {
    /// The warnings of `state`, put at the end of `out`.
    fn state(&mut self, state: &'a State, out: &mut Vec<Warning>) {
        prefix_warnings(state, &mut self.rows, out);
        for_each_action(state, &mut self.stack, |action, transition, depth| {
            let internal = match &action.kind {
                ActionKind::Raise { .. } => true,
                ActionKind::Send {
                    target: Some(ValueOrExpr::Value(target)),
                    ..
                } => target == "#_internal",
                _ => false,
            };
            if internal && depth > 0 {
                out.push(Warning::NestedRaise {
                    state: state.id.to_string(),
                    transition,
                });
            }
        });
        if matches!(state.kind, StateKind::History(_)) && state.transitions.is_empty() {
            out.push(Warning::HistoryWithoutDefault(state.id.to_string()));
        }
    }
}

/// A transition with an event attribute that parses and a delay that
/// parses, as the descriptor warnings read it.
struct EventRow {
    /// The transition's position in its state.
    transition: usize,
    /// Whether it has a guard.
    guarded: bool,
    /// Its delay as a key.
    delay: DelayKey,
    /// Its canonical descriptors.
    descriptors: Vec<EventDescriptor>,
}

/// The descriptor warnings of one state's transitions, found with a trie of
/// the descriptors of its earlier guardless rows per delay, its edges keyed
/// by node and dot segment, so the work is linear in the state's segments.
/// `rows` is scratch space, which every state reuses. A state with fewer
/// than two such rows builds no trie: no row has an earlier one to cover
/// it.
fn prefix_warnings(state: &State, rows: &mut Vec<EventRow>, out: &mut Vec<Warning>) {
    rows.clear();
    for (transition, t) in state.transitions.iter().enumerate() {
        let (Some((delay, _)), Some(event)) = (delay_key(t), t.event.as_deref()) else {
            continue;
        };
        let Some(descriptors) = EventDescriptor::parse_list(event) else {
            continue;
        };
        rows.push(EventRow {
            transition,
            guarded: t.guard.is_some(),
            delay,
            descriptors,
        });
    }
    let several = |row: &EventRow| Warning::SeveralEventDescriptors {
        state: state.id.to_string(),
        transition: row.transition,
    };
    if rows.len() < 2 {
        out.extend(
            rows.iter()
                .filter(|row| row.descriptors.len() > 1)
                .map(several),
        );
        return;
    }
    // Per delay: the root of its trie and whether `*` was seen. The nodes of
    // every trie: whether a descriptor ends there, and the edges.
    let mut roots: HashMap<&DelayKey, (usize, bool)> = HashMap::new();
    let mut ends: Vec<bool> = Vec::new();
    let mut edges: HashMap<(usize, &str), usize> = HashMap::new();
    let last = rows.len() - 1;
    for (at_row, row) in rows.iter().enumerate() {
        if row.descriptors.len() > 1 {
            out.push(several(row));
        }
        let trie = roots.get(&row.delay).copied();
        let covered = trie.is_some_and(|(root, any)| {
            row.descriptors.iter().any(|descriptor| match descriptor {
                EventDescriptor::Any => false,
                EventDescriptor::Prefix(name) => {
                    if any {
                        return true;
                    }
                    let mut at = root;
                    for (depth, segment) in name.split('.').enumerate() {
                        note_rule_step();
                        if depth > 0 && ends.get(at).copied().unwrap_or(false) {
                            return true;
                        }
                        match edges.get(&(at, segment)) {
                            Some(&next) => at = next,
                            None => return false,
                        }
                    }
                    false
                }
            })
        });
        if covered {
            out.push(Warning::EventPrefixOverlap {
                state: state.id.to_string(),
                transition: row.transition,
            });
        }
        // The last row covers no later one.
        if row.guarded || at_row == last {
            continue;
        }
        let (root, any) = roots.entry(&row.delay).or_insert_with(|| {
            ends.push(false);
            (ends.len() - 1, false)
        });
        for descriptor in &row.descriptors {
            match descriptor {
                EventDescriptor::Any => *any = true,
                EventDescriptor::Prefix(name) => {
                    let mut at = *root;
                    for segment in name.split('.') {
                        note_rule_step();
                        at = *edges.entry((at, segment)).or_insert_with(|| {
                            ends.push(false);
                            ends.len() - 1
                        });
                    }
                    if let Some(end) = ends.get_mut(at) {
                        *end = true;
                    }
                }
            }
        }
    }
}

/// Counts the steps of the conflict rule, the action walk and the warnings
/// in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_rule_step() {}

#[cfg(test)]
thread_local! {
    /// Steps the rules took on this thread.
    static RULE_STEPS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_rule_step() {
    RULE_STEPS.with(|v| v.set(v.get() + 1));
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;
    use crate::resolve::structure::DESCENDANT_VISITS;

    #[test]
    fn descendant_test_is_linear() {
        const CHILDREN: usize = 19_000;
        const TARGETS: usize = 71_000;
        let children: Vec<State> = (0..CHILDREN)
            .map(|i| State::atomic(format!("c{i}")))
            .collect();
        // A parallel state, so the targets in its regions are a legal set.
        let mut p = State::parallel("p", children);
        let mut t = Transition::new("e", "c0");
        t.transition_type = TransitionType::Internal;
        t.targets = (0..TARGETS)
            .map(|i| format!("c{}", i % CHILDREN).into())
            .collect();
        p.transitions.push(t);
        let chart = Statechart::new("p", vec![p]);

        DESCENDANT_VISITS.with(|v| v.set(0));
        assert_eq!(validate(&chart), Ok(()));
        let visits = DESCENDANT_VISITS.with(Cell::get);
        assert!(
            visits <= 200_000,
            "{visits} descendant visits for {TARGETS} targets"
        );
    }

    /// The steps the rules took while `f` ran on this thread.
    fn rule_steps(f: impl FnOnce()) -> u64 {
        RULE_STEPS.with(|v| v.set(0));
        f();
        RULE_STEPS.with(Cell::get)
    }

    /// A state of `rows` guardless transitions, each on a list of two
    /// descriptors, the first of three segments, with an entry action that
    /// raises in an `if`.
    fn many_rows(rows: usize, distinct: usize) -> Statechart {
        let mut a = State::atomic("a");
        for row in 0..rows {
            let name = row % distinct;
            a.transitions
                .push(Transition::new(format!("e{name}.x.y e{name}"), "a"));
        }
        a.on_entry.push(Action {
            kind: ActionKind::If {
                cond: "c".into(),
                actions: vec![Action {
                    kind: ActionKind::Raise { event: "r".into() },
                }],
                else_ifs: Vec::new(),
                else_actions: None,
            },
        });
        Statechart::new("a", vec![a])
    }

    #[test]
    fn the_warnings_pass_is_linear() {
        let small = rule_steps(|| {
            assert!(!warnings(&many_rows(1_000, 1_000)).is_empty());
        });
        let large = rule_steps(|| {
            assert!(!warnings(&many_rows(8_000, 8_000)).is_empty());
        });
        assert!(small > 0);
        assert!(large <= 8 * small + 8, "{small} steps, then {large}");
    }

    /// `inner` wrapped in `levels` actions, alternately the else branch of
    /// an `<if>` with an `<elseif>` and the body of a `<foreach>`.
    fn nest(inner: Action, levels: usize) -> Action {
        (0..levels).fold(inner, |action, level| {
            let kind = if level % 2 == 0 {
                ActionKind::If {
                    cond: "c".into(),
                    actions: vec![Action::raise("x")],
                    else_ifs: vec![crate::model::ElseIf {
                        cond: "d".into(),
                        actions: Vec::new(),
                    }],
                    else_actions: Some(vec![action]),
                }
            } else {
                ActionKind::Foreach {
                    array: "a".into(),
                    item: "i".into(),
                    index: None,
                    actions: vec![Action::send("y"), action],
                }
            };
            Action { kind }
        })
    }

    /// The nesting rule, found in the walk the semantic pass shares with the
    /// send rules, reports a state exactly when the model's own bound check
    /// finds an action past the bound, with the depth it finds, in every
    /// list a state holds, at the bound and around it.
    #[test]
    fn the_nesting_rule_agrees_with_the_model_bound() {
        use crate::model::action::{action_depth_past_bound, state_action_lists};

        for levels in MAX_ACTION_DEPTH - 2..=MAX_ACTION_DEPTH + 3 {
            for list in 0..4 {
                let action = nest(Action::raise("deep"), levels);
                let mut a = State::atomic("a");
                a.transitions.push(Transition::new("e", "a"));
                match list {
                    0 => a.on_entry.push(action),
                    1 => a.on_exit = vec![Action::log(None, None), action],
                    2 => a.transitions[0].actions.push(action),
                    _ => {
                        let mut invoke = crate::model::Invoke::new();
                        invoke.finalize.push(action);
                        a.invokes.push(invoke);
                    }
                }
                let expected = action_depth_past_bound(state_action_lists(&a));
                let chart = Statechart::new("a", vec![a]);
                let found: Vec<usize> = validate_all(&chart)
                    .into_iter()
                    .filter_map(|error| match error {
                        ScxmlError::LimitExceeded {
                            what: Limit::ActionNesting,
                            actual,
                            ..
                        } => Some(actual),
                        _ => None,
                    })
                    .collect();
                assert_eq!(
                    found,
                    expected.into_iter().collect::<Vec<_>>(),
                    "{levels} levels in list {list}"
                );
                assert_eq!(found.is_empty(), levels <= MAX_ACTION_DEPTH);
            }
        }
    }

    #[test]
    fn the_conflict_rule_is_linear() {
        // Every name twice, so every second row conflicts with an earlier one.
        let small = rule_steps(|| {
            let errors = validate_all(&many_rows(1_000, 500));
            assert!(
                errors
                    .iter()
                    .any(|e| matches!(e, ScxmlError::ConflictingTransitions { .. }))
            );
        });
        let large = rule_steps(|| {
            validate_all(&many_rows(8_000, 4_000));
        });
        assert!(small > 0);
        assert!(large <= 8 * small + 8, "{small} steps, then {large}");
    }
}
