//! Input sanitization and limits for untrusted statecharts.
//!
//! When accepting a statechart from an external source (PUT endpoints, file
//! uploads, admin editors), use `parse_untrusted` for SCXML and
//! `parse_json_untrusted` for JSON instead of `parse_xml` and `parse_json`,
//! and run `check` on a chart from any other source (XState, an archive,
//! the model API) before it reaches the exporters, `resolve` or the
//! simulator. All three run the limit, validation, identifier and text
//! checks of `check` against the same `InputLimits`. The two parsers also
//! apply `max_input_bytes`, and each refuses what its format can hide: a
//! DOCTYPE, overlong names and extension markup it neither reads nor keeps
//! in SCXML, an unknown key in JSON. `check_draft` runs only the limit and
//! text passes of `check`, for a chart that need not be valid yet, and
//! `check_input_bytes` applies `max_input_bytes` to input for any reader.

// The text above holds no intra-doc links: the module is also documented as
// `scxml::sanitize`, where the stable rustdoc resolves its links from the
// crate root and the nightly one from this module: a short link fails the
// first and an explicit one trips the second's redundant-link lint. Each
// item's own documentation links the others.

use crate::Depth;
use crate::error::{Field, Limit, Result, ScxmlError, TextFault};
use crate::model::action::MAX_ACTION_DEPTH;
use crate::model::statechart::Extension;
use crate::model::{
    Action, ActionKind, Content, DataValue, DoneData, Invoke, InvokeData, InvokeSource, Param,
    ParamValue, SendMessage, State, Statechart, ValueOrExpr,
};
use crate::validate::IdRule;

/// The longest value accepted in an identifier position, in bytes.
pub(crate) const MAX_IDENTIFIER_BYTES: usize = 256;

/// The longest extension name accepted, in bytes: the XML writers write the
/// name after `gnomes:`, and the untrusted XML reader bounds an attribute
/// name, its prefix included, at 256 bytes, so that a name accepted here is
/// written as one that reader reads back.
const MAX_EXTENSION_NAME_BYTES: usize = 256 - "gnomes:".len();

/// The longest value accepted in a free-form field, in bytes.
const MAX_FREEFORM_BYTES: usize = 4096;

/// Limits for untrusted input. Build with `InputLimits::default()` and the `with_` setters.
///
/// The XML reader applies `max_targets`, `max_targets_per_transition` and
/// `max_attribute_bytes` while it reads with limits, and the limit pass of
/// [`check`] applies the first two to every chart: the transition targets
/// and the ids of every initial list together, and each transition's
/// targets and each initial list alone. In the sanitiser every string is
/// already bounded by its position's length, so `max_attribute_bytes` adds
/// nothing there. Data items, params and invokes are bounded by the input
/// bytes only. The defaults refuse nothing that the untrusted entries
/// accept at their other defaults, but for
/// [`max_history_steps`](Self::max_history_steps).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct InputLimits {
    max_input_bytes: usize,
    max_states: usize,
    max_depth: Depth,
    max_transitions: usize,
    max_actions: usize,
    max_targets: usize,
    max_targets_per_transition: usize,
    max_attribute_bytes: usize,
    max_history_steps: usize,
}

impl InputLimits {
    /// Maximum input size in bytes (default: 1 MB).
    pub const fn max_input_bytes(&self) -> usize {
        self.max_input_bytes
    }

    /// The same limits with another [`max_input_bytes`](Self::max_input_bytes).
    pub const fn with_max_input_bytes(mut self, value: usize) -> Self {
        self.max_input_bytes = value;
        self
    }

    /// Maximum total number of states (default: 10,000).
    pub const fn max_states(&self) -> usize {
        self.max_states
    }

    /// The same limits with another [`max_states`](Self::max_states).
    pub const fn with_max_states(mut self, value: usize) -> Self {
        self.max_states = value;
        self
    }

    /// Maximum nesting depth (default: 20). A top-level state is at depth 0.
    ///
    /// It is the depth limit in force in every untrusted entry and in
    /// [`check`], up to [`Depth::CEILING`] (128), the greatest a [`Depth`]
    /// holds; a refusal reports it. It may lie above
    /// [`crate::DEFAULT_MAX_DEPTH`], the depth of [`crate::validate::validate`],
    /// `parse_xml` and `parse_json`, which keep theirs.
    ///
    /// It is also the depth limit of `parse_xml_with` with these limits
    /// (`XmlOptions::with_limits` or `XmlOptions::untrusted`): it replaces
    /// any depth `XmlOptions::with_max_depth` set before, and a later
    /// `XmlOptions::with_max_depth` changes nothing. To read XML at a depth
    /// with no other bound, use `XmlOptions::with_max_depth` without limits.
    pub const fn max_depth(&self) -> Depth {
        self.max_depth
    }

    /// The same limits with another [`max_depth`](Self::max_depth).
    pub const fn with_max_depth(mut self, value: Depth) -> Self {
        self.max_depth = value;
        self
    }

    /// Maximum number of transitions (default: 100,000). Also bounds the
    /// transitions effective on all states together (each state's own and
    /// every ancestor's), the targets of those transitions, and the states
    /// that the entry sets of `resolve` list for the transitions together:
    /// one entry set per transition and one per history state's default,
    /// the states it enters. A history default that writes no transition
    /// refers to the default entry it enters and lists none: its parent's,
    /// or, when the parent's initial names a history state, that of the
    /// parent's first child that is not a history state, with that child;
    /// so does one that writes those targets.
    ///
    /// The default entries of the compound and parallel states and the
    /// chart's initial entry are not counted against it. They list at most
    /// [`max_states`](Self::max_states) times one more than
    /// [`max_depth`](Self::max_depth) states together, since a
    /// state is entered by the default entry of each of its ancestors at
    /// most once and by the initial entry at most once, and `resolve_with`
    /// builds every entry set under a budget of this limit plus that bound.
    pub const fn max_transitions(&self) -> usize {
        self.max_transitions
    }

    /// The same limits with another [`max_transitions`](Self::max_transitions).
    pub const fn with_max_transitions(mut self, value: usize) -> Self {
        self.max_transitions = value;
        self
    }

    /// Maximum total number of actions across all states (default: 100,000).
    /// Also bounds the actions of the transitions effective on all states
    /// together.
    pub const fn max_actions(&self) -> usize {
        self.max_actions
    }

    /// The same limits with another [`max_actions`](Self::max_actions).
    pub const fn with_max_actions(mut self, value: usize) -> Self {
        self.max_actions = value;
        self
    }

    /// Maximum number of transition targets and initial ids in the whole
    /// chart (default: 100,000). The XML reader applies it while it reads
    /// with limits.
    pub const fn max_targets(&self) -> usize {
        self.max_targets
    }

    /// The same limits with another [`max_targets`](Self::max_targets).
    pub const fn with_max_targets(mut self, value: usize) -> Self {
        self.max_targets = value;
        self
    }

    /// Maximum number of targets of one transition, or ids of one initial
    /// list (default: 100,000). The XML reader applies it while it reads
    /// with limits.
    pub const fn max_targets_per_transition(&self) -> usize {
        self.max_targets_per_transition
    }

    /// The same limits with another
    /// [`max_targets_per_transition`](Self::max_targets_per_transition).
    pub const fn with_max_targets_per_transition(mut self, value: usize) -> Self {
        self.max_targets_per_transition = value;
        self
    }

    /// Maximum length of one attribute value in bytes, as written, before
    /// the value is normalised (default: 1 MB). The XML reader applies it
    /// while it reads with limits.
    pub const fn max_attribute_bytes(&self) -> usize {
        self.max_attribute_bytes
    }

    /// The same limits with another [`max_attribute_bytes`](Self::max_attribute_bytes).
    pub const fn with_max_attribute_bytes(mut self, value: usize) -> Self {
        self.max_attribute_bytes = value;
        self
    }

    /// Maximum number of steps through the defaults of history states
    /// (default: 1,000,000), over every target and initial list of the chart
    /// that names a history state: the ids each default followed holds, and
    /// the comparisons of what the list then stands for.
    ///
    /// The steps can grow with the square of the chart, or faster: many
    /// transitions into history states that share a long default, or a long
    /// chain of defaults that each name the next history state. An untrusted
    /// reader stops such a chart at this bound, as
    /// [`LimitExceeded`](ScxmlError::LimitExceeded) of
    /// [`Limit::HistorySteps`]. [`validate`](crate::validate::validate),
    /// [`resolve`](crate::resolve()) and
    /// `parse_xml` have no such bound: they refuse nothing for it, and take
    /// the time the steps need.
    ///
    /// A caller sets it in these places: here, for the untrusted readers,
    /// [`check`] and [`check_draft`], and through
    /// `XmlOptions::with_limits` or `XmlOptions::untrusted` for `diagnose` and
    /// `validate_report_for_input`; in
    /// [`ResolveLimits`](crate::ResolveLimits::with_max_history_steps) for
    /// `ResolvedChart::from_json_with`; and as `maxHistorySteps` in the
    /// `limits` of the npm package's `Chart.fromXml`, `Chart.fromJson`,
    /// `Chart.fromXstate` and `Chart.validateXml`.
    pub const fn max_history_steps(&self) -> usize {
        self.max_history_steps
    }

    /// The same limits with another [`max_history_steps`](Self::max_history_steps).
    pub const fn with_max_history_steps(mut self, value: usize) -> Self {
        self.max_history_steps = value;
        self
    }
}

impl Default for InputLimits {
    fn default() -> Self {
        Self {
            max_input_bytes: 1_048_576, // 1 MB
            max_states: 10_000,
            max_depth: DEFAULT_INPUT_DEPTH,
            max_transitions: 100_000,
            max_actions: 100_000,
            max_targets: 100_000,
            max_targets_per_transition: 100_000,
            max_attribute_bytes: 1_048_576,
            max_history_steps: 1_000_000,
        }
    }
}

/// The default of [`InputLimits::max_depth`].
const DEFAULT_INPUT_DEPTH: Depth = match Depth::new(20) {
    Some(depth) => depth,
    None => Depth::DEFAULT,
};

/// Parse and validate SCXML from an untrusted source with input limits.
///
/// ```rust
/// use scxml::sanitize::{parse_untrusted, InputLimits};
///
/// let xml = r#"
///     <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
///         <state id="a"><transition event="go" target="b"/></state>
///         <final id="b"/>
///     </scxml>
/// "#;
/// let chart = parse_untrusted(xml, &InputLimits::default()).unwrap();
/// assert_eq!(chart.initial, ["a"]);
/// ```
///
/// It is [`parse_xml_with`](crate::parse::xml::parse_xml_with) with
/// [`XmlOptions::untrusted`](crate::parse::xml::XmlOptions::untrusted)
/// followed by [`check`]:
/// 1. Parses the SCXML with the rules of [`parse_xml`](crate::parse::xml::parse_xml),
///    and every bound of `limits` while elements are read: the input size
///    first, then the state depth against `max_depth`, at most
///    [`Depth::CEILING`], the state, transition, action and target counts
///    and the length of an attribute value (each over its bound is
///    [`ScxmlError::LimitExceeded`], the depth
///    [`ScxmlError::DepthLimitExceeded`]); it also refuses a DOCTYPE
///    declaration in any letter case as [`ScxmlError::ForbiddenDeclaration`]
///    (prevents entity expansion attacks),
///    element and attribute names and state ids longer than 256 bytes (an id
///    with the refusal [`check`] has for it), any extension element the
///    parser does not read where it stands, and an extension attribute
///    where the model has no place for it; an extension attribute
///    of the chart, a state or a transition is kept as the element's
///    [`Extension`] data
/// 2. Runs [`check`] on the chart: limits, structural and liveness
///    validation, safe identifiers, and text
///
/// Returns the validated `Statechart` or an error.
#[cfg(feature = "xml")]
pub fn parse_untrusted(xml: &str, limits: &InputLimits) -> Result<Statechart> {
    let options = crate::parse::xml::XmlOptions::untrusted(limits.clone());
    let chart = crate::parse::xml::read_chart(xml, &options)?;
    check(&chart, limits)?;
    Ok(chart)
}

/// Parse and validate JSON from an untrusted source with input limits.
///
/// It reads JSON as [`parse_json`](crate::parse::json::parse_json) does,
/// refusing an unknown key at every level with an error naming the key and
/// keeping no call depth per level of states or of actions, with the depth
/// limit of `limits` (`max_depth`, at most [`Depth::CEILING`]) in place of
/// `parse_json`'s, and also applies the limits and runs the passes of
/// [`check`]: a text longer than `max_input_bytes` is refused first, as
/// [`ScxmlError::LimitExceeded`] of [`Limit::InputBytes`], and a fault of
/// [`check`] is named only for a text the reader refuses nothing in.
/// Validation here skips the NCName rule of
/// [`validate`](crate::validate::validate). The JSON readers keep an id such
/// as `2`, `-x` or `a:b` when each of its characters passes the identifier
/// pass, and `resolve` and the interpreter accept it. [`check`] and
/// `to_xml` refuse such an id.
///
/// ```rust
/// use scxml::parse::sanitize::{parse_json_untrusted, InputLimits};
///
/// let json = r#"{
///     "initial": ["a"],
///     "states": [
///         { "id": "a", "kind": "atomic",
///           "transitions": [{ "event": "go", "targets": ["b"] }] },
///         { "id": "b", "kind": "final" }
///     ]
/// }"#;
/// let chart = parse_json_untrusted(json, &InputLimits::default()).unwrap();
/// assert_eq!(chart.initial, ["a"]);
/// ```
///
/// Checks the input size and parses, as
/// [`parse_json_with`](crate::parse::json::parse_json_with) does, then runs
/// the passes of [`check`].
#[cfg(feature = "json")]
pub fn parse_json_untrusted(json: &str, limits: &InputLimits) -> Result<Statechart> {
    let chart = crate::parse::json::parse_json_with(json, limits)?;
    check_with(&chart, limits, Events::Descriptors, IdRule::Key)?;
    Ok(chart)
}

/// Check a chart from any source against the limits and rules of the
/// untrusted entry points.
///
/// The passes run in this order and stop at the first error:
/// 1. limits: states, transitions, actions, state depth (a depth over
///    `max_depth`, at most [`Depth::CEILING`], is
///    [`ScxmlError::DepthLimitExceeded`]), action nesting
///    through `<if>` (its own, `<elseif>` and `<else>` actions) and
///    `<foreach>` (at most 32 levels), and the transitions, inherited actions and
///    inherited targets that `resolve` would build for every state, and the
///    states the entry sets of the transitions and of the history defaults
///    would list, counted by [`crate::resolve_with`] against
///    `max_transitions` (its doc says how the default entries and the
///    initial entry are bounded), and the steps through the defaults of
///    history states against `max_history_steps`;
/// 2. the rules of [`crate::validate::validate`], with `max_depth` in place
///    of its depth limit, so that a chart within `max_depth` is not refused
///    for a depth past [`crate::DEFAULT_MAX_DEPTH`];
/// 3. identifiers: ids, guards, targets, the chart version and custom
///    action names and parameter names are non-empty and hold only
///    `A-Z a-z 0-9 _ - . :` (the delays of transitions and sends are parsed
///    by validation and refused there as [`ScxmlError::InvalidDelay`]); a
///    guard is one such identifier, a named predicate the caller resolves.
///    An event attribute is a list of event descriptors separated by
///    spaces, as SCXML reads it: each token is `*`, or a name of those
///    characters with an optional trailing `.*` or `.`. A token with a `*`
///    elsewhere, or with no name, is [`TextFault::NotEventDescriptor`], and
///    a character outside the set in a name is [`TextFault::Character`],
///    whichever comes first; the refusal names the whole attribute;
/// 4. the refusal of `resolve_with` in the limit pass, when it refused the
///    chart for a fault that validation did not find. `resolve_with` stops
///    at a refusal before it builds an entry set, so its entered states were
///    not counted, and such a chart is refused, never accepted uncounted;
/// 5. text: no control character in any string (tab, LF and CR are allowed
///    in free-form fields only) and no noncharacter U+FFFE or U+FFFF, which
///    XML 1.0 does not allow, at most 256 bytes in an identifier position
///    and 4,096 bytes in a free-form field; the name of an extension
///    attribute stands in an identifier position, at most 249 bytes so that
///    the writers' `gnomes:` and the name stay within the 256 bytes the
///    untrusted XML reader allows a name, and its value is free text.
///
/// # Errors
///
/// The limit pass refuses by [`ScxmlError::DepthLimitExceeded`] and
/// [`ScxmlError::LimitExceeded`], validation by its own variants, the fourth
/// pass by the variant of `resolve`, and the identifier and text passes by [`ScxmlError::UnsafeIdentifier`] for a
/// string in an identifier position and [`ScxmlError::UnsafeText`] for free
/// text, each naming the field, the state and the transition that hold the
/// string, and what is wrong with it.
///
/// ```rust
/// use scxml::parse::sanitize::{check, InputLimits};
/// use scxml::{State, Statechart, Transition};
///
/// let mut a = State::atomic("a");
/// a.transitions.push(Transition::new("go", "b"));
/// let chart = Statechart::new("a", vec![a, State::final_state("b")]);
/// assert!(check(&chart, &InputLimits::default()).is_ok());
/// ```
pub fn check(chart: &Statechart, limits: &InputLimits) -> Result<()> {
    check_with(chart, limits, Events::Descriptors, IdRule::NcName)
}

/// How the identifier pass reads an event attribute.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Events {
    /// As a list of SCXML event descriptors, the rule of [`check`].
    Descriptors,
    /// As one identifier, the rule of the strict XState entry, which reads
    /// an event key as one descriptor and refuses a `*` in it, since a
    /// wildcard in XState matches other events than in SCXML.
    #[cfg(feature = "xstate")]
    Identifier,
}

/// [`check`] with `events` as the rule of the identifier pass for event
/// attributes, and `ids` as validation's rule for written ids.
pub(crate) fn check_with(
    chart: &Statechart,
    limits: &InputLimits,
    events: Events,
    ids: IdRule,
) -> Result<()> {
    let unresolved = check_limits(chart, limits)?;
    crate::validate::validate_to_depth(chart, limits.max_depth().get(), ids)?;
    check_identifiers(chart, events)?;
    if let Some(refusal) = unresolved {
        return Err(refusal);
    }
    check_text(chart)
}

/// Check a chart that need not be valid yet (an editor's draft) against the
/// limits and the text rules of [`check`], without validation and without
/// the identifier rules.
///
/// Runs the first and the last pass of [`check`] (limits, then text) and
/// stops at the first error. A chart with an unreachable state, or with an
/// event label that holds a character no event descriptor holds, passes; a
/// control character or a string over its byte bound does not.
///
/// # Errors
///
/// A state deeper than `max_depth`, at most [`Depth::CEILING`], is
/// [`ScxmlError::DepthLimitExceeded`]; a count past its limit, actions
/// nested past 32 levels and, in a draft that [`crate::resolve_with`] reads,
/// too many entered states are [`ScxmlError::LimitExceeded`]. A draft that
/// `resolve_with` refuses (a target that names no state, an event attribute
/// that no descriptor list reads) builds no entry set, so its entered states
/// are not counted here: [`check`] refuses such a chart. A refusal of the
/// text pass is [`ScxmlError::UnsafeIdentifier`] for a string in an
/// identifier position and [`ScxmlError::UnsafeText`] for free text, each
/// naming the field, the state and the transition that hold the string, and
/// what is wrong with it.
///
/// ```rust
/// use scxml::sanitize::{InputLimits, check, check_draft};
/// use scxml::{State, Statechart, Transition};
///
/// // A draft: the state `later` is unreachable, and the event label holds a `?`.
/// let mut a = State::atomic("a");
/// a.transitions.push(Transition::new("Submit for review?", "b"));
/// let chart = Statechart::new(
///     "a",
///     vec![a, State::final_state("b"), State::final_state("later")],
/// );
/// let limits = InputLimits::default();
/// assert!(check_draft(&chart, &limits).is_ok());
/// assert!(check(&chart, &limits).is_err());
/// ```
pub fn check_draft(chart: &Statechart, limits: &InputLimits) -> Result<()> {
    check_limits(chart, limits)?;
    check_text(chart)
}

/// Refuse an input longer than `limits.max_input_bytes`, before it is parsed.
///
/// `len` is the length of the input in bytes. `parse_json_untrusted` and
/// `xstate::parse_xstate_untrusted` call it before they parse, and the XML
/// reader of `parse_untrusted` applies the same bound before it reads; a
/// caller with input for another reader calls it the same way.
///
/// # Errors
///
/// [`ScxmlError::LimitExceeded`] of [`Limit::InputBytes`], with the length
/// as `actual`.
///
/// ```rust
/// use scxml::sanitize::{InputLimits, check_input_bytes};
/// use scxml::{Limit, ScxmlError};
///
/// let limits = InputLimits::default().with_max_input_bytes(10);
/// assert!(check_input_bytes(10, &limits).is_ok());
/// assert_eq!(
///     check_input_bytes(11, &limits),
///     Err(ScxmlError::LimitExceeded { what: Limit::InputBytes, limit: 10, actual: 11 })
/// );
/// ```
pub fn check_input_bytes(len: usize, limits: &InputLimits) -> Result<()> {
    if len > limits.max_input_bytes {
        return Err(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit: limits.max_input_bytes,
            actual: len,
        });
    }
    Ok(())
}

// ── Limit pass ─────────────────────────────────────────────────────────

/// What a state inherits from its ancestors: the transitions effective on
/// it from above, their actions and their targets.
#[derive(Debug, Clone, Copy, Default)]
struct Inherited {
    rows: usize,
    actions: usize,
    targets: usize,
}

fn too_many(what: Limit, count: usize, limit: usize) -> ScxmlError {
    ScxmlError::LimitExceeded {
        what,
        limit,
        actual: count,
    }
}

/// Count one list of `count` targets or initial ids: the list against
/// `max_targets_per_transition`, then the running total against
/// `max_targets`.
fn count_targets(total: &mut usize, count: usize, limits: &InputLimits) -> Result<()> {
    if count > limits.max_targets_per_transition {
        return Err(too_many(
            Limit::TransitionTargets,
            count,
            limits.max_targets_per_transition,
        ));
    }
    *total = total.saturating_add(count);
    if *total > limits.max_targets {
        return Err(too_many(Limit::Targets, *total, limits.max_targets));
    }
    Ok(())
}

/// One walk over the state tree, nothing cloned, with an explicit stack of
/// one frame per level, so the depth bound is checked before a deeper level
/// is entered. Then, with every count and the depth within bounds, the entry
/// sets are measured by `resolve_with` under an entry budget of
/// `max_transitions` plus `max_states` times `max_depth + 1`, the most the
/// default entries and the initial entry can list (a state is entered by
/// the default entry of each ancestor at most once, and by the initial
/// entry at most once). The build stops past the budget; within it, the
/// states that the entry sets of the transitions and of the history
/// defaults list are counted exactly against `max_transitions`. A build
/// stopped past the budget lists more than `max_transitions` states for
/// them, since the other entry sets list at most the bound added.
///
/// Any other refusal of `resolve_with` comes before it builds an entry set.
/// It is returned as `Ok(Some(refusal))` and not raised here, so that the
/// validation that follows refuses first what it refuses too (the shared
/// structural pass, a delay), and [`check`] raises it after validation and
/// the identifier pass for what validation leaves to `resolve` (an event
/// attribute that no descriptor list reads). `Ok(None)`: the entry sets were
/// counted and are within the bound.
fn check_limits(chart: &Statechart, limits: &InputLimits) -> Result<Option<ScxmlError>> {
    let mut targets = 0usize;
    count_targets(&mut targets, chart.initial.len(), limits)?;
    let mut states = 0usize;
    let mut transitions = 0usize;
    let mut actions = 0usize;
    let mut rows = 0usize;
    let mut inherited_actions = 0usize;
    let mut inherited_targets = 0usize;

    let max_depth = limits.max_depth().get();
    let mut frames: Vec<(std::slice::Iter<'_, State>, usize, Inherited)> =
        vec![(chart.states.iter(), 0, Inherited::default())];
    while let Some((iter, depth, above)) = frames.last_mut() {
        let (depth, above) = (*depth, *above);
        let Some(state) = iter.next() else {
            frames.pop();
            continue;
        };

        states = states.saturating_add(1);
        if states > limits.max_states {
            return Err(too_many(Limit::States, states, limits.max_states));
        }
        if depth > max_depth {
            return Err(ScxmlError::DepthLimitExceeded {
                state: state.id.to_string(),
                limit: max_depth,
            });
        }

        let own_rows = state.transitions.len();
        transitions = transitions.saturating_add(own_rows);
        if transitions > limits.max_transitions {
            return Err(too_many(
                Limit::Transitions,
                transitions,
                limits.max_transitions,
            ));
        }
        count_targets(&mut targets, state.initial.len(), limits)?;
        for t in &state.transitions {
            count_targets(&mut targets, t.targets.len(), limits)?;
        }

        let mut own_actions = 0usize;
        let mut own_targets = 0usize;
        for t in &state.transitions {
            own_actions = own_actions.saturating_add(count_actions(&t.actions, 0)?);
            own_targets = own_targets.saturating_add(t.targets.len());
        }
        actions = actions
            .saturating_add(own_actions)
            .saturating_add(count_actions(&state.on_entry, 0)?)
            .saturating_add(count_actions(&state.initial_actions, 0)?)
            .saturating_add(count_actions(&state.on_exit, 0)?);
        for invoke in &state.invokes {
            actions = actions.saturating_add(count_actions(&invoke.finalize, 0)?);
        }
        if actions > limits.max_actions {
            return Err(too_many(Limit::Actions, actions, limits.max_actions));
        }

        let here = Inherited {
            rows: above.rows.saturating_add(own_rows),
            actions: above.actions.saturating_add(own_actions),
            targets: above.targets.saturating_add(own_targets),
        };
        rows = rows.saturating_add(here.rows);
        if rows > limits.max_transitions {
            return Err(too_many(
                Limit::EffectiveTransitions,
                rows,
                limits.max_transitions,
            ));
        }
        inherited_actions = inherited_actions.saturating_add(here.actions);
        if inherited_actions > limits.max_actions {
            return Err(too_many(
                Limit::InheritedActions,
                inherited_actions,
                limits.max_actions,
            ));
        }
        inherited_targets = inherited_targets.saturating_add(here.targets);
        if inherited_targets > limits.max_transitions {
            return Err(too_many(
                Limit::InheritedTargets,
                inherited_targets,
                limits.max_transitions,
            ));
        }

        if !state.children.is_empty() {
            frames.push((state.children.iter(), depth + 1, here));
        }
    }

    let defaults = limits
        .max_states
        .saturating_mul(max_depth.saturating_add(1));
    let budget = crate::resolve::ResolveLimits::default()
        .with_max_depth(limits.max_depth)
        .with_max_states(usize::MAX)
        .with_max_rows(usize::MAX)
        .with_max_entry_ids(limits.max_transitions.saturating_add(defaults));
    match crate::resolve::resolve_within(chart, &budget, limits.max_history_steps) {
        Ok(resolved) => {
            let entered = transition_entries(&resolved);
            if entered > limits.max_transitions {
                return Err(too_many(Limit::EntryIds, entered, limits.max_transitions));
            }
            Ok(None)
        }
        Err(ScxmlError::LimitExceeded {
            what: Limit::EntryIds,
            ..
        }) => Err(too_many(
            Limit::EntryIds,
            limits.max_transitions.saturating_add(1),
            limits.max_transitions,
        )),
        Err(
            refusal @ ScxmlError::LimitExceeded {
                what: Limit::HistorySteps,
                ..
            },
        ) => Err(refusal),
        Err(refusal) => Ok(Some(refusal)),
    }
}

/// The states the entry sets of the transitions and of the history
/// defaults of `resolved` list together.
fn transition_entries(resolved: &crate::resolve::ResolvedChart) -> usize {
    let rows = resolved
        .transitions
        .iter()
        .fold(0usize, |n, t| n.saturating_add(t.exit_entry.entry.len()));
    resolved
        .states
        .iter()
        .filter_map(|s| s.history_default.as_ref())
        .fold(rows, |n, d| match &d.entry {
            crate::resolve::HistoryDefaultEntry::Stored(stored) => {
                n.saturating_add(stored.entry.len())
            }
            crate::resolve::HistoryDefaultEntry::ParentsDefault
            | crate::resolve::HistoryDefaultEntry::SubstitutedChild => n,
        })
}

/// Count actions through `<if>` (its own actions, each `<elseif>`'s and the
/// `<else>` actions) and `<foreach>`, refusing nesting deeper than
/// [`MAX_ACTION_DEPTH`] before descending.
fn count_actions(actions: &[Action], depth: usize) -> Result<usize> {
    let mut count = 0usize;
    for action in actions {
        if depth > MAX_ACTION_DEPTH {
            return Err(too_many(Limit::ActionNesting, depth, MAX_ACTION_DEPTH));
        }
        count = count.saturating_add(1);
        for inner in nested_lists(action) {
            count = count.saturating_add(count_actions(inner, depth + 1)?);
        }
    }
    Ok(count)
}

/// The action lists nested in `action`, in document order: an `<if>`'s
/// own actions, each `<elseif>`'s and the `<else>` actions, or the actions
/// of a `<foreach>`.
fn nested_lists(action: &Action) -> Vec<&[Action]> {
    match &action.kind {
        ActionKind::If {
            actions,
            else_ifs,
            else_actions,
            ..
        } => std::iter::once(actions.as_slice())
            .chain(else_ifs.iter().map(|branch| branch.actions.as_slice()))
            .chain(else_actions.as_deref())
            .collect(),
        ActionKind::Foreach { actions, .. } => vec![actions.as_slice()],
        _ => Vec::new(),
    }
}

// ── Where a string stands ──────────────────────────────────────────────

/// The place of a string the identifier and text passes check: the state
/// that holds it, `None` for the chart, and the transition of that state,
/// `None` for the state's own content.
#[derive(Debug, Clone, Copy)]
struct At<'a> {
    state: Option<&'a str>,
    transition: Option<usize>,
}

impl<'a> At<'a> {
    const CHART: Self = Self {
        state: None,
        transition: None,
    };

    const fn state(id: &'a str) -> Self {
        Self {
            state: Some(id),
            transition: None,
        }
    }

    const fn transition(self, index: usize) -> Self {
        Self {
            state: self.state,
            transition: Some(index),
        }
    }

    /// The refusal of a string in an identifier position.
    fn identifier(self, context: Field, id: &str, fault: TextFault) -> ScxmlError {
        ScxmlError::UnsafeIdentifier {
            context,
            state: self.state.map(str::to_string),
            transition: self.transition,
            id: id.to_string(),
            fault,
        }
    }

    /// The refusal of a string in a free-text position.
    fn text(self, context: Field, text: &str, fault: TextFault) -> ScxmlError {
        ScxmlError::UnsafeText {
            context,
            state: self.state.map(str::to_string),
            transition: self.transition,
            text: text.to_string(),
            fault,
        }
    }
}

/// The check of one string in its field and place.
type Rule = fn(&str, Field, At<'_>) -> Result<()>;

// ── Identifier pass ────────────────────────────────────────────────────

fn check_identifiers(chart: &Statechart, events: Events) -> Result<()> {
    for initial in &chart.initial {
        validate_identifier(initial, Field::ChartInitial, At::CHART)?;
    }
    if let Some(name) = &chart.name {
        validate_identifier(name, Field::ChartName, At::CHART)?;
    }
    validate_identifier(&chart.version, Field::ChartVersion, At::CHART)?;
    if let Some(language) = &chart.datamodel_language {
        validate_identifier(language, Field::ChartDatamodel, At::CHART)?;
    }
    for item in &chart.datamodel.items {
        validate_identifier(&item.id, Field::DataId, At::CHART)?;
    }
    for state in chart.iter_all_states() {
        let at = At::state(&state.id);
        validate_identifier(&state.id, Field::StateId, at)?;
        for item in &state.datamodel.items {
            validate_identifier(&item.id, Field::DataId, at)?;
        }
        for init in &state.initial {
            validate_identifier(init, Field::StateInitial, at)?;
        }
        for (index, t) in state.transitions.iter().enumerate() {
            let at = at.transition(index);
            if let Some(event) = &t.event {
                match events {
                    Events::Descriptors => validate_descriptors(event, at)?,
                    #[cfg(feature = "xstate")]
                    Events::Identifier => {
                        validate_identifier(event, Field::TransitionEvent, at)?;
                    }
                }
            }
            if let Some(guard) = &t.guard {
                validate_identifier(guard, Field::TransitionCond, at)?;
            }
            for target in &t.targets {
                validate_identifier(target, Field::TransitionTarget, at)?;
            }
            for action in &t.actions {
                identifiers_in_action(action, at)?;
            }
        }
        for action in state
            .on_entry
            .iter()
            .chain(&state.initial_actions)
            .chain(&state.on_exit)
        {
            identifiers_in_action(action, at)?;
        }
        for invoke in &state.invokes {
            identifiers_in_invoke(invoke, at)?;
        }
        if let DoneData::Params(params) = &state.donedata {
            identifiers_in_params(params, at)?;
        }
    }
    Ok(())
}

/// Check that an identifier contains only safe characters.
///
/// Allows: alphanumeric, underscore, hyphen, dot, colon (for namespaced IDs).
/// Rejects: quotes, angle brackets, semicolons, backticks, control characters,
/// and anything else that could be used for injection. The character test
/// runs before the length test.
fn validate_identifier(id: &str, context: Field, at: At<'_>) -> Result<()> {
    if id.is_empty() {
        return Err(at.identifier(context, id, TextFault::Empty));
    }
    if let Some(ch) = id.chars().find(|&ch| !is_identifier_char(ch)) {
        return Err(at.identifier(context, id, TextFault::Character(ch)));
    }
    if id.len() > MAX_IDENTIFIER_BYTES {
        return Err(at.identifier(context, id, too_long(id, MAX_IDENTIFIER_BYTES)));
    }
    Ok(())
}

/// The check of [`check`] for the id of a state.
#[cfg(feature = "xml")]
pub(crate) fn check_state_id(id: &str) -> Result<()> {
    validate_identifier(id, Field::StateId, At::state(id))
}

/// Check an event attribute as a list of SCXML event descriptors: each
/// token of the attribute, split on XML white space, is `*`, or a name of
/// the identifier characters with an optional trailing `.*` or `.`. In a
/// token, the first character that breaks the rule decides the fault: a
/// `*` is [`TextFault::NotEventDescriptor`] and any other character outside
/// the set [`TextFault::Character`]; a token with no name is
/// `NotEventDescriptor`. The attribute is then bounded as an identifier is.
fn validate_descriptors(event: &str, at: At<'_>) -> Result<()> {
    let refuse = |fault| Err(at.identifier(Field::TransitionEvent, event, fault));
    let mut tokens = 0usize;
    for token in crate::model::xml_tokens(event) {
        tokens += 1;
        if token == "*" {
            continue;
        }
        let name = token
            .strip_suffix(".*")
            .or_else(|| token.strip_suffix('.'))
            .unwrap_or(token);
        if name.is_empty() {
            return refuse(TextFault::NotEventDescriptor);
        }
        if let Some(ch) = name.chars().find(|&ch| !is_identifier_char(ch)) {
            return refuse(if ch == '*' {
                TextFault::NotEventDescriptor
            } else {
                TextFault::Character(ch)
            });
        }
    }
    if tokens == 0 {
        return refuse(TextFault::Empty);
    }
    if event.len() > MAX_IDENTIFIER_BYTES {
        return refuse(too_long(event, MAX_IDENTIFIER_BYTES));
    }
    Ok(())
}

/// A character of an identifier: `A-Z a-z 0-9 _ - . :`.
const fn is_identifier_char(ch: char) -> bool {
    matches!(ch, 'a'..='z' | 'A'..='Z' | '0'..='9' | '_' | '-' | '.' | ':')
}

/// The fault of a value over `limit` bytes.
const fn too_long(value: &str, limit: usize) -> TextFault {
    TextFault::TooLong {
        limit,
        actual: value.len(),
    }
}

/// The identifier fields of an action. The match names every kind, so a new
/// kind fails to compile until it is checked here.
fn identifiers_in_action(action: &Action, at: At<'_>) -> Result<()> {
    match &action.kind {
        ActionKind::Raise { event } => validate_identifier(event, Field::RaiseEvent, at),
        ActionKind::Send {
            message,
            target: _,
            send_type: _,
            id,
            delay: _,
        } => {
            if let SendMessage::Event {
                event,
                namelist,
                params,
            } = message
            {
                if let ValueOrExpr::Value(event) = event {
                    validate_identifier(event, Field::SendEvent, at)?;
                }
                for name in namelist {
                    validate_identifier(name, Field::SendNamelist, at)?;
                }
                identifiers_in_params(params, at)?;
            }
            match id {
                Some(ValueOrExpr::Value(id)) => validate_identifier(id, Field::SendId, at),
                Some(ValueOrExpr::Expr(_)) | None => Ok(()),
            }
        }
        ActionKind::Assign { location, value: _ } => {
            validate_identifier(location, Field::AssignLocation, at)
        }
        ActionKind::Log { label: _, expr: _ } => Ok(()),
        ActionKind::Cancel { sendid } => match sendid {
            ValueOrExpr::Value(sendid) => validate_identifier(sendid, Field::CancelSendId, at),
            ValueOrExpr::Expr(_) => Ok(()),
        },
        ActionKind::If {
            cond: _,
            actions,
            else_ifs,
            else_actions,
        } => {
            for action in actions {
                identifiers_in_action(action, at)?;
            }
            for branch in else_ifs {
                for action in &branch.actions {
                    identifiers_in_action(action, at)?;
                }
            }
            for action in else_actions.iter().flatten() {
                identifiers_in_action(action, at)?;
            }
            Ok(())
        }
        ActionKind::Foreach {
            array: _,
            item,
            index,
            actions,
        } => {
            validate_identifier(item, Field::ForeachItem, at)?;
            if let Some(idx) = index {
                validate_identifier(idx, Field::ForeachIndex, at)?;
            }
            for action in actions {
                identifiers_in_action(action, at)?;
            }
            Ok(())
        }
        ActionKind::Script { content: _ } => Ok(()),
        ActionKind::Custom { name, params } => {
            validate_identifier(name, Field::CustomActionName, at)?;
            for (param, _) in params {
                validate_identifier(param, Field::CustomActionParamName, at)?;
            }
            Ok(())
        }
    }
}

/// The names of params are identifiers; their values are free-form.
fn identifiers_in_params(params: &[Param], at: At<'_>) -> Result<()> {
    params
        .iter()
        .try_for_each(|param| validate_identifier(&param.name, Field::ParamName, at))
}

/// The identifier fields of an invocation and its `<finalize>` actions. The
/// destructuring names every field, so a new one fails to compile until it
/// is checked here.
fn identifiers_in_invoke(invoke: &Invoke, at: At<'_>) -> Result<()> {
    let Invoke {
        id,
        invoke_type: _,
        source: _,
        autoforward: _,
        data,
        finalize,
    } = invoke;
    if let Some(ValueOrExpr::Value(id)) = id {
        validate_identifier(id, Field::InvokeId, at)?;
    }
    match data {
        InvokeData::Namelist(names) => {
            for name in names {
                validate_identifier(name, Field::InvokeNamelist, at)?;
            }
        }
        InvokeData::Params(params) => identifiers_in_params(params, at)?,
    }
    for action in finalize {
        identifiers_in_action(action, at)?;
    }
    Ok(())
}

// ── Text pass ──────────────────────────────────────────────────────────

/// A value in an identifier position: at most 256 bytes, no control
/// character and no noncharacter U+FFFE or U+FFFF.
fn identifier_text(value: &str, context: Field, at: At<'_>) -> Result<()> {
    if value.len() > MAX_IDENTIFIER_BYTES {
        return Err(at.identifier(context, value, too_long(value, MAX_IDENTIFIER_BYTES)));
    }
    match value
        .chars()
        .find(|c| c.is_control() || is_noncharacter(*c))
    {
        Some(ch) => Err(at.identifier(context, value, TextFault::Character(ch))),
        None => Ok(()),
    }
}

/// U+FFFE and U+FFFF, which XML 1.0 does not allow (section 2.2,
/// production [2] Char): the XML entry refuses them while reading, and the
/// XML writer refuses a chart that holds them, so the other entries refuse
/// them here and every untrusted entry accepts the same text. The control characters, the
/// rest of what Char leaves out, are refused beside them.
const fn is_noncharacter(ch: char) -> bool {
    matches!(ch, '\u{FFFE}' | '\u{FFFF}')
}

fn optional_identifier_text(value: Option<&str>, context: Field, at: At<'_>) -> Result<()> {
    value.map_or(Ok(()), |v| identifier_text(v, context, at))
}

/// Validate a freeform string value (expressions, URIs, labels).
/// More permissive than identifiers but rejects control characters
/// other than tab, LF and CR, the noncharacters U+FFFE and U+FFFF, and
/// values over 4,096 bytes.
fn validate_freeform(value: &str, context: Field, at: At<'_>) -> Result<()> {
    if value.len() > MAX_FREEFORM_BYTES {
        return Err(at.text(context, value, too_long(value, MAX_FREEFORM_BYTES)));
    }
    match value
        .chars()
        .find(|c| (c.is_control() && !matches!(c, '\n' | '\r' | '\t')) || is_noncharacter(*c))
    {
        Some(ch) => Err(at.text(context, value, TextFault::Character(ch))),
        None => Ok(()),
    }
}

fn optional_freeform(value: Option<&str>, context: Field, at: At<'_>) -> Result<()> {
    value.map_or(Ok(()), |v| validate_freeform(v, context, at))
}

fn check_text(chart: &Statechart) -> Result<()> {
    let chart_at = At::CHART;
    for initial in &chart.initial {
        identifier_text(initial, Field::ChartInitial, chart_at)?;
    }
    optional_identifier_text(chart.name.as_deref(), Field::ChartName, chart_at)?;
    identifier_text(&chart.version, Field::ChartVersion, chart_at)?;
    validate_freeform(&chart.xmlns, Field::ChartXmlns, chart_at)?;
    optional_freeform(chart.script.as_deref(), Field::ScriptContent, chart_at)?;
    optional_identifier_text(
        chart.datamodel_language.as_deref(),
        Field::ChartDatamodel,
        chart_at,
    )?;
    data_text(&chart.datamodel.items, chart_at)?;
    extension_text(&chart.extensions, chart_at)?;
    for state in chart.iter_all_states() {
        let at = At::state(&state.id);
        identifier_text(&state.id, Field::StateId, at)?;
        extension_text(&state.extensions, at)?;
        data_text(&state.datamodel.items, at)?;
        for init in &state.initial {
            identifier_text(init, Field::StateInitial, at)?;
        }
        for (index, t) in state.transitions.iter().enumerate() {
            let at = at.transition(index);
            optional_identifier_text(t.event.as_deref(), Field::TransitionEvent, at)?;
            optional_identifier_text(t.guard.as_deref(), Field::TransitionCond, at)?;
            for target in &t.targets {
                identifier_text(target, Field::TransitionTarget, at)?;
            }
            optional_identifier_text(t.delay.as_deref(), Field::TransitionDelay, at)?;
            extension_text(&t.extensions, at)?;
            for action in &t.actions {
                text_in_action(action, at)?;
            }
        }
        for action in state
            .on_entry
            .iter()
            .chain(&state.initial_actions)
            .chain(&state.on_exit)
        {
            text_in_action(action, at)?;
        }
        for invoke in &state.invokes {
            text_in_invoke(invoke, at)?;
        }
        match &state.donedata {
            DoneData::Params(params) => params_text(params, at)?,
            DoneData::Content(content) => content_text(
                content,
                Field::DoneDataContent,
                Field::DoneDataContentExpr,
                at,
            )?,
        }
    }
    Ok(())
}

/// The text of extension data: each name in an identifier position, at most
/// [`MAX_EXTENSION_NAME_BYTES`] long, each value free-form.
fn extension_text(extensions: &[Extension], at: At<'_>) -> Result<()> {
    for extension in extensions {
        let name = extension.name.as_str();
        if name.len() > MAX_EXTENSION_NAME_BYTES {
            return Err(at.identifier(
                Field::ExtensionName,
                name,
                too_long(name, MAX_EXTENSION_NAME_BYTES),
            ));
        }
        identifier_text(name, Field::ExtensionName, at)?;
        validate_freeform(&extension.value, Field::ExtensionValue, at)?;
    }
    Ok(())
}

/// The text of data items: the id in an identifier position, the value
/// free-form.
fn data_text(items: &[crate::model::DataItem], at: At<'_>) -> Result<()> {
    for item in items {
        identifier_text(&item.id, Field::DataId, at)?;
        match &item.value {
            Some(DataValue::Expr(expr)) => validate_freeform(expr, Field::DataExpr, at)?,
            Some(DataValue::Src(src)) => validate_freeform(src, Field::DataSrc, at)?,
            Some(DataValue::Content(content)) => {
                validate_freeform(content, Field::DataContent, at)?
            }
            None => {}
        }
    }
    Ok(())
}

/// The text of every field of an action. The match names every kind and
/// field, so a new kind or field fails to compile until it is checked here.
fn text_in_action(action: &Action, at: At<'_>) -> Result<()> {
    match &action.kind {
        ActionKind::Raise { event } => identifier_text(event, Field::RaiseEvent, at),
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
                    params,
                } => {
                    pair_text(
                        event,
                        identifier_text,
                        Field::SendEvent,
                        Field::SendEventExpr,
                        at,
                    )?;
                    for name in namelist {
                        identifier_text(name, Field::SendNamelist, at)?;
                    }
                    params_text(params, at)?;
                }
                SendMessage::Content(content) => {
                    content_text(content, Field::SendContent, Field::SendContentExpr, at)?;
                }
            }
            optional_pair_text(
                target.as_ref(),
                validate_freeform,
                Field::SendTarget,
                Field::SendTargetExpr,
                at,
            )?;
            optional_pair_text(
                send_type.as_ref(),
                validate_freeform,
                Field::SendType,
                Field::SendTypeExpr,
                at,
            )?;
            optional_pair_text(
                id.as_ref(),
                identifier_text,
                Field::SendId,
                Field::SendIdLocation,
                at,
            )?;
            optional_pair_text(
                delay.as_ref(),
                identifier_text,
                Field::SendDelay,
                Field::SendDelayExpr,
                at,
            )
        }
        ActionKind::Assign { location, value } => {
            identifier_text(location, Field::AssignLocation, at)?;
            content_text(value, Field::AssignContent, Field::AssignExpr, at)
        }
        ActionKind::Log { label, expr } => {
            optional_freeform(label.as_deref(), Field::LogLabel, at)?;
            optional_freeform(expr.as_deref(), Field::LogExpr, at)
        }
        ActionKind::Cancel { sendid } => pair_text(
            sendid,
            identifier_text,
            Field::CancelSendId,
            Field::CancelSendIdExpr,
            at,
        ),
        ActionKind::If {
            cond,
            actions,
            else_ifs,
            else_actions,
        } => {
            validate_freeform(cond, Field::IfCond, at)?;
            for action in actions {
                text_in_action(action, at)?;
            }
            for branch in else_ifs {
                validate_freeform(&branch.cond, Field::IfCond, at)?;
                for action in &branch.actions {
                    text_in_action(action, at)?;
                }
            }
            for action in else_actions.iter().flatten() {
                text_in_action(action, at)?;
            }
            Ok(())
        }
        ActionKind::Foreach {
            array,
            item,
            index,
            actions,
        } => {
            validate_freeform(array, Field::ForeachArray, at)?;
            identifier_text(item, Field::ForeachItem, at)?;
            optional_identifier_text(index.as_deref(), Field::ForeachIndex, at)?;
            for action in actions {
                text_in_action(action, at)?;
            }
            Ok(())
        }
        ActionKind::Script { content } => validate_freeform(content, Field::ScriptContent, at),
        ActionKind::Custom { name, params } => {
            identifier_text(name, Field::CustomActionName, at)?;
            for (param, value) in params {
                identifier_text(param, Field::CustomActionParamName, at)?;
                validate_freeform(value, Field::CustomActionParamValue, at)?;
            }
            Ok(())
        }
    }
}

/// The text of an attribute pair: its value arm through `value`, under the
/// field `value_field`, and its expression arm as free-form text under
/// `expr_field`.
fn pair_text(
    pair: &ValueOrExpr,
    value: Rule,
    value_field: Field,
    expr_field: Field,
    at: At<'_>,
) -> Result<()> {
    match pair {
        ValueOrExpr::Value(v) => value(v, value_field, at),
        ValueOrExpr::Expr(e) => validate_freeform(e, expr_field, at),
    }
}

fn optional_pair_text(
    pair: Option<&ValueOrExpr>,
    value: Rule,
    value_field: Field,
    expr_field: Field,
    at: At<'_>,
) -> Result<()> {
    pair.map_or(Ok(()), |pair| {
        pair_text(pair, value, value_field, expr_field, at)
    })
}

/// The text of content: free-form in either arm.
fn content_text(content: &Content, inline: Field, expr: Field, at: At<'_>) -> Result<()> {
    match content {
        Content::Inline(text) => validate_freeform(text, inline, at),
        Content::Expr(e) => validate_freeform(e, expr, at),
    }
}

/// The text of params: the name in an identifier position, the value
/// free-form.
fn params_text(params: &[Param], at: At<'_>) -> Result<()> {
    for param in params {
        identifier_text(&param.name, Field::ParamName, at)?;
        match &param.value {
            ParamValue::Expr(e) => validate_freeform(e, Field::ParamExpr, at)?,
            ParamValue::Location(l) => validate_freeform(l, Field::ParamLocation, at)?,
        }
    }
    Ok(())
}

/// The text of every field of an invocation and of its `<finalize>`
/// actions. The destructuring names every field, so a new one fails to
/// compile until it is checked here.
fn text_in_invoke(invoke: &Invoke, at: At<'_>) -> Result<()> {
    let Invoke {
        id,
        invoke_type,
        source,
        autoforward: _,
        data,
        finalize,
    } = invoke;
    optional_pair_text(
        id.as_ref(),
        identifier_text,
        Field::InvokeId,
        Field::InvokeIdLocation,
        at,
    )?;
    optional_pair_text(
        invoke_type.as_ref(),
        validate_freeform,
        Field::InvokeType,
        Field::InvokeTypeExpr,
        at,
    )?;
    match source {
        Some(InvokeSource::Src(src)) => pair_text(
            src,
            validate_freeform,
            Field::InvokeSrc,
            Field::InvokeSrcExpr,
            at,
        )?,
        Some(InvokeSource::Content(content)) => {
            content_text(content, Field::InvokeContent, Field::InvokeContentExpr, at)?
        }
        None => {}
    }
    match data {
        InvokeData::Namelist(names) => {
            for name in names {
                identifier_text(name, Field::InvokeNamelist, at)?;
            }
        }
        InvokeData::Params(params) => params_text(params, at)?,
    }
    for action in finalize {
        text_in_action(action, at)?;
    }
    Ok(())
}

#[cfg(test)]
mod draft_tests {
    use super::*;
    use crate::model::Transition;

    #[test]
    fn check_draft_ignores_validity_and_identifiers() {
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions = vec![Transition::new("Submit for review", "b")];
                    s
                },
                State::final_state("b"),
                State::final_state("unreachable"),
            ],
        );
        let limits = InputLimits::default();
        assert!(check_draft(&chart, &limits).is_ok());
        assert!(matches!(
            check(&chart, &limits),
            Err(ScxmlError::Unreachable(id)) if id == "unreachable"
        ));

        let reachable = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions = vec![Transition::new("Submit for review?", "b")];
                    s
                },
                State::final_state("b"),
            ],
        );
        assert!(check_draft(&reachable, &limits).is_ok());
        // Previously: "Submit for review" was refused for the space; it is a
        // list of three descriptors, and the `?` is what no descriptor holds.
        assert_eq!(
            check(&reachable, &limits),
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::TransitionEvent,
                state: Some("a".to_string()),
                transition: Some(0),
                id: "Submit for review?".to_string(),
                fault: TextFault::Character('?'),
            })
        );
    }

    #[test]
    fn check_draft_refuses_control_characters_and_limits() {
        let mut state = State::atomic("a\u{7}");
        state.transitions.push(Transition::new("go", "a"));
        let chart = Statechart::new("a", vec![state]);
        assert_eq!(
            check_draft(&chart, &InputLimits::default()),
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::StateId,
                state: Some("a\u{7}".to_string()),
                transition: None,
                id: "a\u{7}".to_string(),
                fault: TextFault::Character('\u{7}'),
            })
        );

        let limits = InputLimits::default().with_max_states(0);
        let chart = Statechart::new("a", vec![State::final_state("a")]);
        assert_eq!(
            check_draft(&chart, &limits),
            Err(ScxmlError::LimitExceeded {
                what: Limit::States,
                limit: 0,
                actual: 1,
            })
        );
    }
}

/// The unit tests of `parse_untrusted`.
#[cfg(all(test, feature = "xml"))]
mod tests {
    use super::*;

    const VALID_SCXML: &str = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
            <state id="a"><transition event="go" target="b"/></state>
            <final id="b"/>
        </scxml>
    "#;

    #[test]
    fn valid_input_passes() {
        let chart = parse_untrusted(VALID_SCXML, &InputLimits::default());
        assert!(chart.is_ok());
    }

    #[test]
    fn rejects_oversized_input() {
        let limits = InputLimits::default().with_max_input_bytes(10);
        assert_eq!(
            parse_untrusted(VALID_SCXML, &limits),
            Err(ScxmlError::LimitExceeded {
                what: crate::error::Limit::InputBytes,
                limit: 10,
                actual: VALID_SCXML.len(),
            })
        );
    }

    #[test]
    fn rejects_doctype() {
        let xml = r#"
            <!DOCTYPE foo [<!ENTITY xxe "boom">]>
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
                <state id="a"/>
            </scxml>
        "#;
        assert_eq!(
            parse_untrusted(xml, &InputLimits::default()),
            Err(ScxmlError::ForbiddenDeclaration)
        );
    }

    #[test]
    fn rejects_too_many_states() {
        let limits = InputLimits::default().with_max_states(1);
        assert_eq!(
            parse_untrusted(VALID_SCXML, &limits),
            Err(ScxmlError::LimitExceeded {
                what: crate::error::Limit::States,
                limit: 1,
                actual: 2,
            })
        );
    }

    #[test]
    fn rejects_unsafe_characters_in_id() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a&lt;b">
                <state id="a&lt;b"><transition event="go" target="c"/></state>
                <final id="c"/>
            </scxml>
        "#;
        // quick-xml will unescape &lt; to < which our validator should catch.
        let result = parse_untrusted(xml, &InputLimits::default());
        assert!(result.is_err());
    }

    #[test]
    fn rejects_script_injection_in_guard() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
                <state id="a">
                    <transition event="go" target="b" cond="x'; DROP TABLE users;--"/>
                </state>
                <final id="b"/>
            </scxml>
        "#;
        assert_eq!(
            parse_untrusted(xml, &InputLimits::default()),
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::TransitionCond,
                state: Some("a".to_string()),
                transition: Some(0),
                id: "x'; DROP TABLE users;--".to_string(),
                fault: TextFault::Character('\''),
            })
        );
    }

    #[test]
    fn allows_namespaced_ids() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="approval.quant.review">
                <state id="approval.quant.review">
                    <transition event="approve" target="done" cond="approval.quant.signed_off"/>
                </state>
                <final id="done"/>
            </scxml>
        "#;
        assert!(parse_untrusted(xml, &InputLimits::default()).is_ok());
    }
}
