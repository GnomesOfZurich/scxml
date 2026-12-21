use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use super::action::Action;
use super::statechart::Extension;

/// A transition between states, following W3C SCXML semantics.
///
/// Transitions are triggered by events, optionally guarded by named predicates,
/// and may execute named actions. Guards and actions are **string references**;
/// the calling code provides implementations at evaluation time.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Transition {
    /// Event that triggers this transition. `None` = eventless (always-enabled).
    pub event: Option<CompactString>,

    /// Named guard predicate. `None` = unconditional.
    /// Resolved by the caller's `GuardEvaluator`, not by this crate.
    #[serde(default)]
    pub guard: Option<CompactString>,

    /// Target state id(s). Multiple targets for parallel state entry.
    /// Empty for a targetless transition: it runs its actions and changes
    /// no state. A self-transition names its own state as a target.
    #[serde(default)]
    pub targets: Vec<CompactString>,

    /// Transition type: internal (no exit/entry of source) or external (default).
    #[serde(default)]
    pub transition_type: TransitionType,

    /// Actions to execute during the transition.
    #[serde(default)]
    pub actions: Vec<Action>,

    /// Delay before this transition fires (ISO 8601 duration, e.g. "PT30M").
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub delay: Option<CompactString>,

    /// Required approval quorum count (Gnomes extension: `gnomes:quorum="3"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub quorum: Option<u32>,

    /// The attributes of the extension namespace on the `<transition>` that
    /// the crate does not interpret, in document order (see
    /// [`Extension`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub extensions: Vec<Extension>,

    /// How many of the source state's [`children`](super::State::children)
    /// are written before this transition: its place among them in document
    /// order. 0, the default, places it before every child. The XML reader
    /// counts the child states written before the `<transition>`.
    ///
    /// Section 3.13 runs the content of a microstep's transitions in
    /// document order, so the place decides whose content runs first when a
    /// state's transition is taken with one of a descendant. For example, a
    /// `<parallel>`'s targetless transition written before its first region
    /// runs its content before a transition inside that region. A transition
    /// is placed no earlier than the one written before it, and a count above
    /// the number of children places it after the last.
    #[serde(default, skip_serializing_if = "is_zero")]
    pub children_before: u32,
}

/// Whether a count is 0, so that serde writes no `children_before` for a
/// transition placed before every child.
fn is_zero(count: &u32) -> bool {
    *count == 0
}

/// Whether a transition exits the source state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum TransitionType {
    /// Default. A transition with targets exits the source state. The
    /// source is entered again when entering the targets enters it: as a
    /// target, as an ancestor of one, by the default entry of a state
    /// entered with them, as a region of a parallel state entered with them,
    /// or through a history state among the targets (its record or its
    /// default). A targetless transition exits and enters no state.
    #[default]
    External,
    /// Source state is NOT exited (only valid when target is a descendant).
    Internal,
}

impl Transition {
    /// Create a simple event-triggered transition to a single target.
    pub fn new(event: impl Into<CompactString>, target: impl Into<CompactString>) -> Self {
        Self {
            event: Some(event.into()),
            guard: None,
            targets: vec![target.into()],
            transition_type: TransitionType::External,
            actions: Vec::new(),
            delay: None,
            quorum: None,
            extensions: Vec::new(),
            children_before: 0,
        }
    }

    /// Create an eventless (always-enabled) transition.
    pub fn eventless(target: impl Into<CompactString>) -> Self {
        Self {
            event: None,
            guard: None,
            targets: vec![target.into()],
            transition_type: TransitionType::External,
            actions: Vec::new(),
            delay: None,
            quorum: None,
            extensions: Vec::new(),
            children_before: 0,
        }
    }

    /// Add a named guard to this transition.
    pub fn with_guard(mut self, guard: impl Into<CompactString>) -> Self {
        self.guard = Some(guard.into());
        self
    }

    /// Set transition type to internal.
    pub fn internal(mut self) -> Self {
        self.transition_type = TransitionType::Internal;
        self
    }

    /// Add an action to execute during this transition.
    pub fn with_action(mut self, action: Action) -> Self {
        self.actions.push(action);
        self
    }

    /// Set a delay (ISO 8601 duration) for this transition.
    pub fn with_delay(mut self, delay: impl Into<CompactString>) -> Self {
        self.delay = Some(delay.into());
        self
    }

    /// Set a quorum requirement for this transition.
    pub fn with_quorum(mut self, quorum: u32) -> Self {
        self.quorum = Some(quorum);
        self
    }

    /// Place this transition after the first `children` child states of its
    /// source ([`children_before`](Self::children_before)).
    pub fn with_children_before(mut self, children: u32) -> Self {
        self.children_before = children;
        self
    }

    // ── Mutating setters (for use with &mut references, e.g. builder) ──

    /// Set guard on a mutable reference (builder-friendly).
    pub fn set_guard(&mut self, guard: impl Into<CompactString>) -> &mut Self {
        self.guard = Some(guard.into());
        self
    }

    /// Set delay on a mutable reference (builder-friendly).
    pub fn set_delay(&mut self, delay: impl Into<CompactString>) -> &mut Self {
        self.delay = Some(delay.into());
        self
    }

    /// Set quorum on a mutable reference (builder-friendly).
    pub fn set_quorum(&mut self, quorum: u32) -> &mut Self {
        self.quorum = Some(quorum);
        self
    }

    /// Set the transition type to internal on a mutable reference
    /// (builder-friendly).
    pub fn set_internal(&mut self) -> &mut Self {
        self.transition_type = TransitionType::Internal;
        self
    }

    /// Add an action on a mutable reference (builder-friendly).
    pub fn add_action(&mut self, action: Action) -> &mut Self {
        self.actions.push(action);
        self
    }
}
