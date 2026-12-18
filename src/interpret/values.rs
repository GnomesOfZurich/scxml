//! The values of a step that are enums whose variants hold named fields:
//! what blocked a row, and a timer to start or cancel.

// With the rkyv feature, the derive on these enums generates resolver enums
// whose variants have named fields, written with no doc attribute. The module
// is private and its types are re-exported by name from `crate::interpret`,
// so the resolvers are not public and the whole module is linted.

use serde::{Deserialize, Serialize};

use crate::resolve::{GuardId, IsoDuration, StateId, TransitionId};

/// A timer to start or cancel, for the delayed transitions of the states a
/// step entered and exited ([`StepResult::timers`](super::StepResult::timers)).
///
/// The interpreter turns no delay into time and bounds none: the caller that
/// schedules the timer turns `delay` into time and bounds what it schedules.
/// When a timer fires, the caller fires its transition by id.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum TimerRequest {
    /// Start a timer for a delayed transition of a state the step entered.
    Start {
        /// The state that defines the transition.
        state: StateId,
        /// The delayed transition.
        transition: TransitionId,
        /// The delay after the state's entry, as the chart writes it.
        delay: IsoDuration,
    },
    /// Cancel every timer of a state the step exited.
    Cancel {
        /// The state.
        state: StateId,
    },
}

/// What kept a transition that matched the event from being enabled.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Blocked {
    /// Its guard answered false.
    Guard {
        /// The transition.
        transition: TransitionId,
        /// Its guard.
        guard: GuardId,
    },
    /// Its guard held, or it has none, and its quorum was not met.
    Quorum {
        /// The transition.
        transition: TransitionId,
        /// The quorum it requires.
        required: u32,
    },
}
