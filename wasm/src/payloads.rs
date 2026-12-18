//! The values the class returns, in the form `payloads.d.ts` declares, and
//! the refusal every method reports.

use std::fmt;

use serde::Serialize;

use scxml::interpret::StepError;
use scxml::{IrError, ScxmlError, Warning};

use crate::kinds::{error_kind, ir_error_kind, step_error_kind, warning_kind};

/// The kind of a refusal of the bindings' own: an argument a method needs
/// was not given.
pub const MISSING_ARGUMENT: &str = "MissingArgument";

/// The kind of a refusal of the bindings' own: an argument does not have the
/// form the method reads.
pub const INVALID_ARGUMENT: &str = "InvalidArgument";

/// A refusal: the name of the error's variant, or one of the bindings' own
/// kinds ([`MISSING_ARGUMENT`], [`INVALID_ARGUMENT`]), and its text.
///
/// A method throws it as a JavaScript `Error` whose `name` is `ScxmlError`,
/// whose `kind` is [`kind`](Self::kind) and whose `message` is
/// [`message`](Self::message). The list of `validate`, the result of `check`
/// and the `error` of a simulation call carry it as an object with these two
/// keys.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Failure {
    /// The name of the error's variant, or the bindings' own kind.
    pub kind: &'static str,
    /// The error's text.
    pub message: String,
}

impl Failure {
    /// A refusal of the bindings' own: `name` was not given.
    pub fn missing(name: &str) -> Self {
        Self {
            kind: MISSING_ARGUMENT,
            message: format!("the argument '{name}' is required"),
        }
    }

    /// A refusal of the bindings' own: an argument does not have the form
    /// the method reads; `message` names it.
    pub fn invalid(message: impl Into<String>) -> Self {
        Self {
            kind: INVALID_ARGUMENT,
            message: message.into(),
        }
    }
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.kind, self.message)
    }
}

impl From<ScxmlError> for Failure {
    fn from(error: ScxmlError) -> Self {
        Self {
            kind: error_kind(&error),
            message: error.to_string(),
        }
    }
}

impl From<&ScxmlError> for Failure {
    fn from(error: &ScxmlError) -> Self {
        Self {
            kind: error_kind(error),
            message: error.to_string(),
        }
    }
}

impl From<IrError> for Failure {
    fn from(error: IrError) -> Self {
        Self {
            kind: ir_error_kind(&error),
            message: error.to_string(),
        }
    }
}

impl From<StepError> for Failure {
    fn from(error: StepError) -> Self {
        Self {
            kind: step_error_kind(&error),
            message: error.to_string(),
        }
    }
}

/// What a reader noticed and did not refuse: the name of the warning's
/// variant, its text, and the state it names, if any.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WarningPayload {
    /// The name of the warning's variant, for example `SkippedElement`.
    pub kind: &'static str,
    /// The warning's text.
    pub message: String,
    /// The id of the state the warning names, `None` when it names none.
    pub state: Option<String>,
}

impl From<&Warning> for WarningPayload {
    fn from(warning: &Warning) -> Self {
        let state = match warning {
            Warning::SkippedElement { state, .. } | Warning::SkippedAttribute { state, .. } => {
                state.clone()
            }
            Warning::SeveralEventDescriptors { state, .. }
            | Warning::EventPrefixOverlap { state, .. }
            | Warning::NestedRaise { state, .. }
            | Warning::HistoryWithoutDefault(state) => Some(state.clone()),
            Warning::DroppedKey { .. } | Warning::RedundantTarget { .. } => None,
        };
        Self {
            kind: warning_kind(warning),
            message: warning.to_string(),
            state,
        }
    }
}

/// One difference of two charts, as `diff` returns it.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DifferencePayload {
    /// Where the charts differ, as the text the library's `DiffPath` writes
    /// (`states.review.transitions[1].guard`).
    pub path: String,
    /// `Changed`, `Added` or `Removed`.
    pub kind: &'static str,
    /// The old value, for `Changed`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub old: Option<String>,
    /// The new value, for `Changed`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub new: Option<String>,
    /// The element added or removed, for `Added` and `Removed`.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub value: Option<String>,
}

impl From<&scxml::diff::Difference> for DifferencePayload {
    fn from(difference: &scxml::diff::Difference) -> Self {
        use scxml::diff::DiffKind;
        let path = difference.path.to_string();
        match &difference.kind {
            DiffKind::Changed { old, new } => Self {
                path,
                kind: "Changed",
                old: Some(old.clone()),
                new: Some(new.clone()),
                value: None,
            },
            DiffKind::Added { value } => Self {
                path,
                kind: "Added",
                old: None,
                new: None,
                value: Some(value.clone()),
            },
            DiffKind::Removed { value } => Self {
                path,
                kind: "Removed",
                old: None,
                new: None,
                value: Some(value.clone()),
            },
        }
    }
}

/// The chart's states and transitions as flat lists, as `flatten` returns
/// them.
#[derive(Debug, Clone, Serialize)]
pub struct FlatChart {
    /// Every state, parents before their children.
    pub states: Vec<scxml::FlatState>,
    /// Every transition, one per target.
    pub transitions: Vec<scxml::FlatTransition>,
}
