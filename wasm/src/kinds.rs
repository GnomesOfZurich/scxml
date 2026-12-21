//! The names of the variants of every error type that crosses the boundary,
//! each from one match with no wildcard arm, so that a variant added to the
//! library fails to compile the bindings until it is named here.

use scxml::interpret::StepError;
use scxml::{IrError, ScxmlError, Warning};

/// The name of `error`'s variant, the `kind` of the refusal a caller sees.
pub fn error_kind(error: &ScxmlError) -> &'static str {
    match error {
        ScxmlError::Xml(..) => "Xml",
        ScxmlError::Json(..) => "Json",
        ScxmlError::MissingAttribute { .. } => "MissingAttribute",
        ScxmlError::InvalidAttribute { .. } => "InvalidAttribute",
        ScxmlError::XState(..) => "XState",
        ScxmlError::Archive(..) => "Archive",
        ScxmlError::OutputRefused => "OutputRefused",
        ScxmlError::ForbiddenDeclaration => "ForbiddenDeclaration",
        ScxmlError::UnexpectedElement { .. } => "UnexpectedElement",
        ScxmlError::UnexpectedAttribute { .. } => "UnexpectedAttribute",
        ScxmlError::MissingElement { .. } => "MissingElement",
        ScxmlError::UnexpectedKey { .. } => "UnexpectedKey",
        ScxmlError::MissingKey { .. } => "MissingKey",
        ScxmlError::InvalidValue { .. } => "InvalidValue",
        ScxmlError::XStateMismatch { .. } => "XStateMismatch",
        ScxmlError::DepthLimitExceeded { .. } => "DepthLimitExceeded",
        ScxmlError::LimitExceeded { .. } => "LimitExceeded",
        ScxmlError::UnsafeIdentifier { .. } => "UnsafeIdentifier",
        ScxmlError::UnsafeText { .. } => "UnsafeText",
        ScxmlError::UnknownTarget { .. } => "UnknownTarget",
        ScxmlError::DuplicateStateId { .. } => "DuplicateStateId",
        ScxmlError::InvalidInitial(..) => "InvalidInitial",
        ScxmlError::UnknownInitial { .. } => "UnknownInitial",
        ScxmlError::InitialNotDescendant { .. } => "InitialNotDescendant",
        ScxmlError::IllegalInitialSet { .. } => "IllegalInitialSet",
        ScxmlError::IllegalTargetSet { .. } => "IllegalTargetSet",
        ScxmlError::FinalHasTransitions(..) => "FinalHasTransitions",
        ScxmlError::CompoundNoInitial(..) => "CompoundNoInitial",
        ScxmlError::ParallelWithoutRegion(..) => "ParallelWithoutRegion",
        ScxmlError::FinalInParallel { .. } => "FinalInParallel",
        ScxmlError::OrphanHistory(..) => "OrphanHistory",
        ScxmlError::ChildrenNotAllowed(..) => "ChildrenNotAllowed",
        ScxmlError::InitialNotAllowed(..) => "InitialNotAllowed",
        ScxmlError::InitialActionsWithoutTarget(..) => "InitialActionsWithoutTarget",
        ScxmlError::HistoryHasActions(..) => "HistoryHasActions",
        ScxmlError::ContentNotAllowed { .. } => "ContentNotAllowed",
        ScxmlError::EmptyStateId { .. } => "EmptyStateId",
        ScxmlError::InvalidDelay { .. } => "InvalidDelay",
        ScxmlError::EmptyEventDescriptor { .. } => "EmptyEventDescriptor",
        ScxmlError::InternalTargetNotDescendant { .. } => "InternalTargetNotDescendant",
        ScxmlError::ZeroQuorum { .. } => "ZeroQuorum",
        ScxmlError::ConflictingTransitions { .. } => "ConflictingTransitions",
        ScxmlError::HistorySeveralTransitions(..) => "HistorySeveralTransitions",
        ScxmlError::HistoryTransitionConditional(..) => "HistoryTransitionConditional",
        ScxmlError::HistoryTransitionWithoutTarget(..) => "HistoryTransitionWithoutTarget",
        ScxmlError::HistoryTargetOutsideParent { .. } => "HistoryTargetOutsideParent",
        ScxmlError::HistoryDefaultCycle(..) => "HistoryDefaultCycle",
        ScxmlError::DuplicateId { .. } => "DuplicateId",
        ScxmlError::BlankIfCondition { .. } => "BlankIfCondition",
        ScxmlError::Unreachable(..) => "Unreachable",
        ScxmlError::Deadlock(..) => "Deadlock",
        ScxmlError::ErrorsOmitted { .. } => "ErrorsOmitted",
        ScxmlError::Ir(..) => "Ir",
        ScxmlError::SimNoTransition { .. } => "SimNoTransition",
        ScxmlError::SimFinal { .. } => "SimFinal",
        ScxmlError::SimGuardBlocked { .. } => "SimGuardBlocked",
        ScxmlError::SimQuorumBlocked { .. } => "SimQuorumBlocked",
        ScxmlError::SimStep(..) => "SimStep",
    }
}

/// The name of `error`'s variant, for the refusals of the resolved chart's
/// check that `toGraph` and the simulation methods return.
pub fn ir_error_kind(error: &IrError) -> &'static str {
    match error {
        IrError::UnknownFormat { .. } => "UnknownFormat",
        IrError::UnknownLayout { .. } => "UnknownLayout",
        IrError::UnknownFingerprintVersion { .. } => "UnknownFingerprintVersion",
        IrError::FingerprintMismatch { .. } => "FingerprintMismatch",
        IrError::EmptyId { .. } => "EmptyId",
        IrError::WhiteSpaceInId { .. } => "WhiteSpaceInId",
        IrError::DuplicateId { .. } => "DuplicateId",
        IrError::ParentOrder { .. } => "ParentOrder",
        IrError::Depth { .. } => "Depth",
        IrError::TooDeep { .. } => "TooDeep",
        IrError::Children { .. } => "Children",
        IrError::MissingChild { .. } => "MissingChild",
        IrError::Kind { .. } => "Kind",
        IrError::FinalInParallel { .. } => "FinalInParallel",
        IrError::OwnTransitions { .. } => "OwnTransitions",
        IrError::TransitionsNotAllowed { .. } => "TransitionsNotAllowed",
        IrError::Initial { .. } => "Initial",
        IrError::OutOfRange { .. } => "OutOfRange",
        IrError::EventsNotCanonical => "EventsNotCanonical",
        IrError::TablesNotCanonical => "TablesNotCanonical",
        IrError::TargetsNotCanonical { .. } => "TargetsNotCanonical",
        IrError::RowOrder { .. } => "RowOrder",
        IrError::IllegalSet { .. } => "IllegalSet",
        IrError::HistoryDefaultCycle { .. } => "HistoryDefaultCycle",
        IrError::DerivedMismatch { .. } => "DerivedMismatch",
    }
}

/// The name of `error`'s variant, for what the interpreter refuses.
pub fn step_error_kind(error: &StepError) -> &'static str {
    match error {
        StepError::Guard { .. } => "Guard",
        StepError::Livelock { .. } => "Livelock",
        StepError::TooManyActions { .. } => "TooManyActions",
        StepError::TooManyQueuedEvents { .. } => "TooManyQueuedEvents",
        StepError::NotActive { .. } => "NotActive",
        StepError::Blocked { .. } => "Blocked",
        StepError::UnknownTransition { .. } => "UnknownTransition",
        StepError::NeedsContent { .. } => "NeedsContent",
        StepError::Configuration { .. } => "Configuration",
        StepError::IllegalEntry { .. } => "IllegalEntry",
        StepError::SnapshotMismatch { .. } => "SnapshotMismatch",
        StepError::Ir(..) => "Ir",
    }
}

/// The name of `warning`'s variant, the `kind` of a warning a caller sees.
pub fn warning_kind(warning: &Warning) -> &'static str {
    match warning {
        Warning::SkippedElement { .. } => "SkippedElement",
        Warning::SeveralEventDescriptors { .. } => "SeveralEventDescriptors",
        Warning::EventPrefixOverlap { .. } => "EventPrefixOverlap",
        Warning::NestedRaise { .. } => "NestedRaise",
        Warning::HistoryWithoutDefault(..) => "HistoryWithoutDefault",
        Warning::SkippedAttribute { .. } => "SkippedAttribute",
        Warning::DroppedKey { .. } => "DroppedKey",
        Warning::RedundantTarget { .. } => "RedundantTarget",
    }
}
