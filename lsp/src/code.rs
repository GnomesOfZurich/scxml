//! The code of each diagnostic: the name of its variant in the library, in
//! kebab case. A code is part of what an editor's settings and a filter
//! name, so it does not change when a message does.

use scxml::{ScxmlError, Warning};

/// The code of the diagnostic that says some are not listed.
pub const OMITTED: &str = "diagnostics-omitted";

pub fn of_error(error: &ScxmlError) -> &'static str {
    use ScxmlError as E;
    match error {
        E::Xml(_) => "xml",
        E::Json(_) => "json",
        E::MissingAttribute { .. } => "missing-attribute",
        E::InvalidAttribute { .. } => "invalid-attribute",
        E::XState(_) => "xstate",
        E::Archive(_) => "archive",
        E::OutputRefused => "output-refused",
        E::ForbiddenDeclaration => "forbidden-declaration",
        E::UnexpectedElement { .. } => "unexpected-element",
        E::UnexpectedAttribute { .. } => "unexpected-attribute",
        E::MissingElement { .. } => "missing-element",
        E::UnexpectedKey { .. } => "unexpected-key",
        E::MissingKey { .. } => "missing-key",
        E::InvalidValue { .. } => "invalid-value",
        E::XStateMismatch { .. } => "xstate-mismatch",
        E::DepthLimitExceeded { .. } => "depth-limit-exceeded",
        E::LimitExceeded { .. } => "limit-exceeded",
        E::UnsafeIdentifier { .. } => "unsafe-identifier",
        E::UnsafeText { .. } => "unsafe-text",
        E::UnknownTarget { .. } => "unknown-target",
        E::DuplicateStateId { .. } => "duplicate-state-id",
        E::EmptyStateId { .. } => "empty-state-id",
        E::InvalidInitial(_) => "invalid-initial",
        E::UnknownInitial { .. } => "unknown-initial",
        E::InitialNotDescendant { .. } => "initial-not-descendant",
        E::IllegalInitialSet { .. } => "illegal-initial-set",
        E::IllegalTargetSet { .. } => "illegal-target-set",
        E::FinalHasTransitions(_) => "final-has-transitions",
        E::CompoundNoInitial(_) => "compound-no-initial",
        E::ParallelWithoutRegion(_) => "parallel-without-region",
        E::FinalInParallel { .. } => "final-in-parallel",
        E::OrphanHistory(_) => "orphan-history",
        E::ChildrenNotAllowed(_) => "children-not-allowed",
        E::InitialNotAllowed(_) => "initial-not-allowed",
        E::InitialActionsWithoutTarget(_) => "initial-actions-without-target",
        E::HistoryHasActions(_) => "history-has-actions",
        E::ContentNotAllowed { .. } => "content-not-allowed",
        E::InvalidDelay { .. } => "invalid-delay",
        E::EmptyEventDescriptor { .. } => "empty-event-descriptor",
        E::InternalTargetNotDescendant { .. } => "internal-target-not-descendant",
        E::ZeroQuorum { .. } => "zero-quorum",
        E::ConflictingTransitions { .. } => "conflicting-transitions",
        E::HistorySeveralTransitions(_) => "history-several-transitions",
        E::HistoryTransitionConditional(_) => "history-transition-conditional",
        E::HistoryTransitionWithoutTarget(_) => "history-transition-without-target",
        E::HistoryTargetOutsideParent { .. } => "history-target-outside-parent",
        E::HistoryDefaultCycle(_) => "history-default-cycle",
        E::DuplicateId { .. } => "duplicate-id",
        E::BlankIfCondition { .. } => "blank-if-condition",
        E::Unreachable(_) => "unreachable",
        E::Deadlock(_) => "deadlock",
        E::ErrorsOmitted { .. } => "errors-omitted",
        E::Ir(_) => "ir",
        E::SimNoTransition { .. } => "sim-no-transition",
        E::SimFinal { .. } => "sim-final",
        E::SimGuardBlocked { .. } => "sim-guard-blocked",
        E::SimQuorumBlocked { .. } => "sim-quorum-blocked",
        E::SimStep(_) => "sim-step",
    }
}

pub fn of_warning(warning: &Warning) -> &'static str {
    use Warning as W;
    match warning {
        W::SkippedElement { .. } => "skipped-element",
        W::SeveralEventDescriptors { .. } => "several-event-descriptors",
        W::EventPrefixOverlap { .. } => "event-prefix-overlap",
        W::NestedRaise { .. } => "nested-raise",
        W::HistoryWithoutDefault(_) => "history-without-default",
        W::SkippedAttribute { .. } => "skipped-attribute",
        W::DroppedKey { .. } => "dropped-key",
        W::RedundantTarget { .. } => "redundant-target",
    }
}

#[cfg(test)]
mod tests {
    /// A code is its variant's name, so that no two variants share one and
    /// none is a typing error.
    #[test]
    fn a_code_is_the_name_of_its_variant() {
        let source = include_str!("code.rs");
        let mut codes = 0;
        for line in source.lines() {
            let line = line.trim();
            let Some(arm) = line
                .strip_prefix("E::")
                .or_else(|| line.strip_prefix("W::"))
            else {
                continue;
            };
            let name: String = arm.chars().take_while(|c| c.is_alphanumeric()).collect();
            // The library writes the product's name in one word.
            let name = name.replace("XState", "Xstate");
            let mut kebab = String::new();
            for c in name.chars() {
                if c.is_uppercase() && !kebab.is_empty() {
                    kebab.push('-');
                }
                kebab.extend(c.to_lowercase());
            }
            assert!(line.ends_with(&format!("=> \"{kebab}\",")), "{line}");
            codes += 1;
        }
        assert!(codes > 60, "{codes}");
    }
}
