use crate::Depth;
use crate::error::{Result, ScxmlError};
use crate::model::Statechart;
use crate::resolve::structure::check_structure;

use super::{PreOrder, Sink};

/// Collect the structural errors without short-circuiting.
///
/// The same rules as [`validate_structure`], in the same order. Like
/// [`validate_all`](super::validate_all), the list stops after 1,000 errors
/// and then ends with one [`ScxmlError::ErrorsOmitted`] that counts the
/// rest. [`collect_structural_errors_with`] collects them under a depth
/// limit the caller gives.
pub fn collect_structural_errors(chart: &Statechart) -> Vec<ScxmlError> {
    collect_structural_errors_with(chart, Depth::DEFAULT)
}

/// [`collect_structural_errors`] with `max_depth` in place of
/// [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH): the same rules in the
/// same order, and a state deeper than `max_depth` is
/// [`DepthLimitExceeded`](ScxmlError::DepthLimitExceeded) with that limit.
/// At [`Depth::DEFAULT`] it is `collect_structural_errors`.
pub fn collect_structural_errors_with(chart: &Statechart, max_depth: Depth) -> Vec<ScxmlError> {
    let mut sink = Sink::collect();
    let order = PreOrder::new(chart);
    let _ = check_structure(chart, &order, max_depth.get(), &mut sink);
    sink.into_list()
}

/// Perform structural validation on a statechart.
///
/// Checks, in this order:
/// - No empty state id, and no duplicate state ids
/// - The chart's initial list is a legal state specification
/// - Per state, in document order: the nesting depth is within
///   [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH) (within the caller's
///   `max_depth` for [`validate_structure_with`]), then the rules of its
///   kind: a final state is not the child of a parallel state and has no
///   transitions, children, initial, data model
///   or invoke; an atomic state has no children and no initial; a compound
///   state has a child that is not a history state, and each id of its
///   `initial`, when declared, names a proper descendant (a child or a
///   deeper state), the ids a legal state specification; a parallel state
///   has a region (a child that is not a history state) and no initial; a
///   history state has a parent (is not top-level), no children,
///   initial, entry or exit actions, invoke or data model, and at most one
///   transition, without event or condition, naming at least one target,
///   whose targets lie inside its parent (children of it for a shallow
///   history); done data stands only on a final state
/// - All transition targets reference existing state ids, and the targets
///   of one transition, a history state's default among them, are a legal
///   state specification
///
/// A list is a legal state specification (W3C SCXML 3.11) when no state of
/// it is an ancestor of another and any two of its states can be active
/// together: their nearest common ancestor is a parallel state. A list that
/// names a history state is refused when some records the history states
/// can hold make the list, with each history state replaced by its record
/// or its default, break either condition (W3C SCXML 3.10.2): history
/// children of one parent hold records of one configuration or none, and
/// the records below an inactive parent follow its record. The rule reads
/// the records the tree of the chart allows, and leaves four cases to the
/// run, which its documentation names: below a parent the row's source
/// pins or forces active, the defaults of the parents inside it; a parent
/// the domain keeps only for some records; two parents inside a kept parent
/// that no row relates; and a default read while its parent stays active
/// and states below the parent have left records.
///
/// A history state from which a cycle of defaults can be reached is
/// refused: replacing it by its default never ends (W3C SCXML 3.10.2 asks a
/// default for a valid state specification), and it is
/// [`ScxmlError::HistoryDefaultCycle`], after the rules of each state.
///
/// [`resolve`](crate::resolve()) runs the same rules first, under the depth
/// limit of its call.
pub fn validate_structure(chart: &Statechart) -> Result<()> {
    validate_structure_with(chart, Depth::DEFAULT)
}

/// [`validate_structure`] with `max_depth` in place of
/// [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH): the same rules in the
/// same order, and a state deeper than `max_depth` is
/// [`DepthLimitExceeded`](ScxmlError::DepthLimitExceeded) with that limit.
/// At [`Depth::DEFAULT`] it is `validate_structure`.
pub fn validate_structure_with(chart: &Statechart, max_depth: Depth) -> Result<()> {
    let mut sink = Sink::first_error();
    let order = PreOrder::new(chart);
    let _ = check_structure(chart, &order, max_depth.get(), &mut sink);
    sink.into_result()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{State, Transition};

    fn simple_chart() -> Statechart {
        Statechart::new(
            "draft",
            vec![
                {
                    let mut s = State::atomic("draft");
                    s.transitions.push(Transition::new("submit", "review"));
                    s
                },
                {
                    let mut s = State::atomic("review");
                    s.transitions.push(Transition::new("approve", "done"));
                    s
                },
                State::final_state("done"),
            ],
        )
    }

    #[test]
    fn valid_chart_passes() {
        assert!(validate_structure(&simple_chart()).is_ok());
    }

    #[test]
    fn unknown_target_fails() {
        let mut chart = simple_chart();
        chart.states[0].transitions[0].targets = vec!["nonexistent".into()];
        let err = validate_structure(&chart).unwrap_err();
        assert!(err.to_string().contains("nonexistent"));
    }

    #[test]
    fn duplicate_id_fails() {
        let chart = Statechart::new("a", vec![State::atomic("a"), State::atomic("a")]);
        let err = validate_structure(&chart).unwrap_err();
        assert!(err.to_string().contains("duplicate"));
    }

    #[test]
    fn invalid_initial_fails() {
        let chart = Statechart::new("missing", vec![State::atomic("a")]);
        let err = validate_structure(&chart).unwrap_err();
        assert!(err.to_string().contains("missing"));
    }

    #[test]
    fn final_with_transitions_fails() {
        let mut chart = Statechart::new("done", vec![State::final_state("done")]);
        chart.states[0]
            .transitions
            .push(Transition::new("x", "done"));
        let err = validate_structure(&chart).unwrap_err();
        assert!(err.to_string().contains("final"));
    }

    #[test]
    fn parallel_one_region_passes() {
        let chart = Statechart::new("p", vec![State::parallel("p", vec![State::atomic("r1")])]);
        assert_eq!(validate_structure(&chart), Ok(()));
    }

    #[test]
    fn a_final_child_of_a_parallel_state_fails() {
        let region = State::compound("r", "a", vec![State::atomic("a")]);
        let chart = Statechart::new(
            "p",
            vec![State::parallel(
                "p",
                vec![State::final_state("x"), region, State::final_state("y")],
            )],
        );
        let refusal = |state: &str| ScxmlError::FinalInParallel {
            state: state.into(),
            parallel: "p".into(),
        };
        assert_eq!(validate_structure(&chart), Err(refusal("x")));
        assert_eq!(
            collect_structural_errors(&chart),
            [refusal("x"), refusal("y")]
        );
    }

    #[test]
    fn parallel_without_a_region_fails() {
        let history = State::history("h", crate::model::HistoryKind::Shallow);
        for children in [Vec::new(), vec![history]] {
            let chart = Statechart::new("p", vec![State::parallel("p", children)]);
            assert_eq!(
                validate_structure(&chart),
                Err(ScxmlError::ParallelWithoutRegion("p".into()))
            );
        }
    }
}
