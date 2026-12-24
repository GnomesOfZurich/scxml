//! The generated code against the reference interpreter, event by event.
//!
//! Each chart under test is generated, compiled with a driver and replayed on
//! the same seeded event scripts as the interpreter; both sides must print the
//! same configuration, history and ordered actions after every step, and
//! `transition`, where it is emitted, must name the leaf the interpreter
//! reaches. Guards and quorums on both sides are answered by scripted
//! functions of the run's seed, the step, the guard's index or the
//! transition's position and quorum, the event and the active states the
//! context shows.
//!
//! The tests need the features `codegen`, `interpret` and `xml`, and `rustc`
//! on the path (or `RUSTC`). The golden, formatting and compile tests of the
//! generator are in `tests/codegen.rs`.
#![cfg(all(feature = "codegen", feature = "interpret", feature = "xml"))]

// Public, so that the items a test here does not use are not dead code.
#[path = "common/examples.rs"]
pub mod examples;
#[path = "common/codegen_harness.rs"]
pub mod harness;
#[path = "common/oracle.rs"]
pub mod oracle;

use std::sync::atomic::{AtomicU64, Ordering};

use harness::interpreter::{
    Counts, active_ids, first_microsteps, guard_index, lines as interpreter_lines,
    lines_observed as interpreter_lines_observed, machine, position,
};
use harness::{
    BARE_HISTORY, COMPILE_DEADLINE, DEFAULT_PATH, DELAYS_AND_CONTENT, HISTORY_DOMAIN, Has,
    INITIAL_HISTORY, LIVELOCK, RUNS, asks_transition, charts, events_for, from_xml, gen_engine,
    gen_shared_source, gen_source, generated_chart, lowered, marked, marked_action,
    micro_script_for, multi_driver_source, output_within, output_within_for, region_default,
    run_generated, run_source, rustc, script, script_for, seed_of, shared_multi_driver_source,
    work_dir, write_into,
};
use oracle::{Answer, Holds, Oracle};
use scxml::codegen::{CodegenOptions, generate};
use scxml::interpret::{Configuration, Env, Event, guard_fn};
use scxml::{ActionKind, ResolvedChart};

/// The names each test gives `work_dir`: its own.
const AGREE_TEST: &str = "the_generated_code_agrees_with_the_interpreter_on_every_chart";
const NOTICE_TEST: &str = "the_differential_notices_a_generated_machine_that_differs";
const FIRST_TEST: &str =
    "the_generated_first_configuration_substitutes_a_history_state_the_initial_names";
const REGIONS_TEST: &str =
    "the_generated_engine_completes_the_regions_a_written_default_leaves_out";
const WIDE_TEST: &str = "the_generated_engine_completes_them_at_two_thousand_regions";
const PATH_TEST: &str = "the_generated_engine_substitutes_on_a_default_path";
const RECORD_TEST: &str = "the_generated_engine_restores_a_record_met_inside_a_restored_state";
const BELOW_TEST: &str = "the_generated_engine_enters_only_the_record_met_below_a_target";
const TWO_REGIONS_DEFAULT_TEST: &str =
    "the_generated_engine_replaces_two_history_states_before_it_completes_their_parallel_state";
const BESIDE_REGION_TEST: &str =
    "the_generated_engine_enters_only_what_a_history_state_restores_beside_a_region";
const LIST_FORMS_TEST: &str =
    "the_generated_engine_replaces_two_history_states_in_every_list_form_and_order";
const ILLEGAL_ENTRY_TEST: &str =
    "a_microstep_into_an_illegal_configuration_is_refused_by_both_engines";
const ABOVE_ANOTHER_TEST: &str =
    "a_target_below_another_one_after_replacement_is_refused_by_both_engines";
const ACTIONS_TEST: &str = "transition_with_actions_returns_the_first_microsteps_actions";
const FAILING_TEST: &str = "a_failing_guard_refuses_the_step_in_both_engines";
const LIVELOCK_TEST: &str = "the_livelock_chart_reports_its_bound_on_both_sides";
const K_TEST: &str =
    "a_generated_step_of_k_microsteps_passes_with_bound_k_and_fails_with_k_minus_one";
const ONE_TEST: &str = "the_generated_bound_one_takes_one_microstep_and_an_ignored_event";
const DONE_TEST: &str = "two_thousand_done_events_settle_in_both_engines";
const TEN_TEST: &str = "the_generated_code_agrees_with_the_interpreter_at_a_bound_of_ten";
const STORM_TEST: &str =
    "a_generated_raise_storm_stops_at_the_action_bound_as_the_interpreter_does";
const QUEUE_TEST: &str = "a_generated_queue_past_its_bound_is_refused_as_the_interpreter_does";
const CYCLE_TEST: &str = "a_cycle_of_raised_events_is_refused_at_the_same_bound_by_both_engines";
const HALT_EXIT_TEST: &str =
    "reaching_a_top_level_final_state_runs_every_exit_action_in_both_engines";
const HALTED_TEST: &str = "a_generated_halted_configuration_answers_halted";
const STARTS_FINAL_TEST: &str = "a_generated_chart_that_starts_final_is_halted";
const IGNORED_TEST: &str =
    "the_generated_engine_tells_an_ignored_event_from_a_targetless_transition";
const TRACES_TEST: &str = "generated_traces_match_the_interpreters_on_every_chart";
const QUORUM_ROWS_TEST: &str =
    "one_guard_text_on_two_rows_is_asked_with_each_rows_quorum_in_both_engines";
const QUORUM_BLOCKS_TEST: &str = "a_quorum_without_a_guard_blocks_when_not_met_in_both_engines";
const INHERITED_TEST: &str = "the_generated_engine_asks_an_inherited_guard_once_per_selection";
const TABLE_TEXT_TEST: &str = "the_generated_engine_asks_the_table_text_of_each_guard";
const AVAILABLE_TEST: &str =
    "the_generated_available_lists_every_row_of_every_active_leaf_in_priority_order";
const CANDIDATES_TEST: &str = "the_generated_candidates_ask_no_guard";
const FIRE_STEP_TEST: &str = "firing_an_enabled_row_equals_stepping_its_event_in_both_engines";
const FIRE_REFUSES_TEST: &str = "the_generated_fire_refuses_by_name";
const HOST_TEST: &str = "a_generated_host_that_runs_actions_between_microsteps_sees_their_effect";
const SKIP_TEST: &str =
    "an_action_skipped_raises_nothing_and_an_event_between_two_keeps_its_place_in_both_engines";
const LOOP_TEST: &str = "the_generated_step_equals_its_begin_resume_loop";
const MICRO_TEST: &str = "the_generated_code_agrees_with_the_interpreter_microstep_by_microstep";
const FOLLOW_UP_TEST: &str = "transition_equals_the_first_microstep_on_a_chart_with_follow_ups";
const BUDGET_TEST: &str = "a_generated_wide_parallel_step_stays_within_its_budget";
const LEAVES_TEST: &str = "selection_reads_only_active_atomic_and_final_states_in_both_engines";
const WIDE_CHART_TEST: &str = "a_generated_wide_chart_stays_within_its_budget_at_every_step";
const LONG_REGION_TEST: &str =
    "a_generated_long_region_short_of_its_final_state_is_read_once_per_test";
const THREE_ROWS_TEST: &str =
    "the_shadow_tests_of_both_engines_agree_on_every_three_rows_of_a_state";
const REBUILD_TEST: &str =
    "a_configuration_rebuilt_from_its_ids_continues_as_the_uninterrupted_run";
const TYPED_TEST: &str = "every_reached_configuration_converts_to_the_typed_view_and_back";
const MUTATION_TEST: &str = "the_differential_notices_each_listed_mutation";
const GENERATED_TEST: &str = "the_generated_code_agrees_with_the_interpreter_on_generated_charts";
const SHARED_AGREE_TEST: &str = "the_generated_code_agrees_with_the_interpreter_in_shared_mode";
const SHARED_DRAWN_TEST: &str = "the_drawn_charts_agree_with_the_interpreter_in_shared_mode";
const SHARED_MUTATION_TEST: &str = "the_differential_notices_a_mutation_of_the_shared_engine";
const CONSTANTS_TEST: &str = "the_generated_constants_and_accessors_agree_with_the_ir";
const RESTORED_BELOW_TEST: &str =
    "the_generated_engine_exits_and_enters_only_below_the_restored_states_domain";
const DEFAULT_BELOW_TEST: &str =
    "the_generated_engine_takes_the_domain_of_a_default_with_no_record";
const INTERNAL_HISTORY_TEST: &str =
    "the_generated_engine_keeps_the_compound_source_of_an_internal_history_row";
const BELOW_PARENT_TEST: &str =
    "the_generated_engine_leaves_the_sources_parent_active_below_a_default";
const TWO_REGIONS_TEST: &str =
    "the_generated_engine_fires_a_history_row_in_one_region_beside_a_row_in_another";
const APPENDIX_D_TEST: &str =
    "the_generated_engine_enters_no_state_outside_the_domain_of_the_appendix_d_chart";
const APPENDIX_D_RECORD_TEST: &str =
    "the_generated_engine_enters_no_state_outside_the_domain_with_a_record";
const PAGE_TEST: &str = "the_charts_of_the_appendix_d_page_run_as_the_page_says_in_both_engines";
const UPPER_KEPT_TEST: &str =
    "the_generated_engine_keeps_the_upper_domain_when_the_restored_states_lie_beside_the_source";
const LINEAR_DOMAIN_TEST: &str = "a_generated_effective_domain_is_linear_in_the_restored_states";
const SHARED_FIRST_NAME_TEST: &str =
    "a_generated_available_call_on_rows_that_share_a_first_name_stays_within_its_budget";
const IN_GUARDS_TEST: &str =
    "a_generated_guard_that_asks_whether_a_state_is_active_reads_no_other_state";
const EVERY_ROW_DOMAIN_TEST: &str =
    "the_generated_effective_domains_of_rows_through_one_history_state_are_linear_in_the_rows";
const DEPTH_TEST: &str = "a_chart_resolved_past_the_default_depth_is_generated_under_its_limits";
const DOMAIN_WALK_TEST: &str = "a_generated_domain_walk_stays_linear_in_the_depth_of_the_chart";
const DEEP_RECORD_TEST: &str =
    "a_generated_deep_record_reads_its_active_states_without_their_children";
const STACK_TEST: &str =
    "a_generated_module_of_eighteen_thousand_states_compiles_on_the_default_stack";
const FIRST_RESUME_TEST: &str =
    "a_generated_first_resume_into_a_history_without_a_default_enters_the_parents_initial_child";
const WRITTEN_DEFAULT_TEST: &str =
    "a_generated_written_history_default_is_entered_and_its_content_runs_once";
#[cfg(feature = "xstate")]
const XSTATE_HISTORY_TEST: &str =
    "an_imported_xstate_history_resumes_in_generated_code_as_in_the_interpreter";
const FAILING_QUORUM_TEST: &str = "a_failing_quorum_names_no_guard_in_both_engines";
const ERRORS_TEST: &str = "a_failing_guard_counts_as_false_in_both_engines_in_the_standard_mode";
const ERRORS_ORDER_TEST: &str =
    "a_guard_error_comes_before_the_events_of_the_chosen_microstep_in_both_engines";
const ERRORS_BOUND_TEST: &str =
    "a_guard_that_keeps_failing_is_refused_at_the_bound_by_both_engines";
const WAITS_TEST: &str = "a_generated_eventless_delayed_row_waits_for_its_timer";
const LEFT_TEST: &str = "a_generated_delayed_row_whose_state_has_left_is_refused_when_fired";
const BLOCKED_DELAY_TEST: &str =
    "a_generated_delayed_row_whose_guard_is_false_is_blocked_when_fired";
const EVENT_DELAY_TEST: &str =
    "a_generated_delayed_row_with_an_event_is_taken_by_fire_and_by_its_event";
const SHADOW_TEST: &str = "a_generated_eventless_delayed_row_shadows_no_row";
const SETTLEMENT_TIMERS_TEST: &str = "the_generated_timers_of_settlement_equal_the_interpreters";
const RESTART_TEST: &str = "a_generated_self_transition_cancels_and_restarts_its_timer";
#[cfg(feature = "xstate")]
const XSTATE_DELAYS_TEST: &str = "an_xstate_machine_with_two_delays_yields_two_generated_timers";
const RAISE_IF_TEST: &str = "a_generated_raise_inside_an_if_is_refused_naming_its_action";
const RAISE_DEEP_TEST: &str = "a_generated_raise_two_levels_deep_is_marked";
const REPORTED_TEST: &str =
    "generated_begin_and_resume_take_the_transition_of_a_raise_the_caller_reports";
const BEGIN_TEST: &str =
    "a_generated_chart_whose_first_entry_raises_inside_an_if_starts_through_begin";
const INTERNAL_SEND_TEST: &str = "a_generated_internal_send_is_queued_like_a_raise";
const NOT_QUEUED_TEST: &str = "a_generated_delayed_or_external_send_is_not_queued";
const HISTORY_ORDER_TEST: &str =
    "generated_default_history_content_runs_after_its_parents_entry_and_before_its_childs";
const HISTORY_RAISE_TEST: &str =
    "an_event_raised_by_generated_default_history_content_is_dequeued_before_the_childs_raise";
const HISTORY_RECORD_TEST: &str =
    "generated_default_history_content_does_not_run_when_a_record_exists";
const HISTORY_INSIDE_TEST: &str =
    "generated_default_history_content_does_not_run_when_the_parent_is_not_entered";
const INITIAL_ORDER_TEST: &str =
    "generated_initial_content_runs_after_the_parents_entry_and_before_the_childs";
const INITIAL_HISTORY_TEST: &str =
    "a_generated_compound_whose_initial_names_its_history_runs_initial_then_history_content";
const TWO_LEAVES_TEST: &str = "a_generated_compound_initial_list_of_two_regions_enters_both_leaves";
const ANCESTOR_REGION_TEST: &str =
    "a_region_entered_as_an_ancestor_of_an_initial_target_runs_no_initial_content_in_either_engine";
const NAMED_BELOW_TEST: &str =
    "a_compound_state_an_initial_list_names_below_a_parallel_state_runs_its_initial_content";
const FIRST_CHILD_TEST: &str = "a_first_child_entered_by_default_runs_its_initial_content";
const RESUMED_OUTCOME_TEST: &str =
    "a_resumed_microstep_carries_the_outcome_of_begin_in_both_engines";
const ONE_REGION_TEST: &str =
    "a_generated_parallel_state_of_one_region_completes_when_its_region_is_final";
const ONE_REGION_HISTORY_TEST: &str =
    "a_generated_history_row_inside_a_parallel_state_of_one_region_exits_and_enters_it";
const TWO_DEFAULTS_TEST: &str =
    "two_history_states_of_one_parent_each_run_their_default_content_in_both_engines";
const CHAINED_DEFAULTS_TEST: &str = "a_history_default_that_names_an_earlier_history_state_runs_its_content_after_it_in_both_engines";
const NESTED_JOIN_TEST: &str =
    "a_generated_parallel_state_completes_whichever_region_reaches_its_final_state_last";
const ONE_REGION_JOIN_TEST: &str =
    "a_generated_parallel_state_of_one_region_completes_when_its_parallel_region_does";
const CONTENT_ORDER_TEST: &str =
    "the_content_of_a_microsteps_transitions_runs_in_document_order_in_both_engines";

/// Script lines asking `transition` for every leaf and event, three seeds each.
fn transition_script(ir: &ResolvedChart) -> String {
    let mut out = String::new();
    for state in ir
        .states
        .iter()
        .filter(|s| matches!(s.kind, scxml::StateKind::Atomic | scxml::StateKind::Final))
    {
        for event in &ir.events {
            for seed in 0..3 {
                out.push_str(&format!("T {seed} {} {event}\n", state.id));
            }
        }
    }
    out
}

/// What the interpreter says the single leaf is after the first microstep
/// of the event, for each `T` line of `script`.
fn interpreter_transitions(ir: &ResolvedChart, script: &str) -> Vec<String> {
    let seed = AtomicU64::new(0);
    let guards = guard_fn(
        |guard, _text, ctx| {
            Ok(script::answer(
                seed.load(Ordering::Relaxed),
                1,
                guard_index(guard),
                ctx.event.map(|e| e.name.as_str()),
                &active_ids(ctx),
            ))
        },
        |transition, required, ctx| {
            Ok(script::quorum(
                seed.load(Ordering::Relaxed),
                1,
                position(transition.index()),
                required,
                ctx.event.map(|e| e.name.as_str()),
                &active_ids(ctx),
            ))
        },
    );
    let env = Env::new(&guards);
    let machine = machine(ir);
    let mut out = Vec::new();
    for line in script.lines().filter_map(|l| l.strip_prefix("T ")) {
        let mut parts = line.split(' ');
        seed.store(
            parts.next().expect("seed").parse().expect("seed"),
            Ordering::Relaxed,
        );
        let leaf = parts.next().expect("leaf");
        let name = parts.next().expect("event");
        // The leaf and its ancestors, by the positions the states record.
        let mut active = Vec::new();
        let mut cur = ir.state_id(leaf);
        while let Some(at) = cur {
            let state = ir.state(at).expect("a position the chart holds");
            active.push(state.id.clone());
            cur = state.parent;
        }
        let config = Configuration {
            active: ir
                .states
                .iter()
                .filter(|s| active.contains(&s.id))
                .map(|s| s.id.clone())
                .collect(),
            history: Default::default(),
        };
        // `transition` gives the first microstep's leaf: the interpreter's
        // `begin`, not the macrostep, whose follow-ups it does not take.
        let micro = machine
            .begin(&config, &Event::new(name), &env)
            .expect("begins");
        let after = micro.configuration().leaves(&machine).collect::<Vec<_>>();
        out.push(after.join(","));
    }
    out
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_code_agrees_with_the_interpreter_on_every_chart() {
    let mut total = Counts::default();
    let mut transition_total = 0;
    let mut as_false_differs = 0;
    let charts = charts();
    let charted = charts.len();
    for (n, (name, ir)) in charts.into_iter().enumerate() {
        let script = script_for(&ir, seed_of(n));
        let has_transition = gen_source(&name, &ir).contains("pub fn transition");
        let asks = if has_transition {
            transition_script(&ir)
        } else {
            String::new()
        };
        let asked = asks.lines().count();
        // The same events again with the first guard and every quorum
        // failing, each error taken as a false answer, then the answers of
        // the first segment again for the `transition` lines.
        let as_false = format!(
            "ERRORS false\nFAIL 0\nQUORUM fail\n{script}ERRORS refuse\nFAIL none\nQUORUM script\n"
        );
        let (expected, counts) = interpreter_lines(&ir, &script);
        let (expected_as_false, _) = interpreter_lines(&ir, &as_false);
        let mut actual =
            run_generated(AGREE_TEST, &name, &ir, &format!("{script}{as_false}{asks}"));
        // The `transition` answers come last; check them, then the steps
        // with errors taken as false, then the steps.
        assert!(
            actual.len() >= asked + expected_as_false.len(),
            "{name}: output too short"
        );
        let transition_actual = actual.split_off(actual.len() - asked);
        assert_eq!(
            transition_actual,
            interpreter_transitions(&ir, &asks),
            "{name}: transition"
        );
        let actual_as_false = actual.split_off(actual.len() - expected_as_false.len());
        if let Some(at) =
            (0..expected_as_false.len()).find(|&i| expected_as_false[i] != actual_as_false[i])
        {
            panic!(
                "{name}: first difference with errors taken as false at line {at}\n  \
                 interpreter: {}\n  generated:   {}",
                expected_as_false[at], actual_as_false[at]
            );
        }
        assert!(
            !expected_as_false.iter().any(|l| l.starts_with("ERR guard")),
            "{name}: a guard error refused a call with errors taken as false"
        );
        if expected_as_false != expected[..] {
            as_false_differs += 1;
        }
        if has_transition && !ir.events.is_empty() {
            assert!(asked > 0, "{name}: nothing was asked of transition");
        }
        transition_total += asked;
        assert_eq!(actual.len(), expected.len(), "{name}: line count");
        if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
            panic!(
                "{name}: first difference at output line {at}\n  interpreter: {}\n  generated:   {}",
                expected[at], actual[at]
            );
        }
        // The population the agreement is about.
        assert_eq!(counts.runs, RUNS, "{name}");
        if name == "livelock" {
            assert_eq!(counts.errors, RUNS, "{name}: every run must hit the bound");
            assert_eq!(counts.steps, 0, "{name}");
        } else if name == "no_rows" {
            assert!(counts.steps >= RUNS, "{name}: only {} steps", counts.steps);
            assert_eq!(counts.moved, 0, "{name}: a chart of no transition moved");
        } else {
            assert!(counts.steps >= RUNS, "{name}: only {} steps", counts.steps);
            assert!(counts.moved > 0, "{name}: no event moved the configuration");
        }
        if name == "history_modes" {
            let reached = |needle: &str| expected.iter().filter(|l| l.contains(needle)).count();
            assert!(
                reached("exact:") > 0 && reached("recent:") > 0,
                "no history recorded"
            );
        }
        if name == "bare_history" {
            // Entered with nothing recorded, the history states took the
            // parent's default entry, `b` and its initial child.
            let defaulted = expected
                .iter()
                .filter(|l| l.starts_with("OK active=p,b,b1 history= "))
                .count();
            assert!(defaulted > 0, "no history default was taken");
        }
        if name == "synthetic" {
            // The features the agreement is meant to cover were reached.
            let reached = |needle: &str| expected.iter().filter(|l| l.contains(needle)).count();
            assert!(reached("h_deep:") > 0, "no deep history was recorded");
            assert!(reached("h_shallow:") > 0, "no shallow history was recorded");
            assert!(
                reached(",joined") > 0,
                "done.state.split never fired its row"
            );
            assert!(reached("active=paused") > 0, "paused was never reached");
            assert!(
                reached("entry:") > 0 && reached("exit:") > 0,
                "no entry or exit actions"
            );
        }
        if name == "coverage" {
            // Each shape the chart holds was reached.
            let reached = |needle: &str| expected.iter().filter(|l| l.contains(needle)).count();
            let (defaulted, internal) = (log_action(&ir, "defaulted"), log_action(&ir, "internal"));
            for shape in [
                format!("transition:{defaulted}:hold"),
                format!("transition:{internal}:room"),
                "OK active=duo,left,lb,right,ra ".to_string(),
                "OK active=duo,left,la,right,rb ".to_string(),
                "OK active=chain3 ".to_string(),
            ] {
                assert!(reached(&shape) > 0, "{name}: {shape} never reached");
            }
        }
        if name == "parallel_history" {
            let reached = |needle: &str| expected.iter().filter(|l| l.contains(needle)).count();
            for record in ["hd:", "hs:", "hw:", "active=p,ra,a2,a21,"] {
                assert!(reached(record) > 0, "{name}: {record} never reached");
            }
        }
        if !ir.guards.is_empty() {
            assert!(
                counts.guards_true > 0 && counts.guards_false > 0,
                "{name}: the guard answers were not mixed: {counts:?}"
            );
        }
        println!(
            "differential {name}: {} runs, {} steps, {} moved, {} refused, guards true/false {}/{}",
            counts.runs,
            counts.steps,
            counts.moved,
            counts.errors,
            counts.guards_true,
            counts.guards_false
        );
        total.runs += counts.runs;
        total.steps += counts.steps;
        total.moved += counts.moved;
        total.errors += counts.errors;
    }
    println!(
        "differential total: {} runs, {} steps, {} moved, {} refused; {transition_total} transition answers",
        total.runs, total.steps, total.moved, total.errors
    );
    // The population: every chart ran, and the totals cover every kind of
    // answer the comparison is about.
    assert_eq!(total.runs, charted * RUNS);
    assert!(total.steps >= (charted - 1) * RUNS, "{total:?}");
    assert!(total.moved > 0 && total.errors >= RUNS, "{total:?}");
    assert!(transition_total > 0, "transition was never asked");
    assert!(
        as_false_differs > 0,
        "errors taken as false changed no chart's run"
    );
}

/// A generated machine that is deliberately wrong must be noticed: the
/// differential compares real output, not just that both sides ran.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_differential_notices_a_generated_machine_that_differs() {
    let ir = from_xml(
        "broken",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a"><transition event="go" target="b"><raise event="noted"/></transition></state>
             <state id="b"><transition event="back" target="a"/></state>
           </scxml>"#,
    );
    let script = script_for(&ir, 0xbad0_0001);
    let (expected, _) = interpreter_lines(&ir, &script);
    // Break the generated source: drop the transition actions of every row.
    let source = gen_source("broken", &ir).replace("actions: &[0],", "actions: &[],");
    assert_ne!(
        source,
        gen_source("broken", &ir),
        "the mutation did not apply"
    );
    let actual = run_source(NOTICE_TEST, "broken", &source, &script);
    assert_ne!(actual, expected, "a mutated machine went unnoticed");
}

// ── History met while entering ───────────────────────────────────────────────
//
// Each expected line is the configuration the W3C algorithm's Appendix D
// gives, written out; the interpreter must print the same lines.

/// The lines the generated module of `ir` prints for `script`, checked
/// equal to the interpreter's.
fn both_engines(test: &str, name: &str, ir: &ResolvedChart, script: &str) -> Vec<String> {
    let generated = run_generated(test, name, ir, script);
    let (interpreted, _) = interpreter_lines(ir, script);
    assert_eq!(generated, interpreted, "{name}: the engines differ");
    generated
}

/// The chart starts in `p`, whose initial names `h0`: the first
/// configuration is `h0`'s default, `a` with every region, and `p` entered
/// again restores `h0`'s record.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_first_configuration_substitutes_a_history_state_the_initial_names() {
    let ir = from_xml("initial_history", INITIAL_HISTORY);
    let every = "p,a,r0,c0,r1,c1,r2,c2,r3,c3";
    let recorded = "h0:a;h1:a;h2:c0,c1,c2,c3";
    assert_eq!(
        both_engines(FIRST_TEST, "initial_history", &ir, "RUN 0\nout\nback\n"),
        [
            format!("OK active={every} history= actions="),
            format!("OK active=x history={recorded} actions="),
            format!("OK active={every} history={recorded} actions="),
        ]
    );
}

/// `go` enters `ph`, whose default names `r1` only, and `into` enters `c`,
/// whose initial names `ph`: either way `q` enters its other region, and
/// `ph`'s record restores both.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_completes_the_regions_a_written_default_leaves_out() {
    let ir = from_xml("region_default", &region_default(2));
    assert_eq!(
        both_engines(
            REGIONS_TEST,
            "region_default",
            &ir,
            "RUN 0\ngo\nback\ninto\nRUN 1\ninto\n"
        ),
        [
            "OK active=s history= actions=",
            "OK active=c,q,r1,r2 history= actions=",
            "OK active=s history=ph:r1,r2 actions=",
            "OK active=c,q,r1,r2 history=ph:r1,r2 actions=",
            "OK active=s history= actions=",
            "OK active=c,q,r1,r2 history= actions=",
        ]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_completes_them_at_two_thousand_regions() {
    let ir = from_xml("region_default_wide", &region_default(2_000));
    let regions: Vec<String> = (1..=2_000).map(|i| format!("r{i}")).collect();
    assert_eq!(
        both_engines(WIDE_TEST, "region_default_wide", &ir, "RUN 0\ngo\n"),
        [
            "OK active=s history= actions=".to_string(),
            format!("OK active=c,q,{} history= actions=", regions.join(",")),
        ]
    );
}

/// The position in the action table of the log labelled `label`.
fn log_action(ir: &ResolvedChart, label: &str) -> usize {
    ir.actions
        .iter()
        .position(
            |a| matches!(&a.kind, ActionKind::Log { label: Some(l), .. } if l.as_str() == label),
        )
        .unwrap_or_else(|| panic!("no log labelled {label}"))
}

/// `go` enters `h1`, whose default names `k`, whose initial names the
/// history state `h2`: both defaults are taken, with their actions, and
/// `back` then `go` restore both records.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_substitutes_on_a_default_path() {
    let ir = from_xml("default_path", DEFAULT_PATH);
    let (h1, h2) = (log_action(&ir, "h1"), log_action(&ir, "h2"));
    assert_eq!(
        both_engines(PATH_TEST, "default_path", &ir, "RUN 0\ngo\nback\ngo\n"),
        [
            "OK active=s history= actions=".to_string(),
            format!("OK active=p,k,k2 history= actions=transition:{h1}:h1;transition:{h2}:h2"),
            "OK active=s history=h1:k;h2:k2 actions=".to_string(),
            "OK active=p,k,k2 history=h1:k;h2:k2 actions=".to_string(),
        ]
    );
}

/// `X`, whose `go` enters `P` and whose `back` enters the shallow history
/// state `hP` of `P`; `P`'s initial names `A`, whose initial names `hq`, the
/// deep history child of the parallel state `Q` of the regions `r1` and
/// `r2`, whose leaves `r1a` and `r2a` each go to `r1b` and `r2b` on `next`.
const RESTORED_RECORD: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="X">
  <state id="X">
    <transition event="go" target="P"/>
    <transition event="back" target="hP"/>
  </state>
  <state id="P" initial="A">
    <history id="hP"/>
    <state id="A" initial="hq">
      <parallel id="Q">
        <history id="hq" type="deep"/>
        <state id="r1" initial="r1a">
          <state id="r1a"><transition event="next" target="r1b"/></state>
          <state id="r1b"/>
        </state>
        <state id="r2" initial="r2a">
          <state id="r2a"><transition event="next" target="r2b"/></state>
          <state id="r2b"/>
        </state>
      </parallel>
    </state>
    <state id="B"/>
    <transition event="out" target="X"/>
  </state>
</scxml>"#;

/// `back` enters the shallow history state `hP`, which recorded `A`, whose
/// initial names `hq`, the deep history child of the parallel state `Q`,
/// which recorded `r1b` and `r2b`: both records are restored.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_restores_a_record_met_inside_a_restored_state() {
    let ir = from_xml("restored_record", RESTORED_RECORD);
    let recorded = "hP:A;hq:r1b,r2b";
    assert_eq!(
        both_engines(
            RECORD_TEST,
            "restored_record",
            &ir,
            "RUN 0\ngo\nnext\nout\nback\n"
        ),
        [
            "OK active=X history= actions=".to_string(),
            "OK active=P,A,Q,r1,r1a,r2,r2a history= actions=".to_string(),
            "OK active=P,A,Q,r1,r1b,r2,r2b history= actions=".to_string(),
            format!("OK active=X history={recorded} actions="),
            format!("OK active=P,A,Q,r1,r1b,r2,r2b history={recorded} actions="),
        ]
    );
}

/// `go` enters `P` itself: once `hq` recorded `r1b` and `r2b`, the descent
/// from `P` meets `hq` and restores that record alone, and no region takes
/// its default leaf beside it.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_enters_only_the_record_met_below_a_target() {
    let ir = from_xml("record_below_target", RESTORED_RECORD);
    let recorded = "hP:A;hq:r1b,r2b";
    assert_eq!(
        both_engines(
            BELOW_TEST,
            "record_below_target",
            &ir,
            "RUN 0\ngo\nnext\nout\ngo\n"
        ),
        [
            "OK active=X history= actions=".to_string(),
            "OK active=P,A,Q,r1,r1a,r2,r2a history= actions=".to_string(),
            "OK active=P,A,Q,r1,r1b,r2,r2b history= actions=".to_string(),
            format!("OK active=X history={recorded} actions="),
            format!("OK active=P,A,Q,r1,r1b,r2,r2b history={recorded} actions="),
        ]
    );
}

/// `o`, whose `go` names the deep history states `h1` and `h2` of `P`,
/// defaulting to `x2` and to `r2`, the regions of the parallel state `a`,
/// whose region `r1` starts at `x1`.
const TWO_REGION_DEFAULTS: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="o">
  <state id="o"><transition event="go" target="h1 h2"/></state>
  <state id="P">
    <transition event="out" target="o"/>
    <history id="h1" type="deep"><transition target="x2"/></history>
    <history id="h2" type="deep"><transition target="r2"/></history>
    <parallel id="a">
      <state id="r1" initial="x1">
        <state id="x1"/>
        <state id="x2"><transition event="n" target="x1"/></state>
      </state>
      <state id="r2"/>
    </parallel>
    <state id="b"/>
  </state>
</scxml>"#;

/// Both history states are replaced before the entry set is built, so `a`
/// is completed once and `r1` holds `x2` alone; then their records restore
/// the configuration `P` left.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_replaces_two_history_states_before_it_completes_their_parallel_state() {
    let ir = from_xml("two_region_defaults", TWO_REGION_DEFAULTS);
    let recorded = "h1:x1,r2;h2:x1,r2";
    assert_eq!(
        both_engines(
            TWO_REGIONS_DEFAULT_TEST,
            "two_region_defaults",
            &ir,
            "RUN 0\ngo\nn\nout\ngo\n"
        ),
        [
            "OK active=o history= actions=".to_string(),
            "OK active=P,a,r1,x2,r2 history= actions=".to_string(),
            "OK active=P,a,r1,x1,r2 history= actions=".to_string(),
            format!("OK active=o history={recorded} actions="),
            format!("OK active=P,a,r1,x1,r2 history={recorded} actions="),
        ]
    );
}

/// `o` names the deep history state `h1` of `P`, defaulting to `x2` in the
/// region `r1` of `a`, beside the atomic region `r3` (`beside`), beside `s2`
/// in the parallel region `X` (`below`), and beside the shallow history state
/// `hq` of the region `r2` (`nested`).
const BESIDE_REGIONS: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="o">
  <state id="o">
    <transition event="beside" target="h1 r3"/>
    <transition event="below" target="h1 s2"/>
    <transition event="nested" target="h1 hq"/>
  </state>
  <state id="P">
    <transition event="out" target="o"/>
    <history id="h1" type="deep"><transition target="x2"/></history>
    <parallel id="a">
      <state id="r1" initial="x1"><state id="x1"/><state id="x2"/></state>
      <state id="r2" initial="q1">
        <history id="hq"><transition target="q2"/></history>
        <state id="q1"/>
        <state id="q2"/>
      </state>
      <state id="r3"/>
      <parallel id="X">
        <state id="s1" initial="t1"><state id="t1"/><state id="t2"/></state>
        <state id="s2"/>
      </parallel>
    </parallel>
  </state>
</scxml>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_enters_only_what_a_history_state_restores_beside_a_region() {
    let ir = from_xml("beside_regions", BESIDE_REGIONS);
    let lines = both_engines(
        BESIDE_REGION_TEST,
        "beside_regions",
        &ir,
        "RUN 0\nbeside\nRUN 0\nbelow\nRUN 0\nnested\nout\nnested\n",
    );
    let first = "OK active=P,a,r1,x2,r2,q1,r3,X,s1,t1,s2 history= actions=";
    assert_eq!(lines[1], first);
    assert_eq!(lines[3], first);
    assert_eq!(
        lines[5],
        "OK active=P,a,r1,x2,r2,q2,r3,X,s1,t1,s2 history= actions="
    );
    assert_eq!(lines.len(), 8);
}

/// `w` names the deep history state `h1` of `P` beside `q1`. With no
/// record, `h1` stands for `q2`, its default's default, so `Q` would hold
/// `q1` and `q2`.
const PINNED_DEFAULT: &str = r#"<state id="o"><transition event="go" target="P"/></state>
<parallel id="P">
  <history id="h1" type="deep"><transition target="hq"/></history>
  <state id="Q" initial="q1">
    <history id="hq"><transition target="q2"/></history>
    <state id="q1"><transition event="w" target="h1 q1"/></state>
    <state id="q2"/>
  </state>
  <state id="b"/>
</parallel>"#;

/// After `re`, `hq` records `q1`, so `w` from `q2`, which names `h1` and
/// `h2`, would enter `q1` and `q2`.
const KEPT_DEFAULT: &str = r#"<state id="o"><transition event="go" target="P"/></state>
<state id="P" initial="Q">
  <history id="h1" type="deep"><transition target="hq"/></history>
  <history id="h2" type="deep"><transition target="q2"/></history>
  <state id="Q" initial="q1">
    <history id="hq"><transition target="q2"/></history>
    <state id="q1"><transition event="re" target="Q"/><transition event="n" target="q2"/></state>
    <state id="q2"><transition event="w" target="h1 h2"/></state>
  </state>
</state>"#;

/// `resolve` admits both rows. Both engines refuse the microstep that would
/// give `Q` two active children, and keep the configuration they were given.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_microstep_into_an_illegal_configuration_is_refused_by_both_engines() {
    let row_of = |ir: &ResolvedChart, source: &str| {
        ir.transitions
            .iter()
            .position(|t| ir.states[t.source.index()].id == source)
            .expect("the row of w")
    };
    let ir = lowered("pinned_default", "o", PINNED_DEFAULT);
    let script = "RUN 0\ngo\nw\nw\n";
    let lines = both_engines(ILLEGAL_ENTRY_TEST, "pinned_default", &ir, script);
    let refused = format!("ERR illegal-entry {} Q", row_of(&ir, "q1"));
    assert_eq!(
        lines,
        [
            "OK active=o history= actions=",
            "OK active=P,Q,q1,b history= actions=",
            refused.as_str(),
            refused.as_str(),
        ]
    );
    let ir = lowered("kept_default", "o", KEPT_DEFAULT);
    let script = "RUN 0\ngo\nre\nn\nw\n";
    let lines = both_engines(ILLEGAL_ENTRY_TEST, "kept_default", &ir, script);
    let refused = format!("ERR illegal-entry {} Q", row_of(&ir, "q2"));
    assert_eq!(
        lines,
        [
            "OK active=o history= actions=",
            "OK active=P,Q,q1 history= actions=",
            "OK active=P,Q,q1 history=hq:q1 actions=",
            "OK active=P,Q,q2 history=hq:q1 actions=",
            refused.as_str(),
        ]
    );
}

/// `e` from `Q` names `h`, whose default leads to `Q`, and `hq`, which then
/// records `q2`: a state and one below it.
const ABOVE_ANOTHER: &str = r#"<parallel id="P">
  <history id="h" type="deep"><transition target="hr"/></history>
  <state id="R" initial="q2">
    <history id="hr" type="deep"><transition target="Q"/></history>
    <state id="Q" initial="q1">
      <transition event="e" target="h hq"/>
      <transition event="alone" target="h"/>
      <transition event="beside" target="hq b"/>
      <history id="hq" type="deep"><transition target="q1"/></history>
      <state id="q1"/>
      <state id="q2"/>
    </state>
  </state>
  <state id="b"/>
</parallel>"#;

/// `e` from `W` names `h`, whose default leads to `W`, and `hq` of the region
/// `Q` of `W`, which then records `q1`, the child `Q` starts at: the states
/// the two enter are a legal configuration all the same.
const ABOVE_REGION: &str = r#"<parallel id="P">
  <history id="h" type="deep"><transition target="hr"/></history>
  <state id="R" initial="W">
    <history id="hr" type="deep"><transition target="W"/></history>
    <parallel id="W">
      <transition event="e" target="h hq"/>
      <state id="Q" initial="q1">
        <history id="hq" type="deep"><transition target="q1"/></history>
        <state id="q1"/>
        <state id="q2"/>
      </state>
      <state id="v"/>
    </parallel>
  </state>
  <state id="b"/>
</parallel>"#;

/// `w` from `v1` names `h0` alone, whose default names `h1`, whose default is
/// `U`, and `hq`, which then records `u1` and `v1`: one written target that
/// stands for `U` and a state below it.
const ABOVE_BY_DEFAULT: &str = r#"<state id="W" initial="P">
  <history id="h0" type="deep"><transition target="h1 hq"/></history>
  <state id="P" initial="S">
    <history id="h1" type="deep"><transition target="U"/></history>
    <parallel id="S">
      <history id="hq" type="deep"><transition target="v1"/></history>
      <state id="U" initial="u1"><state id="u1"/></state>
      <state id="V" initial="v1"><state id="v1"><transition event="w" target="h0"/></state></state>
    </parallel>
  </state>
</state>"#;

/// Both engines refuse a row whose targets, each history state replaced,
/// hold a state and one below it, whether or not the states it would enter
/// are a legal configuration, name the upper state, and take the rows that
/// name one of the history states alone or beside a state apart from it.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_target_below_another_one_after_replacement_is_refused_by_both_engines() {
    let row_of = |ir: &ResolvedChart, source: &str| {
        ir.transitions
            .iter()
            .position(|t| ir.states[t.source.index()].id == source)
            .expect("the row of e")
    };
    let ir = lowered("above_another", "P", ABOVE_ANOTHER);
    let script = "RUN 0\ne\nalone\nRUN 0\nbeside\n";
    let lines = both_engines(ABOVE_ANOTHER_TEST, "above_another", &ir, script);
    let refused = format!("ERR illegal-entry {} Q", row_of(&ir, "Q"));
    assert_eq!(
        lines,
        [
            "OK active=P,R,Q,q2,b history= actions=",
            refused.as_str(),
            "OK active=P,R,Q,q1,b history=hq:q2 actions=",
            "OK active=P,R,Q,q2,b history= actions=",
            "OK active=P,R,Q,q2,b history=h:q2,b;hq:q2;hr:q2 actions=",
        ]
    );
    let ir = lowered("above_region", "P", ABOVE_REGION);
    let lines = both_engines(ABOVE_ANOTHER_TEST, "above_region", &ir, "RUN 0\ne\n");
    let refused = format!("ERR illegal-entry {} W", row_of(&ir, "W"));
    assert_eq!(
        lines,
        [
            "OK active=P,R,W,Q,q1,v,b history= actions=",
            refused.as_str(),
        ]
    );
    let ir = lowered("above_by_default", "W", ABOVE_BY_DEFAULT);
    let lines = both_engines(ABOVE_ANOTHER_TEST, "above_by_default", &ir, "RUN 0\nw\n");
    let refused = format!("ERR illegal-entry {} U", row_of(&ir, "v1"));
    assert_eq!(
        lines,
        [
            "OK active=W,P,S,U,u1,V,v1 history= actions=",
            refused.as_str(),
        ]
    );
}

/// How the history states of a pair are named: by two rows of `m` that
/// write them in both orders, by their parent's `initial` attribute or by
/// its `<initial>` element.
#[derive(Debug, Clone, Copy)]
enum Named {
    Row,
    Attribute,
    Element,
}

/// The compound state `p` with the deep history states `{p}h1` and `{p}h2`,
/// `{p}h2` declared first when `swapped`, and the parallel state `{p}a` of
/// the regions `{p}r1`, which starts at `{p}x1`, and `{p}r2`. With `beside`
/// the defaults are `{p}x2` and the atomic region `{p}r2`, and `{p}b` is a
/// third child; else `{p}r2` starts at `{p}y1` and the defaults are `{p}x2`
/// and `{p}y2`, one in each region. Returns the state, the rows of `m` that
/// enter it, and the states it enters.
fn history_pair(p: &str, swapped: bool, beside: bool, named: Named) -> (String, String, String) {
    let second = if beside {
        format!("{p}r2")
    } else {
        format!("{p}y2")
    };
    let h1 = format!(r#"<history id="{p}h1" type="deep"><transition target="{p}x2"/></history>"#);
    let h2 =
        format!(r#"<history id="{p}h2" type="deep"><transition target="{second}"/></history>"#);
    let histories = if swapped { h2 + &h1 } else { h1 + &h2 };
    let (r2, b) = if beside {
        (
            format!(r#"<state id="{p}r2"/>"#),
            format!(r#"<state id="{p}b"/>"#),
        )
    } else {
        (
            format!(
                r#"<state id="{p}r2" initial="{p}y1"><state id="{p}y1"/><state id="{p}y2"/></state>"#
            ),
            String::new(),
        )
    };
    let (attribute, element, rows) = match named {
        Named::Row => (
            String::new(),
            String::new(),
            format!(
                r#"<transition event="go{p}" target="{p}h1 {p}h2"/><transition event="go{p}r" target="{p}h2 {p}h1"/>"#
            ),
        ),
        Named::Attribute => (
            format!(r#" initial="{p}h1 {p}h2""#),
            String::new(),
            format!(r#"<transition event="go{p}" target="{p}"/>"#),
        ),
        Named::Element => (
            String::new(),
            format!(r#"<initial><transition target="{p}h1 {p}h2"/></initial>"#),
            format!(r#"<transition event="go{p}" target="{p}"/>"#),
        ),
    };
    let state = format!(
        r#"<state id="{p}"{attribute}>{element}{histories}<parallel id="{p}a"><state id="{p}r1" initial="{p}x1"><state id="{p}x1"/><state id="{p}x2"/></state>{r2}</parallel>{b}</state>"#
    );
    let entered = if beside {
        format!("{p},{p}a,{p}r1,{p}x2,{p}r2")
    } else {
        format!("{p},{p}a,{p}r1,{p}x2,{p}r2,{p}y2")
    };
    (state, rows, entered)
}

/// The pairs of history states of `history_pair`, whose defaults enter one
/// state in each region of a parallel state or one region beside a third
/// child, each named by rows in both written orders, by an `initial`
/// attribute and by an `<initial>` element, in both orders of declaration;
/// and the chart's initial list, which names the pair of `m`. Both engines
/// replace the history states before they build the entry set, so each
/// region takes the state its default names, in every form and order.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_replaces_two_history_states_in_every_list_form_and_order() {
    let (m, _, first) = history_pair("m", false, false, Named::Row);
    let mut states = String::new();
    let mut rows = String::new();
    let mut runs = Vec::new();
    let mut script = String::new();
    let prefixes = ["a", "b", "c", "d", "e", "f", "g", "h", "i", "j", "k", "l"];
    let mut next = prefixes.iter();
    for beside in [false, true] {
        for swapped in [false, true] {
            for named in [Named::Row, Named::Attribute, Named::Element] {
                let p = next.next().expect("a prefix for each pair");
                let (state, entering, entered) = history_pair(p, swapped, beside, named);
                states.push_str(&state);
                rows.push_str(&entering);
                let events: &[&str] = match named {
                    Named::Row => &["", "r"],
                    _ => &[""],
                };
                for suffix in events {
                    script.push_str(&format!("RUN 0\ngo{p}{suffix}\n"));
                    runs.push((
                        format!("{named:?}, swapped {swapped}, beside {beside}"),
                        entered.clone(),
                    ));
                }
            }
        }
    }
    let m = m.replacen(r#"<state id="m">"#, &format!(r#"<state id="m">{rows}"#), 1);
    let xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="mh1 mh2">{m}{states}</scxml>"#
    );
    let ir = from_xml("history_list_forms", &xml);
    let lines = both_engines(LIST_FORMS_TEST, "history_list_forms", &ir, &script);
    assert_eq!(lines.len(), 2 * runs.len(), "{lines:?}");
    for (run, (what, entered)) in lines.chunks(2).zip(&runs) {
        assert_eq!(
            run[0],
            format!("OK active={first} history= actions="),
            "{what}"
        );
        assert!(
            run[1].starts_with(&format!("OK active={entered} history=")),
            "{what}: {}",
            run[1]
        );
    }
}

// ── The first microstep of a sequential chart ────────────────────────────────

/// A sequential chart whose rows run exit, transition and entry actions: an
/// inherited wildcard row that enters a top-level final state, which halts
/// the machine and runs the exit actions of what is then active, a
/// targetless row and a guarded one.
const FIRST_ACTIONS: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="first_actions" initial="outer">
  <state id="outer" initial="a">
    <onentry><log label="outer in"/></onentry>
    <onexit><log label="outer out"/></onexit>
    <state id="a">
      <onexit><log label="a out"/></onexit>
      <transition event="go" target="b"><log label="go"/></transition>
      <transition event="stay"><log label="stay"/></transition>
    </state>
    <state id="b">
      <onentry><log label="b in"/></onentry>
      <transition event="go" cond="ready" target="a"/>
      <transition event="out" target="away"/>
    </state>
    <transition event="*" target="done"><log label="any"/></transition>
  </state>
  <state id="away"><onentry><log label="away in"/></onentry></state>
  <final id="done">
    <onentry><log label="done in"/></onentry>
    <onexit><log label="done out"/></onexit>
  </final>
</scxml>"#;

/// Script lines asking `transition_with_actions` for every leaf and event,
/// three seeds each.
fn first_script(ir: &ResolvedChart) -> String {
    transition_script(ir).replace("T ", "A ")
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn transition_with_actions_returns_the_first_microsteps_actions() {
    let mut charts = charts();
    charts.push((
        "first_actions".to_string(),
        from_xml("first_actions", FIRST_ACTIONS),
    ));
    let (mut asked, mut taken, mut with_actions) = (0, 0, 0);
    for (name, ir) in charts {
        if !gen_source(&name, &ir).contains("pub fn transition_with_actions") {
            continue;
        }
        let script = first_script(&ir);
        let expected = first_microsteps(&ir, &script);
        let actual = run_generated(ACTIONS_TEST, &name, &ir, &script);
        assert_eq!(actual.len(), expected.len(), "{name}: line count");
        if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
            panic!(
                "{name}: first difference at line {at} ({})\n  interpreter: {}\n  generated:   {}",
                script.lines().nth(at).unwrap_or(""),
                expected[at],
                actual[at]
            );
        }
        asked += expected.len();
        taken += expected.iter().filter(|l| *l != "NONE").count();
        with_actions += expected.iter().filter(|l| l.contains(':')).count();
        println!("first microsteps {name}: {} asked", expected.len());
    }
    // The population: answers of each kind, and in the chart of first
    // actions the halt's exit actions after the final state's entry.
    assert!(asked > 0 && taken > 0 && taken < asked, "{asked} {taken}");
    assert!(with_actions > 0, "no first microstep ran an action");
    let ir = from_xml("first_actions", FIRST_ACTIONS);
    let halted = first_microsteps(&ir, "A 0 b stay\n");
    assert!(halted[0].starts_with("done exit:"), "{halted:?}");
    assert!(halted[0].ends_with(":done"), "{halted:?}");
    println!("first microsteps: {asked} asked, {taken} taken, {with_actions} with actions");
}

// ── Guards that fail, and the bounds ─────────────────────────────────────────

/// The lines of `script` on `ir` in both engines, checked equal.
fn agreed(test: &str, name: &str, ir: &ResolvedChart, script: &str) -> Vec<String> {
    both_engines(test, name, ir, script)
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_failing_guard_refuses_the_step_in_both_engines() {
    // An approval row whose guard fails, beside an unguarded fallback that
    // a false guard would let fire.
    let ir = from_xml(
        "approval",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="review">
             <state id="review">
               <transition event="approve" cond="signed" target="approved"/>
               <transition event="approve" target="rejected"/>
             </state>
             <state id="approved"/>
             <state id="rejected"/>
           </scxml>"#,
    );
    let lines = agreed(
        FAILING_TEST,
        "approval",
        &ir,
        "RUN 0\nFAIL 0\napprove\nFAIL none\napprove\n",
    );
    assert_eq!(lines[2], "ERR guard 0 0");
    // Refused, the configuration stayed in `review`, which the next step
    // leaves.
    assert!(
        lines[4].starts_with("OK active=approved ") || lines[4].starts_with("OK active=rejected "),
        "{lines:?}"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_livelock_chart_reports_its_bound_on_both_sides() {
    let ir = from_xml("livelock", LIVELOCK);
    let lines = agreed(
        LIVELOCK_TEST,
        "livelock",
        &ir,
        "LIMITS 10 100000 10000\nRUN 0\n",
    );
    // The bound, the configuration and the last eight transitions taken.
    assert!(lines[1].starts_with("ERR livelock 10 "), "{lines:?}");
    let default = agreed(LIVELOCK_TEST, "livelock_default", &ir, "RUN 0\n");
    assert!(default[0].starts_with("ERR livelock 1000 "), "{default:?}");
    // A module generated with a bound of 10 refuses as the interpreter does
    // at that bound, with its default limits.
    let source = generate(
        &ir,
        &CodegenOptions::default()
            .with_source("livelock.scxml")
            .with_max_microsteps(10),
    )
    .expect("generated");
    assert!(source.contains("pub const MAX_MICROSTEPS: usize = 10;"));
    let generated = run_source(LIVELOCK_TEST, "livelock_ten", &source, "RUN 0\n");
    assert_eq!(generated[0], lines[1]);
}

/// A chain in which `go` takes `k` microsteps: the event's own, then `k - 1`
/// eventless ones, ending in `s{k}`.
fn chain_of_microsteps(k: usize) -> ResolvedChart {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0"><state id="s0"><transition event="go" target="s1"/></state>"#,
    );
    for i in 1..k {
        xml.push_str(&format!(
            r#"<state id="s{i}"><transition target="s{}"/></state>"#,
            i + 1
        ));
    }
    xml.push_str(&format!(r#"<state id="s{k}"/></scxml>"#));
    from_xml("chain", &xml)
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_step_of_k_microsteps_passes_with_bound_k_and_fails_with_k_minus_one() {
    for k in [1, 2, 5] {
        let ir = chain_of_microsteps(k);
        let script = format!(
            "LIMITS {k} 100000 10000\nRUN 0\ngo\nLIMITS {} 100000 10000\nRUN 0\ngo\n",
            k - 1
        );
        let lines = agreed(K_TEST, &format!("chain_{k}"), &ir, &script);
        assert!(
            lines[2].starts_with(&format!("OK active=s{k} ")),
            "k = {k}: {lines:?}"
        );
        assert!(
            lines[5].starts_with(&format!("ERR livelock {} ", k - 1)),
            "k = {k}: {lines:?}"
        );
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_bound_one_takes_one_microstep_and_an_ignored_event() {
    let ir = chain_of_microsteps(1);
    let lines = agreed(
        ONE_TEST,
        "chain_1",
        &ir,
        "LIMITS 1 100000 10000\nRUN 0\nunrelated\ngo\n",
    );
    assert_eq!(
        lines,
        [
            "LIMITS",
            "OK active=s0 history= actions=",
            "OK active=s0 history= actions=",
            "OK active=s1 history= actions=",
        ]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn two_thousand_done_events_settle_in_both_engines() {
    // A parallel state of 2,000 regions, each entering its final state at
    // once: 2,000 `done.state` events and the parallel state's own, which
    // no row takes, each dropped without a microstep.
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><parallel id="p">"#,
    );
    for i in 0..2_000 {
        xml.push_str(&format!(r#"<state id="r{i}"><final id="f{i}"/></state>"#));
    }
    xml.push_str("</parallel></scxml>");
    let ir = from_xml("done_events", &xml);
    let lines = agreed(DONE_TEST, "done_events", &ir, "RUN 0\n");
    assert!(
        lines[0].starts_with("OK active=p,r0,f0,"),
        "{}",
        &lines[0][..60]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_code_agrees_with_the_interpreter_at_a_bound_of_ten() {
    let mut refused = 0;
    for (n, (name, ir)) in charts().into_iter().enumerate() {
        let script = format!("LIMITS 10 100000 10000\n{}", script_for(&ir, seed_of(n)));
        let (expected, _) = interpreter_lines(&ir, &script);
        let actual = run_generated(TEN_TEST, &name, &ir, &script);
        assert_eq!(actual.len(), expected.len(), "{name}: line count");
        if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
            panic!(
                "{name}: first difference at output line {at}\n  interpreter: {}\n  generated:   {}",
                expected[at], actual[at]
            );
        }
        refused += expected
            .iter()
            .filter(|l| l.starts_with("ERR livelock 10 "))
            .count();
    }
    assert!(refused >= RUNS, "{refused} refusals at the bound");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_raise_storm_stops_at_the_action_bound_as_the_interpreter_does() {
    let raises = r#"<raise event="e"/>"#.repeat(1_000);
    let ir = from_xml(
        "storm",
        &format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><state id="a"><onentry>{raises}</onentry><transition target="a"/></state></scxml>"#
        ),
    );
    let lines = agreed(STORM_TEST, "storm", &ir, "LIMITS 1000 10000 10000\nRUN 0\n");
    assert_eq!(lines, ["LIMITS", "ERR actions 10000"]);
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_queue_past_its_bound_is_refused_as_the_interpreter_does() {
    let raises = r#"<raise event="e"/>"#.repeat(4);
    let ir = from_xml(
        "queue",
        &format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><state id="a"><transition event="go" target="b"/></state><state id="b"><onentry>{raises}</onentry></state></scxml>"#
        ),
    );
    let lines = agreed(
        QUEUE_TEST,
        "queue",
        &ir,
        "LIMITS 1000 100000 3\nRUN 0\ngo\nLIMITS 1000 100000 4\ngo\n",
    );
    assert_eq!(lines[2], "ERR queue 3");
    assert!(lines[4].starts_with("OK active=b "), "{lines:?}");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_cycle_of_raised_events_is_refused_at_the_same_bound_by_both_engines() {
    // Each microstep raises the event the next one takes.
    let ir = from_xml(
        "raise_cycle",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a"><transition event="e" target="a"><raise event="e"/></transition></state>
           </scxml>"#,
    );
    let lines = agreed(CYCLE_TEST, "raise_cycle", &ir, "RUN 0\ne\n");
    assert!(
        lines[1].starts_with("ERR livelock 1000 a 0,0,0,0,0,0,0,0"),
        "{lines:?}"
    );
}

// ── Halting and the trace ────────────────────────────────────────────────────

/// `go` leaves `p` for the top-level final state `done`, which halts the
/// machine; every state has an exit action.
const HALTING: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="halting" initial="p">
  <state id="p" initial="a">
    <onexit><log label="p out"/></onexit>
    <state id="a">
      <onexit><log label="a out"/></onexit>
      <transition event="go" target="done"/>
      <transition event="stop" target="end"/>
    </state>
  </state>
  <parallel id="end">
    <onexit><log label="end out"/></onexit>
    <state id="e1">
      <onexit><log label="e1 out"/></onexit>
      <final id="f1"><onexit><log label="f1 out"/></onexit></final>
    </state>
    <state id="e2">
      <onexit><log label="e2 out"/></onexit>
      <final id="f2"><onexit><log label="f2 out"/></onexit></final>
    </state>
    <transition event="done.state.end" target="done"/>
  </parallel>
  <final id="done">
    <onentry><log label="done in"/></onentry>
    <onexit><log label="done out"/></onexit>
  </final>
</scxml>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn reaching_a_top_level_final_state_runs_every_exit_action_in_both_engines() {
    let ir = from_xml("halting", HALTING);
    let done_out = log_action(&ir, "done out");
    let lines = agreed(
        HALT_EXIT_TEST,
        "halting",
        &ir,
        "RUN 0\nTRACE go\nRUN 1\nTRACE stop\n",
    );
    // The halt runs `done`'s exit action last, and the last microstep
    // records `done` as exited too.
    for at in [1, 3] {
        assert!(
            lines[at].ends_with(&format!(";exit:{done_out}:done")),
            "{lines:?}"
        );
        assert!(lines[at].contains("halted=done "), "{lines:?}");
        assert!(lines[at].contains("|done "), "{}", lines[at]);
    }
    // Through the parallel state's completion: the microstep of its
    // `done.state.end` leaves every state of `end` and enters `done`.
    assert!(
        lines[3].contains(";done.state.end|2|f2,e2,f1,e1,end,done|done "),
        "{}",
        lines[3]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_halted_configuration_answers_halted() {
    let ir = from_xml("halting", HALTING);
    let lines = agreed(
        HALTED_TEST,
        "halting",
        &ir,
        "RUN 0\ngo\nTRACE go\nTRACE stop\n",
    );
    for at in [2, 3] {
        assert!(
            lines[at].starts_with("TRACE outcome=Halted halted=done micro= OK active=done "),
            "{lines:?}"
        );
        assert!(lines[at].ends_with("actions="), "{lines:?}");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_chart_that_starts_final_is_halted() {
    let ir = from_xml(
        "starts_final",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="end">
             <final id="end"><onentry><log label="in"/></onentry><onexit><log label="out"/></onexit></final>
             <state id="later"/>
           </scxml>"#,
    );
    let lines = agreed(
        STARTS_FINAL_TEST,
        "starts_final",
        &ir,
        "TRACE RUN 0\nTRACE go\n",
    );
    assert!(
        lines[0].starts_with("TRACE outcome=Taken halted=end micro=-||end|end OK active=end "),
        "{lines:?}"
    );
    assert!(
        lines[1].starts_with("TRACE outcome=Halted halted=end "),
        "{lines:?}"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_tells_an_ignored_event_from_a_targetless_transition() {
    let ir = from_xml(
        "noop",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a"><transition event="noop"/></state>
           </scxml>"#,
    );
    let lines = agreed(
        IGNORED_TEST,
        "noop",
        &ir,
        "RUN 0\nTRACE noop\nTRACE unrelated\n",
    );
    assert!(
        lines[1].starts_with("TRACE outcome=Taken halted=- micro=noop|0|| "),
        "{lines:?}"
    );
    assert!(
        lines[2].starts_with("TRACE outcome=NoTransition halted=- micro= "),
        "{lines:?}"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_traces_match_the_interpreters_on_every_chart() {
    let mut micro = 0;
    for (n, (name, ir)) in charts().into_iter().enumerate() {
        let script: String = script_for(&ir, seed_of(n))
            .lines()
            .map(|l| format!("TRACE {l}\n"))
            .collect();
        let (expected, _) = interpreter_lines(&ir, &script);
        let actual = run_generated(TRACES_TEST, &name, &ir, &script);
        assert_eq!(actual.len(), expected.len(), "{name}: line count");
        if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
            panic!(
                "{name}: first difference at output line {at}\n  interpreter: {}\n  generated:   {}",
                expected[at], actual[at]
            );
        }
        micro += expected
            .iter()
            .map(|l| l.matches('|').count() / 3)
            .sum::<usize>();
    }
    println!("traces: {micro} microsteps compared");
    assert!(micro > 1_000, "{micro} microsteps");
}

// ── Guard context and quorum ─────────────────────────────────────────────────

/// `body` in a chart that declares the extension namespace, starting in
/// `initial`.
fn with_quorums(name: &str, body: &str, initial: &str) -> ResolvedChart {
    from_xml(
        name,
        &format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
        ),
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn one_guard_text_on_two_rows_is_asked_with_each_rows_quorum_in_both_engines() {
    let ir = with_quorums(
        "quorum_rows",
        r#"<state id="a"><transition event="go" target="b" cond="signed" gnomes:quorum="2"/></state>
           <state id="b"><transition event="go" target="c" cond="signed" gnomes:quorum="3"/></state>
           <state id="c"/>"#,
        "a",
    );
    assert_eq!(ir.guards.len(), 1, "one text, one guard id");
    let lines = agreed(
        QUORUM_ROWS_TEST,
        "quorum_rows",
        &ir,
        "RUN 0\nGUARDS hold\nQUORUM met\nASKED\ngo\nASKED\ngo\nASKED\n",
    );
    // Each row's guard, then its quorum, the context naming the row and
    // its quorum: 2, then 3.
    assert_eq!(
        lines[3..],
        [
            "ASKED ",
            "OK active=b history= actions=",
            "ASKED g:0:signed:0:a:2;q:0:2:0:a:2",
            "OK active=c history= actions=",
            "ASKED g:0:signed:1:b:3;q:1:3:1:b:3",
        ]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_quorum_without_a_guard_blocks_when_not_met_in_both_engines() {
    let ir = with_quorums(
        "quorum_alone",
        r#"<state id="a"><transition event="approve" target="b" gnomes:quorum="2"/></state>
           <state id="b"/>"#,
        "a",
    );
    assert_eq!(ir.transitions[0].guard_id, None);
    let lines = agreed(
        QUORUM_BLOCKS_TEST,
        "quorum_alone",
        &ir,
        "RUN 0\nQUORUM unmet\napprove\nASKED\nQUORUM met\napprove\n",
    );
    assert_eq!(
        lines,
        [
            "OK active=a history= actions=",
            "QUORUM",
            "OK active=a history= actions=",
            "ASKED q:0:2:0:a:2",
            "QUORUM",
            "OK active=b history= actions=",
        ]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_asks_an_inherited_guard_once_per_selection() {
    let ir = from_xml(
        "inherited",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
             <parallel id="p">
               <transition event="go" target="out" cond="ready"/>
               <state id="r1"/><state id="r2"/><state id="r3"/>
             </parallel>
             <state id="out"/>
           </scxml>"#,
    );
    let lines = agreed(
        INHERITED_TEST,
        "inherited",
        &ir,
        "RUN 0\nGUARDS hold\nASKED\ngo\nASKED\n",
    );
    assert_eq!(lines[2], "ASKED ");
    assert_eq!(lines[3], "OK active=out history= actions=");
    assert_eq!(
        lines[4], "ASKED g:0:ready:0:p:-",
        "one ask for three regions"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_asks_the_table_text_of_each_guard() {
    let mut asks = 0;
    for (n, (name, ir)) in charts().into_iter().enumerate() {
        if ir.guards.is_empty() {
            continue;
        }
        // Each step followed by the asks it made, on both sides.
        let script: String = events_for(&ir, seed_of(n))
            .lines()
            .take(2_000)
            .map(|l| format!("{l}\nASKED\n"))
            .collect();
        let lines = agreed(TABLE_TEXT_TEST, &name, &ir, &script);
        for line in lines.iter().filter_map(|l| l.strip_prefix("ASKED ")) {
            for ask in line.split(';').filter(|a| a.starts_with("g:")) {
                let mut parts = ask.splitn(3, ':').skip(1);
                let id: usize = parts.next().and_then(|i| i.parse().ok()).expect("an id");
                let rest = parts.next().expect("the text");
                assert!(
                    rest.starts_with(&format!("{}:", ir.guards[id])),
                    "{name}: {ask}"
                );
                asks += 1;
            }
        }
    }
    assert!(asks > 100, "{asks} guards asked");
}

// ── Available and fire ───────────────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_available_lists_every_row_of_every_active_leaf_in_priority_order() {
    let mut rows = 0;
    let mut kinds = [0; 4];
    for (n, (name, ir)) in charts().into_iter().enumerate() {
        // After each step, the rows of the configuration and their verdicts.
        let script: String = events_for(&ir, seed_of(n))
            .lines()
            .take(600)
            .map(|l| format!("{l}\nAVAIL\n"))
            .collect();
        let lines = agreed(AVAILABLE_TEST, &name, &ir, &script);
        for line in lines.iter().filter_map(|l| l.strip_prefix("AVAIL ")) {
            for row in line.split(';').filter(|r| !r.is_empty()) {
                rows += 1;
                let at = ["holds", "shadowed", "guard:", "quorum:"]
                    .iter()
                    .position(|k| {
                        row.rsplit(':').next() == Some(*k) || row.contains(&format!(":{k}"))
                    })
                    .unwrap_or(0);
                kinds[at] += 1;
            }
        }
    }
    println!("available: {rows} rows, holds/shadowed/guard/quorum {kinds:?}");
    assert!(rows > 1_000, "{rows} rows");
    assert!(kinds[0] > 0 && kinds[1] > 0 && kinds[2] > 0, "{kinds:?}");
    // In parallel_checks, every row of every active leaf, each region's
    // in turn.
    let ir = examples::resolved("parallel_checks");
    let lines = agreed(
        AVAILABLE_TEST,
        "parallel_checks_start",
        &ir,
        "RUN 0\nAVAIL\n",
    );
    assert!(lines[1].matches(';').count() >= 2, "{}", lines[1]);
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_candidates_ask_no_guard() {
    let ir = examples::resolved("parallel_checks");
    let lines = agreed(
        CANDIDATES_TEST,
        "parallel_checks",
        &ir,
        "RUN 0\nASKED\nCANDS\nASKED\n",
    );
    assert!(lines[2].len() > "CANDS ".len(), "{lines:?}");
    assert_eq!(lines[3], "ASKED ", "candidates asked a guard");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn firing_an_enabled_row_equals_stepping_its_event_in_both_engines() {
    let ir = examples::resolved("document_lifecycle");
    // The row of `submit`, which no other row of `draft` takes.
    let submit = ir
        .transitions
        .iter()
        .position(|t| t.descriptors.iter().any(|d| d.to_string() == "submit"))
        .expect("the submit row");
    let lines = agreed(
        FIRE_STEP_TEST,
        "document_lifecycle",
        &ir,
        &format!("RUN 0\nGUARDS hold\nTRACE FIRE {submit}\nRUN 0\nTRACE submit\n"),
    );
    // The same configuration and actions; the fired microstep has no
    // event.
    let fired = lines[2].replacen("micro=-|", "micro=submit|", 1);
    assert_eq!(fired, lines[4]);
    assert!(lines[4].contains("OK active=submitted "), "{lines:?}");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_fire_refuses_by_name() {
    let ir = from_xml(
        "fire",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a"><transition event="go" target="b" cond="ready"/></state>
             <state id="b"><transition event="back" target="a"/></state>
           </scxml>"#,
    );
    let lines = agreed(
        FIRE_REFUSES_TEST,
        "fire",
        &ir,
        "RUN 0\nFIRE 1\nGUARDS fail\nFIRE 0\nGUARDS hold\nFIRE 0\n",
    );
    assert_eq!(
        lines,
        [
            "OK active=a history= actions=",
            "ERR not-active 1 b",
            "GUARDS",
            "ERR blocked 0",
            "GUARDS",
            "OK active=b history= actions=",
        ]
    );
}

// ── Begin and resume ─────────────────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_host_that_runs_actions_between_microsteps_sees_their_effect() {
    // `load` assigns `ready`, which the eventless row of `b` asks.
    let ir = from_xml(
        "host",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a">
               <transition event="load" target="b"><assign location="ready" expr="true"/></transition>
             </state>
             <state id="b"><transition cond="ready" target="c"/></state>
             <state id="c"/>
           </scxml>"#,
    );
    let lines = agreed(
        HOST_TEST,
        "host",
        &ir,
        "RUN 0\nGUARDS fail\nHOST load\nRUN 0\nGUARDS fail\nload\n",
    );
    // Run between microsteps, the assignment is seen: `c`, after two
    // microsteps; through `step`, it is not: `b`.
    assert_eq!(lines[2], "OK active=c history= actions= 2");
    assert!(lines[5].starts_with("OK active=b "), "{lines:?}");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_step_equals_its_begin_resume_loop() {
    for (n, (name, ir)) in charts().into_iter().enumerate() {
        // A step refuses the content of a chart the caller must run; such a
        // chart is driven through the loop alone.
        if marked(&ir) {
            continue;
        }
        let plain: String = events_for(&ir, seed_of(n))
            .lines()
            .take(800)
            .map(|l| format!("{l}\n"))
            .collect();
        let looped: String = plain
            .lines()
            .map(|l| {
                if l.starts_with("RUN ") {
                    format!("{l}\n")
                } else {
                    format!("LOOP {l}\n")
                }
            })
            .collect();
        let stepped = agreed(LOOP_TEST, &name, &ir, &plain);
        let resumed = agreed(LOOP_TEST, &format!("{name}_loop"), &ir, &looped);
        assert_eq!(resumed, stepped, "{name}");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_code_agrees_with_the_interpreter_microstep_by_microstep() {
    let mut micros = 0;
    for (n, (name, ir)) in charts().into_iter().enumerate() {
        let script: String = events_for(&ir, seed_of(n))
            .lines()
            .take(800)
            .map(|l| {
                if l.starts_with("RUN ") {
                    format!("{l}\n")
                } else {
                    format!("MICRO {l}\n")
                }
            })
            .collect();
        let lines = agreed(MICRO_TEST, &name, &ir, &script);
        micros += lines
            .iter()
            .map(|l| l.matches(" / ").count() + 1)
            .sum::<usize>();
    }
    println!("microsteps compared one by one: {micros}");
    assert!(micros > 1_000, "{micros}");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn an_action_skipped_raises_nothing_and_an_event_between_two_keeps_its_place_in_both_engines() {
    // Raises in the transition and in the entry of a final state, so that
    // the events of a skipped raise and `done.state.p` meet at one place.
    let ir = from_xml(
        "skipped",
        r##"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a"><transition event="go" target="p"><raise event="one"/><raise event="two"/></transition></state>
             <state id="p" initial="f">
               <transition event="*"/>
               <final id="f"><onentry><send event="three" target="#_internal"/><raise event="four"/></onentry></final>
             </state>
           </scxml>"##,
    );
    let lines = agreed(
        SKIP_TEST,
        "skipped",
        &ir,
        "RUN 0\nMICRO go\nRUN 0\nSKIP go\n",
    );
    let events = |line: &str| -> Vec<String> {
        line.split(" / ")
            .filter_map(|m| m.split(' ').nth(1)?.split('|').next().map(str::to_string))
            .collect()
    };
    assert_eq!(
        events(&lines[1]),
        ["go", "one", "two", "three", "four", "done.state.p"]
    );
    assert_eq!(
        events(&lines[3]),
        ["go", "one", "extra", "three", "done.state.p"]
    );

    let mut dropped = 0;
    for (n, (name, ir)) in charts().into_iter().enumerate() {
        let script = |prefix: &str| -> String {
            events_for(&ir, seed_of(n))
                .lines()
                .take(200)
                .map(|l| {
                    if l.starts_with("RUN ") {
                        format!("{l}\n")
                    } else {
                        format!("{prefix} {l}\n")
                    }
                })
                .collect()
        };
        let skipped = agreed(SKIP_TEST, &name, &ir, &script("SKIP"));
        dropped += usize::from(skipped != interpreter_lines(&ir, &script("MICRO")).0);
    }
    println!("charts whose run a skipped action changes: {dropped}");
    assert!(dropped > 0, "no chart raises an event a skip drops");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn transition_equals_the_first_microstep_on_a_chart_with_follow_ups() {
    // `go` enters `b`, whose eventless row the step then takes to `c`.
    let ir = from_xml(
        "follow_up",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a"><transition event="go" target="b"/></state>
             <state id="b"><transition target="c"/></state>
             <state id="c"/>
           </scxml>"#,
    );
    let source = gen_source("follow_up", &ir);
    assert!(source.contains("pub const FOLLOW_UPS: bool = true;"));
    let asks = transition_script(&ir);
    let expected = interpreter_transitions(&ir, &asks);
    let actual = run_generated(FOLLOW_UP_TEST, "follow_up", &ir, &asks);
    assert_eq!(actual, expected);
    // From `a`, `go` gives `b`, the first microstep's leaf; the step ends
    // in `c`.
    assert_eq!(actual[0], "b");
    let stepped = agreed(FOLLOW_UP_TEST, "follow_up_step", &ir, "RUN 0\ngo\n");
    assert!(stepped[1].starts_with("OK active=c "), "{stepped:?}");
}

// ── The work of a step ───────────────────────────────────────────────────────

/// A parallel state of `n` regions, each of two states, the first going to
/// the second on `go`.
fn wide(n: usize) -> ResolvedChart {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><parallel id="p">"#,
    );
    for i in 0..n {
        xml.push_str(&format!(
            r#"<state id="r{i}" initial="a{i}"><state id="a{i}"><transition event="go" target="b{i}"/></state><state id="b{i}"/></state>"#
        ));
    }
    xml.push_str("</parallel></scxml>");
    from_xml("wide", &xml)
}

/// The work of the step `go` from the first configuration of `wide(n)`,
/// counted by the generated module's hooks, which the test fills in: the
/// rows selection reads, the conflict tests of conflict removal and the
/// states the exit sets read.
fn work_of_a_wide_step(n: usize) -> usize {
    let ir = wide(n);
    let counter = "std::sync::atomic::AtomicUsize";
    let count = "WORK.fetch_add(1, std::sync::atomic::Ordering::Relaxed);";
    let source = gen_source("wide", &ir);
    let counted = source
        .replace(
            "fn note_conflict_test() {}",
            &format!("fn note_conflict_test() {{\n    {count}\n}}"),
        )
        .replace(
            "fn note_row() {}",
            &format!("fn note_row() {{\n    {count}\n}}"),
        )
        .replace(
            "fn note_exit_step() {}",
            &format!("fn note_exit_step() {{\n    {count}\n}}"),
        )
        + &format!("\npub static WORK: {counter} = {counter}::new(0);\n");
    assert_eq!(
        counted.matches(count).count(),
        3,
        "every hook was filled in"
    );
    let dir = work_dir(BUDGET_TEST, &format!("wide_{n}"));
    write_into(&dir, "chart.rs", &counted);
    let main = write_into(
        &dir,
        "main.rs",
        "mod chart;\nuse chart::*;\nuse std::sync::atomic::Ordering;\n\nfn main() {\n    \
         let guards = guard_fn(|_, _| true, |_, _, _| true);\n    \
         let start = Config::initial(&guards).expect(\"initial\").config;\n    \
         let before = WORK.load(Ordering::Relaxed);\n    \
         let next = start.step_named(\"go\", &guards).expect(\"step\");\n    \
         let after = WORK.load(Ordering::Relaxed);\n    \
         println!(\"{} {}\", after - before, next.config.active_ids().len());\n}\n",
    );
    let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    // A module of 9,000 states takes longer to compile than a child of the
    // harness may run.
    let built = output_within_for(
        rustc().args(["--edition=2024", "-o"]).arg(&exe).arg(&main),
        &format!("wide_{n}: rustc"),
        std::time::Duration::from_secs(300),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "wide_{n} does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = output_within(
        &mut std::process::Command::new(&exe),
        &format!("wide_{n}: the step"),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let out = String::from_utf8(run.stdout).expect("utf-8");
    let (work, active) = out.trim().split_once(' ').expect("two numbers");
    assert_eq!(active, (2 * n + 1).to_string(), "every region moved");
    work.parse().expect("a count")
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_wide_parallel_step_stays_within_its_budget() {
    let small = work_of_a_wide_step(1_000);
    let large = work_of_a_wide_step(3_000);
    println!("work of a wide step: {small} at 1,000 regions, {large} at 3,000");
    for (n, work) in [(1_000, small), (3_000, large)] {
        assert!((n..=4 * n).contains(&work), "{work} at {n} regions");
    }
    assert!(large < 4 * small, "{small} then {large}");
}

/// A parallel state `p` of `n` regions beside a top-level state `out`. Each
/// region is a compound state with a deep and a shallow history child, `a`,
/// `b` and a final state `f`: `go` moves each `a` to `b`, `finish` each `b`
/// to `f`, `close` the `b` of each region in the second half to `f`, and
/// `leave` goes from `p` to `out`. The `b` of the first region also holds
/// `n` targetless rows, each on an event of its own, which no run sends.
fn wide_with_histories_and_finals(n: usize) -> ResolvedChart {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><parallel id="p">"#,
    );
    for i in 0..n {
        let close = if 2 * i >= n {
            format!(r#"<transition event="close" target="r{i}f"/>"#)
        } else {
            String::new()
        };
        let own: String = if i == 0 {
            (0..n)
                .map(|j| format!(r#"<transition event="e{j}"/>"#))
                .collect()
        } else {
            String::new()
        };
        xml.push_str(&format!(
            r#"<state id="r{i}" initial="r{i}a"><history id="r{i}d" type="deep"/><history id="r{i}s" type="shallow"/><state id="r{i}a"><transition event="go" target="r{i}b"/></state><state id="r{i}b"><transition event="finish" target="r{i}f"/>{close}{own}</state><final id="r{i}f"/></state>"#
        ));
    }
    xml.push_str(r#"<transition event="leave" target="out"/></parallel><state id="out"/></scxml>"#);
    from_xml("wide_chart", &xml)
}

/// A parallel state `p` of `n` regions, each a compound state whose `a`
/// moves to a final state `f` on `finish`, and a last region `z` of `n`
/// atomic states, which `finish` leaves in its first.
fn wide_beside_a_long_region(n: usize) -> ResolvedChart {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><parallel id="p">"#,
    );
    for i in 0..n {
        xml.push_str(&format!(
            r#"<state id="r{i}" initial="r{i}a"><state id="r{i}a"><transition event="finish" target="r{i}f"/></state><final id="r{i}f"/></state>"#
        ));
    }
    xml.push_str(r#"<state id="z" initial="z0">"#);
    for i in 0..n {
        xml.push_str(&format!(r#"<state id="z{i}"/>"#));
    }
    xml.push_str("</state></parallel></scxml>");
    from_xml("long_region", &xml)
}

/// The work one step of a run counts: the run's label, the count of each
/// hook the test filled in, in the order given, and the numbers of states
/// the step's microsteps exited and entered, or, for a call of `available`,
/// the rows it listed and zero.
struct Counted {
    label: String,
    work: Vec<u64>,
    exited: u64,
    entered: u64,
}

/// Generate `ir` as a module with each hook of `hooks` filled in with a
/// counter of its own, compile it with a driver, and take each run of
/// `runs` from the first configuration: the events before it, then the
/// step it counts, `(label, before, Some(event))`, or the call of
/// `available` it counts, `(label, before, None)`.
fn counted_runs(
    test: &str,
    name: &str,
    ir: &ResolvedChart,
    hooks: &[&str],
    runs: &[(&str, &[&str], Option<&str>)],
) -> Vec<Counted> {
    let counter = "std::sync::atomic::AtomicU64";
    let mut counted = gen_source(name, ir);
    let mut statics = String::new();
    for (k, hook) in hooks.iter().enumerate() {
        let count = format!("COUNT_{k}.fetch_add(1, std::sync::atomic::Ordering::Relaxed);");
        let empty = format!("fn {hook}() {{}}");
        assert_eq!(counted.matches(&empty).count(), 1, "the hook {hook}");
        counted = counted.replace(&empty, &format!("fn {hook}() {{\n    {count}\n}}"));
        statics.push_str(&format!(
            "\npub static COUNT_{k}: {counter} = {counter}::new(0);\n"
        ));
    }
    counted.push_str(&statics);
    let dir = work_dir(test, name);
    write_into(&dir, "chart.rs", &counted);
    let loads: Vec<String> = (0..hooks.len())
        .map(|k| format!("COUNT_{k}.load(Ordering::Relaxed)"))
        .collect();
    let mut main = format!(
        "mod chart;\nuse chart::*;\nuse std::sync::atomic::Ordering;\n\n\
         fn counts() -> Vec<u64> {{\n    vec![{}]\n}}\n\n\
         fn work(start: &[u64]) -> String {{\n    \
         let work: Vec<String> = counts().iter().zip(start).map(|(b, a)| (b - a).to_string()).collect();\n    \
         work.join(\",\")\n}}\n\n\
         fn reach(before: &[&str]) -> Config {{\n    \
         let guards = guard_fn(|_, _| true, |_, _, _| true);\n    \
         let mut config = Config::initial(&guards).expect(\"initial\").config;\n    \
         for e in before {{\n        \
         config = config.step_named(e, &guards).expect(\"step\").config;\n    }}\n    \
         config\n}}\n\n\
         fn run(label: &str, before: &[&str], event: &str) {{\n    \
         let guards = guard_fn(|_, _| true, |_, _, _| true);\n    \
         let config = reach(before);\n    \
         let start = counts();\n    \
         let next = config.step_named(event, &guards).expect(\"step\");\n    \
         let work = work(&start);\n    \
         let exited: usize = next.microsteps.iter().map(|m| m.exited.len()).sum();\n    \
         let entered: usize = next.microsteps.iter().map(|m| m.entered.len()).sum();\n    \
         println!(\"{{label}} {{work}} {{exited}} {{entered}}\");\n}}\n\n\
         fn available(label: &str, before: &[&str]) {{\n    \
         let guards = guard_fn(|_, _| true, |_, _, _| true);\n    \
         let config = reach(before);\n    \
         let start = counts();\n    \
         let rows = config.available(&guards).expect(\"available\").len();\n    \
         let work = work(&start);\n    \
         println!(\"{{label}} {{work}} {{rows}} 0\");\n}}\n\nfn main() {{\n",
        loads.join(", ")
    );
    for (label, before, event) in runs {
        main.push_str(&match event {
            Some(event) => format!("    run({label:?}, &{before:?}, {event:?});\n"),
            None => format!("    available({label:?}, &{before:?});\n"),
        });
    }
    main.push_str("}\n");
    let main = write_into(&dir, "main.rs", &main);
    let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    let built = output_within_for(
        rustc().args(["--edition=2024", "-o"]).arg(&exe).arg(&main),
        &format!("{name}: rustc"),
        COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "{name} does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = output_within(
        &mut std::process::Command::new(&exe),
        &format!("{name}: the runs"),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(run.status.success(), "{name}: the runs fail");
    let out = String::from_utf8(run.stdout).expect("utf-8");
    out.lines()
        .map(|line| {
            let fields: Vec<&str> = line.split(' ').collect();
            let [label, work, exited, entered] = fields[..] else {
                panic!("{name}: {line}");
            };
            Counted {
                label: label.to_string(),
                work: work
                    .split(',')
                    .map(|w| w.parse().expect("a count"))
                    .collect(),
                exited: exited.parse().expect("a count"),
                entered: entered.parse().expect("a count"),
            }
        })
        .collect()
}

/// The hooks the generated module of `wide_with_histories_and_finals`
/// counts, each with a counter of its own.
const WIDE_CHART_HOOKS: &[&str] = &["note_exit_step", "note_available_step", "note_row"];

/// The numbers of regions of the generated wide chart's two modules. The
/// larger is a module of 9,002 states, as large as `wide(3_000)`; the module
/// at 3,000 regions, of 18,002 states, is compiled by
/// `a_generated_module_of_eighteen_thousand_states_compiles_on_the_default_stack`.
const WIDE_CHART_REGIONS: [usize; 2] = [500, 1_500];

/// The runs of the generated module of `wide_with_histories_and_finals(n)`
/// at each size of `WIDE_CHART_REGIONS`, built and run once for the tests
/// that read them.
fn wide_chart_runs(n: usize) -> &'static [Counted] {
    static BUILT: [std::sync::OnceLock<Vec<Counted>>; 2] =
        [std::sync::OnceLock::new(), std::sync::OnceLock::new()];
    let slot = WIDE_CHART_REGIONS
        .iter()
        .position(|&r| r == n)
        .unwrap_or_else(|| panic!("no run at {n} regions"));
    BUILT[slot].get_or_init(|| {
        let ir = wide_with_histories_and_finals(n);
        let runs: &[(&str, &[&str], Option<&str>)] = &[
            ("go", &[], Some("go")),
            ("finish", &["go"], Some("finish")),
            ("leave", &["go", "finish"], Some("leave")),
            ("late", &["go", "close"], Some("finish")),
            ("available", &["go"], None),
        ];
        let name = format!("wide_chart_{n}");
        counted_runs(WIDE_CHART_TEST, &name, &ir, WIDE_CHART_HOOKS, runs)
    })
}

/// The run labelled `label` of `runs`.
fn run_of<'r>(runs: &'r [Counted], label: &str) -> &'r Counted {
    runs.iter()
        .find(|r| r.label == label)
        .unwrap_or_else(|| panic!("no run {label}"))
}

/// Print the counts of `what`, each with its size, at the two numbers of
/// regions `regions`.
fn print_counts(what: &str, regions: [usize; 2], small: (u64, u64), large: (u64, u64)) {
    println!(
        "{what}: {} for {} at {} regions, {} for {} at {}",
        small.0, small.1, regions[0], large.0, large.1, regions[1]
    );
}

/// Assert that each count lies in `[size, 4 x size]` at both sizes, and
/// that the larger chart, three times the smaller, costs less than four
/// times as much.
fn assert_linear(what: &str, small: (u64, u64), large: (u64, u64)) {
    for (count, size) in [small, large] {
        assert!(count >= size, "{what}: {count} steps for {size}");
        assert!(count <= 4 * size, "{what}: {count} steps for {size}");
    }
    assert!(
        large.0 < 4 * small.0,
        "{what}: {} then {}",
        small.0,
        large.0
    );
}

/// The module of the wide chart at 3,000 regions, 18,002 states, compiled as a
/// library on rustc's default stack: no function of the module holds a part
/// that grows with the chart in a form whose lowering recurses once per arm,
/// as a `match` on `&str` does.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_module_of_eighteen_thousand_states_compiles_on_the_default_stack() {
    let ir = wide_with_histories_and_finals(3_000);
    assert_eq!(ir.states.len(), 18_002);
    let dir = work_dir(STACK_TEST, "wide_chart_3000");
    let module = write_into(&dir, "chart.rs", &gen_source("wide_chart_3000", &ir));
    let started = std::time::Instant::now();
    let built = output_within_for(
        rustc()
            .env_remove("RUST_MIN_STACK")
            .args(["--edition=2024", "--crate-type=lib", "--out-dir"])
            .arg(&dir)
            .arg(&module),
        "wide_chart_3000: rustc",
        COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let took = started.elapsed();
    assert!(
        built.status.success(),
        "the module of 18,002 states does not compile, rustc ran for {took:?}: {}\n{}",
        built.status,
        String::from_utf8_lossy(&built.stderr)
    );
    println!("a module of 18,002 states compiled in {took:?}");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_wide_chart_stays_within_its_budget_at_every_step() {
    // The exit sets read the active states below each domain, each history
    // child of a region records the active states below its region, and
    // the final-state tests of a microstep read each region once as final
    // and stop at the first that is not, whichever regions were final
    // before it, where a pass over the whole configuration per transition
    // or per history child, or a walk over the final regions in each test,
    // would be quadratic.
    let at = |slot: usize, label: &str| {
        let regions = WIDE_CHART_REGIONS[slot];
        let run = run_of(wide_chart_runs(regions), label);
        let n = regions as u64;
        let expected = match label {
            "go" => (n, n),
            "finish" => (n, n),
            "leave" => (2 * n + 1, 1),
            _ => (n / 2, n / 2),
        };
        assert_eq!((run.exited, run.entered), expected, "{label} at {n}");
        let size = match label {
            "go" | "leave" => run.exited,
            "finish" => run.exited + run.entered,
            _ => n + run.exited + run.entered,
        };
        (run.work[0], size)
    };
    let counts = ["go", "finish", "leave", "late"].map(|label| (label, at(0, label), at(1, label)));
    for (label, small, large) in counts {
        print_counts(label, WIDE_CHART_REGIONS, small, large);
    }
    for (label, small, large) in counts {
        assert_linear(label, small, large);
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_long_region_short_of_its_final_state_is_read_once_per_test() {
    // Each region reaching its final state asks whether `p` is final, and
    // each test stops at `z`, the last region, which is not. Whether `z` is
    // final is read from its active child, not from a pass over its
    // children, so the tests of the microstep stay linear where a pass over
    // the n children of `z` in each would be quadratic.
    let [small, large] = [1_000_u64, 3_000].map(|n| {
        let ir = wide_beside_a_long_region(n as usize);
        let name = format!("long_region_{n}");
        let runs = counted_runs(
            LONG_REGION_TEST,
            &name,
            &ir,
            &["note_exit_step"],
            &[("finish", &[], Some("finish"))],
        );
        let run = run_of(&runs, "finish");
        assert_eq!((run.exited, run.entered), (n, n));
        (run.work[0], run.exited + run.entered)
    });
    print_counts("finish", [1_000, 3_000], small, large);
    assert_linear("finish", small, large);
}

/// A compound state `s1` with a deep history `h` and two chains of `d - 1`
/// compound states below it, `l2` to `l{d}` and `r2` to `r{d}`, ending in the
/// atomic `lx` and `rx`, beside a top-level `o`. After `right`, `out`, `back`
/// and `left`, `h` records `rx` while `lx` is active, so `go`, from `lx` to
/// `h`, finds its domain by a walk from `l{d}` up to `s1` that asks at each
/// state whether `rx`, at the depth of the chart in the other chain, lies
/// below it.
fn two_chains_below_a_history(d: usize) -> ResolvedChart {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1"><state id="s1" initial="l2"><history id="h" type="deep"><transition target="l2"/></history>"#,
    );
    for (side, rows) in [
        (
            'l',
            r#"<transition event="right" target="rx"/><transition event="go" target="h"/>"#,
        ),
        (
            'r',
            r#"<transition event="left" target="lx"/><transition event="out" target="o"/>"#,
        ),
    ] {
        for i in 2..=d {
            let next = if i == d {
                format!("{side}x")
            } else {
                format!("{side}{}", i + 1)
            };
            xml.push_str(&format!(r#"<state id="{side}{i}" initial="{next}">"#));
        }
        xml.push_str(&format!(r#"<state id="{side}x">{rows}</state>"#));
        xml.push_str(&"</state>".repeat(d - 1));
    }
    xml.push_str(r#"</state><state id="o"><transition event="back" target="h"/></state></scxml>"#);
    from_xml("two_chains", &xml)
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_domain_walk_stays_linear_in_the_depth_of_the_chart() {
    // The walk from `l{d}` up to `s1` steps over `d` states, and asks at each
    // whether it holds `rx` by comparing positions with the end of its
    // subtree, where a walk up the parents of `rx` at each would be
    // quadratic in the depth.
    let [small, large] = [16_u64, 48].map(|d| {
        let ir = two_chains_below_a_history(d as usize);
        let name = format!("two_chains_{d}");
        let runs = counted_runs(
            DOMAIN_WALK_TEST,
            &name,
            &ir,
            &["note_domain_step"],
            &[("go", &["right", "out", "back", "left"], Some("go"))],
        );
        let run = run_of(&runs, "go");
        assert_eq!((run.exited, run.entered), (d, d), "go at depth {d}");
        (run.work[0], d)
    });
    println!("go: {} steps at depth 16, {} at depth 48", small.0, large.0);
    assert_linear("go", small, large);
}

/// A compound state `p` with a deep history `h` and a compound `c` of `n`
/// atomic children, entered at the last, beside a top-level `out`, which
/// `leave` goes to from `p`.
fn one_wide_level(n: usize) -> ResolvedChart {
    let mut xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><state id="p" initial="c"><history id="h" type="deep"/><state id="c" initial="a{}">"#,
        n - 1
    );
    for i in 0..n {
        xml.push_str(&format!(r#"<state id="a{i}"/>"#));
    }
    xml.push_str(
        r#"</state><transition event="leave" target="out"/></state><state id="out"/></scxml>"#,
    );
    from_xml("one_wide_level", &xml)
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_deep_record_reads_its_active_states_without_their_children() {
    // The record of `h` keeps the one active leaf below `p`: it reads `c`
    // and the leaf, and tells that `c` is not a leaf from the active state
    // after it, where a probe of the children of `c` in the active set
    // would read each of them.
    let [small, large] = [1_000_u64, 3_000].map(|n| {
        let ir = one_wide_level(n as usize);
        let name = format!("one_wide_level_{n}");
        let runs = counted_runs(
            DEEP_RECORD_TEST,
            &name,
            &ir,
            &["note_exit_step"],
            &[("leave", &[], Some("leave"))],
        );
        let run = run_of(&runs, "leave");
        assert_eq!((run.exited, run.entered), (3, 1), "leave at {n}");
        run.work[0]
    });
    println!("leave: {small} at 1,000 children, {large} at 3,000");
    assert!(small <= 16, "{small} steps at 1,000 children");
    assert_eq!(
        small, large,
        "{large} at 3,000 children against {small} at 1,000"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_done_event_no_row_takes_reads_no_row() {
    // `finish` takes each region's row to its final state, one row read
    // for each, and queues the done event of each region and then that of
    // `p`. No row takes a region's done event, and no row is eventless, so
    // those selections read no row, where a pass over the rows of every
    // active state for each event would be quadratic.
    let [small, large] = WIDE_CHART_REGIONS.map(|n| {
        let run = run_of(wide_chart_runs(n), "finish");
        (run.work[2], n as u64)
    });
    print_counts("finish rows", WIDE_CHART_REGIONS, small, large);
    assert_linear("finish rows", small, large);
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_available_call_stays_within_its_budget() {
    // Each row `available` lists after `go` is asked at most once, and its
    // verdict is found again among those asked by reading one slot of a
    // table indexed by row. The hook counts each verdict the lookup reads,
    // so a pass over every verdict asked before it, quadratic in the rows of
    // the configuration's leaves, counts each verdict it compares. The first
    // region's state holds a row on an event of its own for each region:
    // none covers another, and a shadow test of each row against every
    // earlier row of its state that holds would be quadratic in them.
    let [small, large] = WIDE_CHART_REGIONS.map(|n| {
        let run = run_of(wide_chart_runs(n), "available");
        (run.work[1], run.exited)
    });
    print_counts("available", WIDE_CHART_REGIONS, small, large);
    assert_linear("available", small, large);
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_available_call_on_rows_that_share_a_first_name_stays_within_its_budget() {
    // Each row of `s` is `a.b x{j}`, whose names in canonical order start
    // with `a.b`: every one holds and is kept under `a.b`, and none covers
    // another, since no earlier row takes `x{j}`.
    // The shadow test reads the rows kept under the names that take the
    // row's rarest name, none here, where a test against every row kept
    // under its first name would be quadratic.
    let [small, large] = [500_u64, 1_500].map(|n| {
        let mut xml = String::from(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s"><state id="s">"#,
        );
        for j in 0..n {
            xml.push_str(&format!(r#"<transition event="a.b x{j}" target="s"/>"#));
        }
        xml.push_str("</state></scxml>");
        let ir = from_xml("shared_first_name", &xml);
        let name = format!("shared_first_name_{n}");
        let runs = counted_runs(
            SHARED_FIRST_NAME_TEST,
            &name,
            &ir,
            &["note_available_step"],
            &[("available", &[], None)],
        );
        let run = run_of(&runs, "available");
        assert_eq!(run.exited, n, "every row is listed");
        (run.work[0], n)
    });
    print_counts("available", [500, 1_500], small, large);
    assert_linear("available", small, large);
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_shadow_tests_of_both_engines_agree_on_every_three_rows_of_a_state() {
    // Each region of `p` is one state of three targetless rows, each with
    // an event attribute of `LISTS`, one region for each ordered choice of
    // three: every way the names of one row take those of another, a part
    // before a `.`, the whole name, a name that only starts alike, several
    // names and `*`, is met in both engines.
    const LISTS: [&str; 9] = ["a", "a.b", "a.b.c", "a.c", "ab", "b", "a b", "a.b c", "*"];
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><parallel id="p">"#,
    );
    let mut k = 0;
    for x in LISTS {
        for y in LISTS {
            for z in LISTS {
                xml.push_str(&format!(
                    r#"<state id="r{k}"><transition event="{x}"/><transition event="{y}"/><transition event="{z}"/></state>"#
                ));
                k += 1;
            }
        }
    }
    xml.push_str("</parallel></scxml>");
    let ir = from_xml("three_rows", &xml);
    let lines = agreed(
        THREE_ROWS_TEST,
        "three_rows",
        &ir,
        "GUARDS hold\nRUN 0\nAVAIL\n",
    );
    let rows: Vec<&str> = lines
        .iter()
        .filter_map(|l| l.strip_prefix("AVAIL "))
        .flat_map(|l| l.split(';'))
        .collect();
    let shadowed = rows.iter().filter(|r| r.ends_with(":shadowed")).count();
    let holds = rows.iter().filter(|r| r.ends_with(":holds")).count();
    println!(
        "three rows: {} rows, {holds} hold, {shadowed} shadowed",
        rows.len()
    );
    assert_eq!(rows.len(), 3 * k, "every row of every region");
    assert_eq!(holds + shadowed, rows.len());
    assert!(
        holds > 0 && shadowed > 0,
        "{holds} hold, {shadowed} shadowed"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn selection_reads_only_active_atomic_and_final_states_in_both_engines() {
    // A compound state whose initial names a history state, and history
    // states without a default: no history state is ever active, and no
    // compound state selects.
    for (name, xml) in [
        ("initial_history", INITIAL_HISTORY),
        ("bare_history", BARE_HISTORY),
    ] {
        let ir = from_xml(name, xml);
        let n = charts()
            .iter()
            .position(|(c, _)| c == name)
            .expect("a chart of the differential");
        let lines = agreed(LEAVES_TEST, name, &ir, &script_for(&ir, seed_of(n)));
        assert!(
            lines.iter().filter(|l| l.starts_with("OK ")).count() > 100,
            "{name}"
        );
    }
}

// ── Restore and the typed view ───────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_configuration_rebuilt_from_its_ids_continues_as_the_uninterrupted_run() {
    let mut rebuilt = 0;
    for name in ["parallel_checks", "history_modes"] {
        let ir = examples::resolved(name);
        let n = charts()
            .iter()
            .position(|(c, _)| c == name)
            .expect("an example");
        let plain = events_for(&ir, seed_of(n));
        // After every third step, the configuration exported as its ids and
        // rebuilt from them.
        let with_rebuilds: String = plain
            .lines()
            .enumerate()
            .map(|(k, l)| {
                if k % 3 == 2 && !l.starts_with("RUN ") {
                    format!("{l}\nREBUILD\n")
                } else {
                    format!("{l}\n")
                }
            })
            .collect();
        let uninterrupted = agreed(REBUILD_TEST, name, &ir, &plain);
        let lines = agreed(
            REBUILD_TEST,
            &format!("{name}_rebuilt"),
            &ir,
            &with_rebuilds,
        );
        rebuilt += lines.iter().filter(|l| *l == "REBUILD").count();
        let continued: Vec<String> = lines.into_iter().filter(|l| l != "REBUILD").collect();
        assert_eq!(continued, uninterrupted, "{name}");
    }
    assert!(rebuilt > 100, "{rebuilt} rebuilt");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn every_reached_configuration_converts_to_the_typed_view_and_back() {
    let mut converted = 0;
    for (n, (name, ir)) in charts().into_iter().enumerate() {
        // A chart of thousands of states, a prefix of its script.
        let lines = if ir.states.len() > 1_000 {
            300
        } else {
            usize::MAX
        };
        let script: String = events_for(&ir, seed_of(n))
            .lines()
            .take(lines)
            .map(|l| format!("{l}\nTYPED\n"))
            .collect();
        let lines = agreed(TYPED_TEST, &name, &ir, &script);
        converted += lines.iter().filter(|l| *l == "TYPED true").count();
    }
    assert!(converted > 10_000, "{converted} converted");
}

// ── Coverage of the differential ─────────────────────────────────────────────

/// A chart for the mutations: `x` enters `p` by `back` and its history
/// state `h`, whose default names `b`, by `hist`; `a` has two rows on `go`,
/// the first to `b`, and a guarded row on `check`; `p` and `a` run entry
/// actions.
const MUTATED: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="mutated" initial="x">
  <state id="p" initial="a">
    <onentry><log label="p in"/></onentry>
    <history id="h"><transition target="b"/></history>
    <state id="a">
      <onentry><log label="a in"/></onentry>
      <transition event="go" target="b"/>
      <transition event="go" target="c"/>
      <transition event="check" cond="ready" target="c"/>
    </state>
    <state id="b"><transition event="out" target="x"/></state>
    <state id="c"><transition event="out" target="x"/></state>
  </state>
  <state id="x">
    <transition event="back" target="p"/>
    <transition event="hist" target="h"/>
  </state>
</scxml>"#;

/// `source` with `from` replaced by `to` in the item that begins at the
/// first line holding `item`.
fn mutate(source: &str, item: &str, from: &str, to: &str) -> String {
    let at = source.find(item).unwrap_or_else(|| panic!("no {item}"));
    let (head, tail) = source.split_at(at);
    assert!(tail.contains(from), "{item} holds no {from}");
    format!("{head}{}", tail.replacen(from, to, 1))
}

/// The items of the constant `name` of `source`, a list of positions, and
/// the text from its `&[` to its `];`.
fn constant_of<'s>(source: &'s str, name: &str) -> (Vec<usize>, &'s str) {
    let head = format!("const {name}: &[usize] = ");
    let at = source.find(&head).unwrap_or_else(|| panic!("no {name}")) + head.len();
    let len = source[at..]
        .find("];")
        .unwrap_or_else(|| panic!("{name} ends"))
        + 2;
    let text = &source[at..at + len];
    let items = text
        .trim_start_matches("&[")
        .trim_end_matches("];")
        .split(',')
        .map(str::trim)
        .filter(|i| !i.is_empty())
        .map(|i| i.parse().unwrap_or_else(|_| panic!("{name}: {i}")))
        .collect();
    (items, text)
}

/// `source` with the list of index `at` of the generated table `name` (its
/// lists one after another in `name`, where each starts in `{name}_AT`)
/// made empty, the lists after it moved down.
fn drop_list(source: &str, name: &str, at: usize) -> String {
    let (lists, lists_text) = constant_of(source, name);
    let at_name = format!("{name}_AT");
    let (starts, starts_text) = constant_of(source, &at_name);
    let (from, to) = (starts[at], starts[at + 1]);
    assert!(from < to, "{name}: the list of {at} is empty already");
    let mut kept = lists.clone();
    kept.drain(from..to);
    let moved: Vec<usize> = starts
        .iter()
        .map(|&s| if s > from { s - (to - from) } else { s })
        .collect();
    let written = |items: &[usize]| {
        let items: Vec<String> = items.iter().map(usize::to_string).collect();
        format!("&[{}];", items.join(", "))
    };
    let source = mutate(
        source,
        &format!("const {name}: &[usize]"),
        lists_text,
        &written(&kept),
    );
    mutate(
        &source,
        &format!("const {at_name}: &[usize]"),
        starts_text,
        &written(&moved),
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_differential_notices_each_listed_mutation() {
    let ir = from_xml("mutated", MUTATED);
    let at = |id: &str| ir.state_id(id).expect("a state").index();
    let (p, h, a, b) = (at("p"), at("h"), at("a"), at("b"));
    let a_in = log_action(&ir, "a in");
    let script = script_for(&ir, 0x5eed_0001);
    let (expected, _) = interpreter_lines(&ir, &script);
    let source = gen_source("mutated", &ir);
    assert_eq!(
        run_source(MUTATION_TEST, "mutated", &source, &script),
        expected
    );
    let mutations = [
        ("a dropped entry action", {
            let (entry, _) = constant_of(&source, "ON_ENTRY");
            assert!(entry.contains(&a_in), "{entry:?}");
            drop_list(&source, "ON_ENTRY", a)
        }),
        (
            "swapped rows",
            mutate(
                &source,
                "const LEAF_ROWS: &[usize]",
                "&[0, 1, 2,",
                "&[1, 0, 2,",
            ),
        ),
        (
            "a changed domain",
            mutate(
                &source,
                "const ROWS: &[Row]",
                &format!("domain: {p},"),
                "domain: ROOT,",
            ),
        ),
        ("a dropped history default", {
            let (targets, _) = constant_of(&source, "HISTORY_TARGETS");
            assert_eq!(targets, [b]);
            mutate(
                &source,
                "const HISTORY_DEFAULTS: &[usize]",
                &format!("&[{h}];"),
                "&[];",
            )
        }),
        (
            "a wrong configuration handed to guards",
            mutate(
                &source,
                "fn ask<G: Guards>(",
                "        event,\n        config,\n",
                "        event,\n        config: &Config {\n            active: BTreeSet::new(),\n            \
                 history: config.history.clone(),\n        },\n",
            ),
        ),
    ];
    for (n, (what, mutated)) in mutations.iter().enumerate() {
        assert_ne!(*mutated, source, "{what}: the mutation did not apply");
        let actual = run_source(MUTATION_TEST, &format!("mutated_{n}"), mutated, &script);
        assert_ne!(actual, expected, "{what} went unnoticed");
    }
    // Delays, content and the domain of a row into a history state, each
    // on a chart that holds it.
    let chart_of = |name: &str| {
        let (_, initial, body) = HISTORY_DOMAIN
            .into_iter()
            .chain(DELAYS_AND_CONTENT)
            .find(|(n, _, _)| *n == name)
            .expect("a chart of the harness");
        lowered(name, initial, body)
    };
    type Mutation = Box<dyn Fn(&ResolvedChart, &str) -> String>;
    let cases: Vec<(&str, &str, &str, Mutation)> = vec![
        (
            "an eventless delayed row taken at once",
            "waiting",
            "RUN 0\nTIMERS\n",
            Box::new(|ir, source| {
                // The selection reads `w` for eventless rows only when the
                // states with an eventless row that does not wait list it.
                let w = ir.state_id("w").expect("w").index();
                let source = mutate(
                    source,
                    "        event_name: Option<&str>,\n    ) -> Result<(Vec<Cand>, bool)",
                    "None => row.events.is_empty() && !row.any && !waits(id),",
                    "None => row.events.is_empty() && !row.any,",
                );
                mutate(
                    &source,
                    "const EVENTLESS_TAKERS:",
                    "&[];",
                    &format!("&[{w}];"),
                )
            }),
        ),
        (
            "a nested raise not marked",
            "raise_in_if",
            "RUN 0\nstart\n",
            Box::new(|ir, source| {
                let s = ir.state_id("s").expect("s").index();
                let marked = ir.states[s].on_entry_ids[0].index();
                mutate(source, "const MARKED:", &format!("&[{marked}];"), "&[];")
            }),
        ),
        (
            "history content after every entry",
            "history_content",
            "RUN 0\ngo\n",
            Box::new(|_, source| {
                mutate(
                    source,
                    "    fn enter_states(&mut self, mut enter: Enter)",
                    "if let Some(p) = parent(h) {",
                    "if let Some(p) = enter.set.last().copied() {",
                )
            }),
        ),
        (
            "initial content dropped",
            "initial_content",
            "RUN 0\ngo\n",
            Box::new(|ir, source| {
                let p = ir.state_id("p").expect("p").index();
                let init = ir.states[p].initial_action_ids[0].index();
                let (content, _) = constant_of(source, "INITIAL_CONTENT");
                assert!(content.contains(&init), "{content:?}");
                drop_list(source, "INITIAL_CONTENT", p)
            }),
        ),
        (
            "the domain kept at the written one",
            "restored_below",
            "RUN 0\nto_y\nout\nback_x\ne\n",
            Box::new(|ir, source| {
                let h = ir.state_id("h").expect("h").index();
                let e = ir
                    .transitions
                    .iter()
                    .position(|t| t.descriptors.iter().any(|d| d.name() == Some("e")))
                    .expect("the row on e");
                let (targets, _) = constant_of(source, "THROUGH");
                assert!(targets.contains(&h), "{targets:?}");
                drop_list(source, "THROUGH", e)
            }),
        ),
    ];
    for (what, name, script, mutation) in cases {
        let ir = chart_of(name);
        let (expected, _) = interpreter_lines(&ir, script);
        let source = gen_source(name, &ir);
        assert_eq!(
            run_source(MUTATION_TEST, name, &source, script),
            expected,
            "{name}: the module before the mutation"
        );
        let mutated = mutation(&ir, &source);
        assert_ne!(mutated, source, "{what}: the mutation did not apply");
        let actual = run_source(MUTATION_TEST, &format!("{name}_mutated"), &mutated, script);
        assert_ne!(actual, expected, "{what} went unnoticed");
    }
    // A row whose targets the engine does not compare, so that it completes
    // a step the interpreter refuses.
    let ir = lowered("above_region", "P", ABOVE_REGION);
    let (expected, _) = interpreter_lines(&ir, "RUN 0\ne\n");
    let source = gen_source("above_region", &ir);
    let unread = drop_list(&source, "OVERLAPPING", 0);
    assert_ne!(unread, source, "targets not compared: not applied");
    let actual = run_source(MUTATION_TEST, "above_region_mutated", &unread, "RUN 0\ne\n");
    assert_ne!(actual, expected, "targets not compared went unnoticed");
    // The contents of history defaults run in the order the entry took the
    // defaults, not in the document order of the history states.
    let ir = chart("chained_defaults", "out", CHAINED_DEFAULTS);
    let (expected, _) = interpreter_lines(&ir, "RUN 0\ngo\n");
    let source = gen_source("chained_defaults", &ir);
    let item = "    fn enter_states(&mut self, mut enter: Enter)";
    let unsorted = mutate(
        &source,
        item,
        "enter.defaults.sort_by_key(|&(h, _)| h);",
        "",
    );
    let mutated = mutate(&unsorted, item, "mut enter: Enter", "enter: Enter");
    assert_ne!(
        mutated, source,
        "unsorted defaults: the mutation did not apply"
    );
    let actual = run_source(
        MUTATION_TEST,
        "chained_defaults_mutated",
        &mutated,
        "RUN 0\ngo\n",
    );
    assert_ne!(actual, expected, "unsorted defaults went unnoticed");
}

/// The drawn charts of the differential: the first that resolve, from a
/// fixed seed.
const DRAWN: usize = 50;

fn drawn_charts() -> Vec<(u64, ResolvedChart)> {
    let mut drawn = Vec::new();
    let mut seed = 0x9e00_0000_u64;
    while drawn.len() < DRAWN {
        seed += 1;
        if let Some(ir) = generated_chart(seed) {
            drawn.push((seed, ir));
        }
        assert!(
            seed < 0x9e00_0000 + 10 * DRAWN as u64,
            "too few charts resolve"
        );
    }
    drawn
}

/// The script of the drawn chart of `seed`, step by step and then microstep
/// by microstep: a bound of 50 microsteps keeps each refused step of a chart
/// that cycles short on both sides.
fn drawn_script(ir: &ResolvedChart, seed: u64) -> String {
    format!(
        "LIMITS 50 10000 1000\n{}{}",
        script_for(ir, seed),
        micro_script_for(ir, seed)
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_code_agrees_with_the_interpreter_on_generated_charts() {
    const N: usize = DRAWN;
    let drawn = drawn_charts();
    let dir = work_dir(GENERATED_TEST, "drawn");
    let mut has = None;
    for (n, (seed, ir)) in drawn.iter().enumerate() {
        let source = gen_source(&format!("generated_{seed}"), ir);
        has.get_or_insert(Has::of(&source));
        write_into(&dir, &format!("c{n}.rs"), &source);
    }
    let has = has.expect("a drawn chart");
    let driver = write_into(&dir, "driver.rs", &multi_driver_source(N, has));
    let exe = dir.join(format!("driver{}", std::env::consts::EXE_SUFFIX));
    let started = std::time::Instant::now();
    let built = output_within_for(
        rustc()
            .args(["--edition=2024", "-D", "warnings", "-o"])
            .arg(&exe)
            .arg(&driver),
        "the generated charts: rustc of the driver",
        std::time::Duration::from_secs(300),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "the driver of the generated charts does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    println!(
        "{N} generated modules built by one rustc in {:?}",
        started.elapsed()
    );
    let (mut steps, mut moved, mut parallel, mut recorded) = (0, 0, 0, 0);
    for (n, (seed, ir)) in drawn.iter().enumerate() {
        let script = drawn_script(ir, *seed);
        let (expected, counts) = interpreter_lines(ir, &script);
        let path = write_into(&dir, &format!("script{n}.txt"), &script);
        let run = output_within(
            std::process::Command::new(&exe)
                .arg(n.to_string())
                .arg(&path),
            &format!("generated_{seed}: the driver"),
        )
        .unwrap_or_else(|e| panic!("{e}"));
        let actual: Vec<String> = String::from_utf8(run.stdout)
            .expect("utf-8")
            .lines()
            .map(String::from)
            .collect();
        assert_eq!(actual.len(), expected.len(), "generated_{seed}: line count");
        if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
            panic!(
                "generated_{seed}: first difference at output line {at}\n  interpreter: {}\n  generated:   {}",
                expected[at], actual[at]
            );
        }
        steps += counts.steps;
        moved += counts.moved;
        parallel += usize::from(
            ir.states
                .iter()
                .any(|s| s.kind == scxml::StateKind::Parallel),
        );
        recorded += usize::from(expected.iter().any(|l| !l.contains(" history= ")));
    }
    println!(
        "generated charts: {N} charts, {steps} steps, {moved} moved, {parallel} with a parallel state, \
         {recorded} with a history record"
    );
    assert!(
        moved > 0 && parallel > 0 && recorded > 0,
        "{moved} {parallel} {recorded}"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_constants_and_accessors_agree_with_the_ir() {
    for (name, ir) in charts() {
        let source = gen_source(&name, &ir);
        // The entry and exit constants, each with the state its doc names.
        let lines: Vec<&str> = source.lines().collect();
        let mut constants = Vec::new();
        for (n, line) in lines.iter().enumerate() {
            let Some(rest) = line.strip_prefix("pub const ") else {
                continue;
            };
            let Some((constant, _)) = rest.split_once(':') else {
                continue;
            };
            let entry = constant.starts_with("ENTRY_");
            if !entry && !constant.starts_with("EXIT_") {
                continue;
            }
            let state = lines[n - 2]
                .split('`')
                .nth(1)
                .expect("the doc names the state")
                .to_string();
            constants.push((constant.to_string(), entry, state));
        }
        let mut main = String::from(
            "fn main() {\n    println!(\"{}\", ACTION_COUNT);\n    \
            println!(\"{}\", FINGERPRINT);\n    println!(\"{}\", FINGERPRINT_VERSION);\n    \
            for i in 0..=ACTION_COUNT {\n        println!(\"{}\", action_name(i).is_some());\n    }\n    \
            for s in State::ALL {\n        println!(\"{}\", s.id());\n    }\n    \
            for e in Event::ALL {\n        println!(\"{}\", e.name());\n    }\n    \
            for g in Guard::ALL {\n        println!(\"{}\", g.text());\n    }\n    \
            for t in Transition::ALL {\n        println!(\"{} {:?}\", t.source_id(), quorum_of(*t));\n    }\n",
        );
        for (constant, _, _) in &constants {
            main.push_str(&format!("    println!(\"{{:?}}\", {constant});\n"));
        }
        main.push_str("}\n");
        let mut expected = vec![
            ir.actions.len().to_string(),
            ir.fingerprint().to_string(),
            scxml::resolve::FINGERPRINT_VERSION.to_string(),
        ];
        expected.extend((0..=ir.actions.len()).map(|i| (i < ir.actions.len()).to_string()));
        expected.extend(
            ir.states
                .iter()
                .filter(|s| matches!(s.kind, scxml::StateKind::Atomic | scxml::StateKind::Final))
                .map(|s| s.id.to_string()),
        );
        expected.extend(ir.events.iter().map(ToString::to_string));
        expected.extend(
            ir.internal_events
                .iter()
                .filter(|e| !ir.events.contains(e))
                .map(ToString::to_string),
        );
        expected.extend(ir.guards.iter().map(ToString::to_string));
        expected.extend(
            ir.transitions
                .iter()
                .map(|t| format!("{} {:?}", ir.states[t.source.index()].id, t.quorum)),
        );
        for (_, entry, state) in &constants {
            let s = ir
                .state(ir.state_id(state).expect("a state"))
                .expect("a state");
            let ids: Vec<usize> = if *entry {
                &s.on_entry_ids
            } else {
                &s.on_exit_ids
            }
            .iter()
            .map(|a| a.index())
            .collect();
            expected.push(format!("{ids:?}"));
        }
        let dir = work_dir(CONSTANTS_TEST, &name);
        write_into(&dir, "chart.rs", &source);
        let program = write_into(
            &dir,
            "main.rs",
            &format!("#![deny(warnings)]\nmod chart;\nuse chart::*;\n\n{main}"),
        );
        let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
        let built = output_within_for(
            rustc()
                .args(["--edition=2024", "-o"])
                .arg(&exe)
                .arg(&program),
            &format!("{name}: rustc of the program"),
            harness::COMPILE_DEADLINE,
        )
        .unwrap_or_else(|e| panic!("{e}"));
        assert!(
            built.status.success(),
            "{name}: the program does not build:\n{}",
            String::from_utf8_lossy(&built.stderr)
        );
        let run = output_within(
            &mut std::process::Command::new(&exe),
            &format!("{name}: the program"),
        )
        .unwrap_or_else(|e| panic!("{e}"));
        let printed: Vec<String> = String::from_utf8(run.stdout)
            .expect("utf-8")
            .lines()
            .map(String::from)
            .collect();
        assert_eq!(printed, expected, "{name}");
    }
}

// ── The domain of a transition into a history state ──────────────────────────
//
// Each chart is one of the interpreter's own history-domain tests, the
// expected line what that test asserts: the configuration and the ordered
// actions of the step.

/// The chart of `body` under an `<scxml>` root whose initial is `initial`.
fn chart(name: &str, initial: &str, body: &str) -> ResolvedChart {
    from_xml(
        name,
        &format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
        ),
    )
}

/// `C` holds the deep history `h` and `m`, whose `x` goes to `h` on `e`;
/// the effective target `y` lies below `m`. `history_default` is the history
/// state's content.
fn restored_below(name: &str, history_default: &str) -> ResolvedChart {
    chart(
        name,
        "C",
        &format!(
            r#"<state id="C" initial="m">
                 <onentry><log label="C in"/></onentry>
                 <history id="h" type="deep">{history_default}</history>
                 <state id="m" initial="x">
                   <onentry><log label="m in"/></onentry>
                   <onexit><log label="m out"/></onexit>
                   <state id="x">
                     <onexit><log label="x out"/></onexit>
                     <transition event="e" target="h"/>
                     <transition event="to_y" target="y"/>
                   </state>
                   <state id="y"><onentry><log label="y in"/></onentry></state>
                 </state>
                 <transition event="out" target="z"/>
               </state>
               <state id="z"><transition event="back_x" target="x"/></state>"#
        ),
    )
}

/// The line both engines print for a step that leaves `active` and
/// `history` and runs `actions`, each `(phase, log label, state)`.
fn expect_line(
    ir: &ResolvedChart,
    active: &str,
    history: &str,
    actions: &[(&str, &str, &str)],
) -> String {
    let actions: Vec<String> = actions
        .iter()
        .map(|(phase, label, state)| format!("{phase}:{}:{state}", log_action(ir, label)))
        .collect();
    format!(
        "OK active={active} history={history} actions={}",
        actions.join(";")
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_exits_and_enters_only_below_the_restored_states_domain() {
    let ir = restored_below("restored_below", "");
    let lines = both_engines(
        RESTORED_BELOW_TEST,
        "restored_below",
        &ir,
        "RUN 0\nto_y\nout\nback_x\ne\n",
    );
    assert!(
        lines[3].starts_with("OK active=C,m,x history=h:y "),
        "{lines:?}"
    );
    // Appendix D, getTransitionDomain: the effective target `y` and the
    // source `x` give `m`, which is neither exited nor entered.
    let step = [("exit", "x out", "x"), ("entry", "y in", "y")];
    assert_eq!(lines[4], expect_line(&ir, "C,m,y", "h:y", &step));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_takes_the_domain_of_a_default_with_no_record() {
    let ir = restored_below("default_below", r#"<transition target="y"/>"#);
    let lines = both_engines(DEFAULT_BELOW_TEST, "default_below", &ir, "RUN 0\ne\n");
    // Appendix D, getEffectiveTargetStates: with no record, the targets of
    // the default, here `y`, so the domain is `m`.
    let step = [("exit", "x out", "x"), ("entry", "y in", "y")];
    assert_eq!(lines[1], expect_line(&ir, "C,m,y", "", &step));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_keeps_the_compound_source_of_an_internal_history_row() {
    let ir = chart(
        "internal_history_row",
        "Q",
        r#"<state id="Q" initial="S">
             <history id="h" type="deep"/>
             <state id="S" initial="s1">
               <onentry><log label="S in"/></onentry>
               <onexit><log label="S out"/></onexit>
               <transition event="e" type="internal" target="h"/>
               <state id="s1"><transition event="to_s2" target="s2"/></state>
               <state id="s2"/>
             </state>
             <transition event="out" target="z"/>
           </state>
           <state id="z"><transition event="back" target="s1"/></state>"#,
    );
    let lines = both_engines(
        INTERNAL_HISTORY_TEST,
        "internal_history_row",
        &ir,
        "RUN 0\nto_s2\nout\nback\ne\n",
    );
    assert!(
        lines[3].starts_with("OK active=Q,S,s1 history=h:s2 "),
        "{lines:?}"
    );
    // An internal row whose effective targets all lie below its compound
    // source has the source as domain: `S` neither exits nor enters.
    assert_eq!(lines[4], "OK active=Q,S,s2 history=h:s2 actions=");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_leaves_the_sources_parent_active_below_a_default() {
    let ir = chart(
        "default_below_parent",
        "p",
        r#"<state id="p" initial="a">
             <history id="h"/>
             <state id="q">
               <onentry><log label="q in"/></onentry>
               <onexit><log label="q out"/></onexit>
               <state id="a"><transition event="to_b" target="b"/></state>
               <state id="b"><transition event="go" target="h"/></state>
             </state>
           </state>"#,
    );
    let lines = both_engines(
        BELOW_PARENT_TEST,
        "default_below_parent",
        &ir,
        "RUN 0\nto_b\ngo\n",
    );
    assert_eq!(lines[1], "OK active=p,q,b history= actions=");
    // Nothing recorded and no written default: the parent's default entry,
    // `a`; with the source `b` it gives `q`, which stays active.
    assert_eq!(lines[2], "OK active=p,q,a history= actions=");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_fires_a_history_row_in_one_region_beside_a_row_in_another() {
    let ir = chart(
        "history_beside_region",
        "C",
        r#"<state id="C">
             <history id="h" type="deep"><transition target="a1b"/></history>
             <parallel id="P">
               <state id="R1">
                 <state id="a1"><transition event="e" target="h"/></state>
                 <state id="a1b"/>
               </state>
               <state id="R2">
                 <state id="a2"><transition event="e" target="a2b"/></state>
                 <state id="a2b"/>
               </state>
             </parallel>
           </state>"#,
    );
    let lines = both_engines(TWO_REGIONS_TEST, "history_beside_region", &ir, "RUN 0\ne\n");
    assert_eq!(lines[0], "OK active=C,P,R1,a1,R2,a2 history= actions=");
    // The domains `R1` and `R2` do not nest, so both rows fire.
    assert_eq!(lines[1], "OK active=C,P,R1,a1b,R2,a2b history= actions=");
}

/// A parallel state of one region: `x` takes the region to its final state,
/// and both engines then take `done.state.r` and `done.state.p` in that
/// order.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_parallel_state_of_one_region_completes_when_its_region_is_final() {
    let ir = chart(
        "one_region",
        "p",
        r#"<parallel id="p">
             <state id="r" initial="a">
               <state id="a"><transition event="x" target="f"/></state>
               <final id="f"/>
             </state>
             <transition event="done.state.r"><log label="r done"/></transition>
             <transition event="done.state.p" target="after"><log label="p done"/></transition>
           </parallel>
           <state id="after"/>"#,
    );
    let lines = both_engines(ONE_REGION_TEST, "one_region", &ir, "RUN 0\nx\n");
    assert_eq!(lines[0], "OK active=p,r,a history= actions=");
    let step = [("transition", "r done", "p"), ("transition", "p done", "p")];
    assert_eq!(lines[1], expect_line(&ir, "after", "", &step));
}

/// `p` is a parallel state of one region `a`, beside its deep history
/// state `h`, whose default names `a`. Before any record, `e` in `a1`
/// targets `h`, and the domain lies above `p`: both engines exit `p`,
/// recording `a1`, and enter it again at `a1`.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_history_row_inside_a_parallel_state_of_one_region_exits_and_enters_it() {
    let ir = chart(
        "one_region_history",
        "p",
        r#"<parallel id="p">
             <onentry><log label="p in"/></onentry>
             <onexit><log label="p out"/></onexit>
             <history id="h" type="deep"><transition target="a"/></history>
             <state id="a" initial="a1">
               <state id="a1"><transition event="e" target="h"/></state>
               <state id="a2"/>
             </state>
           </parallel>"#,
    );
    let lines = both_engines(
        ONE_REGION_HISTORY_TEST,
        "one_region_history",
        &ir,
        "RUN 0\ne\n",
    );
    let entry = [("entry", "p in", "p")];
    assert_eq!(lines[0], expect_line(&ir, "p,a,a1", "", &entry));
    let step = [("exit", "p out", "p"), ("entry", "p in", "p")];
    assert_eq!(lines[1], expect_line(&ir, "p,a,a1", "h:a1", &step));
}

/// The chart of the Appendix D note, with an entry and an exit action on
/// every state below `P`, so that a state entered or exited outside the
/// domain shows.
fn appendix_d_chart(name: &str) -> ResolvedChart {
    let logs = |id: &str| {
        format!(
            r#"<onentry><log label="{id} in"/></onentry><onexit><log label="{id} out"/></onexit>"#
        )
    };
    chart(
        name,
        "s0",
        &format!(
            r#"<state id="s0"><transition event="go" target="a1"/></state>
               <state id="P">
                 <transition event="quit" target="end"/>
                 <history id="h" type="deep"><transition target="b1"/></history>
                 <parallel id="Q">{q}
                   <state id="R1" initial="a2">{r1}
                     <state id="a1">{a1}</state>
                     <state id="a2">{a2}</state>
                   </state>
                   <state id="R2">{r2}
                     <state id="b1">{b1}
                       <transition event="again" target="h"/>
                       <transition event="next" target="b2"/>
                     </state>
                     <state id="b2">{b2}</state>
                   </state>
                 </parallel>
               </state>
               <final id="end"/>"#,
            q = logs("Q"),
            r1 = logs("R1"),
            a1 = logs("a1"),
            a2 = logs("a2"),
            r2 = logs("R2"),
            b1 = logs("b1"),
            b2 = logs("b2"),
        ),
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_enters_no_state_outside_the_domain_of_the_appendix_d_chart() {
    let ir = appendix_d_chart("appendix_d");
    let lines = both_engines(APPENDIX_D_TEST, "appendix_d", &ir, "RUN 0\ngo\nagain\n");
    assert!(
        lines[1].starts_with("OK active=P,Q,R1,a1,R2,b1 history= "),
        "{lines:?}"
    );
    // The default's target `b1` and the source `b1` give `R2`: only `b1`
    // exits and enters; `R1` keeps `a1` and `Q` runs no action.
    let step = [("exit", "b1 out", "b1"), ("entry", "b1 in", "b1")];
    assert_eq!(lines[2], expect_line(&ir, "P,Q,R1,a1,R2,b1", "", &step));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_enters_no_state_outside_the_domain_with_a_record() {
    let ir = appendix_d_chart("appendix_d_record");
    // After `next`, the record of `a1` and `b2` that an exit of `P` would
    // write, set by the caller, and the row back into `h` from `b1`: the
    // record spans both regions, so the domain is `P`, below which the
    // microstep exits and enters; `P` is not exited, so the entry restores
    // the record as written. A record of `b2` alone is one no run leaves,
    // and `SET` refuses it.
    let lines = both_engines(
        APPENDIX_D_RECORD_TEST,
        "appendix_d_record",
        &ir,
        "RUN 0\ngo\nnext\nSET P,Q,R1,a1,R2,b1 h:b2\nSET P,Q,R1,a1,R2,b1 h:a1,b2\nagain\n",
    );
    assert!(
        lines[2].starts_with("OK active=P,Q,R1,a1,R2,b2 history= "),
        "{lines:?}"
    );
    assert_eq!(lines[3], "SET refused");
    assert_eq!(lines[4], "SET");
    let step = [
        ("exit", "b1 out", "b1"),
        ("exit", "R2 out", "R2"),
        ("exit", "a1 out", "a1"),
        ("exit", "R1 out", "R1"),
        ("exit", "Q out", "Q"),
        ("entry", "Q in", "Q"),
        ("entry", "R1 in", "R1"),
        ("entry", "a1 in", "a1"),
        ("entry", "R2 in", "R2"),
        ("entry", "b2 in", "b2"),
    ];
    assert_eq!(
        lines[5],
        expect_line(&ir, "P,Q,R1,a1,R2,b2", "h:a1,b2", &step)
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_engine_keeps_the_upper_domain_when_the_restored_states_lie_beside_the_source() {
    let ir = chart(
        "restored_beside",
        "C",
        r#"<state id="C">
             <onentry><log label="C in"/></onentry>
             <onexit><log label="C out"/></onexit>
             <history id="h"/>
             <state id="a">
               <onentry><log label="a in"/></onentry>
               <onexit><log label="a out"/></onexit>
               <transition event="go" target="h"/>
               <transition event="to_b" target="b"/>
             </state>
             <state id="b">
               <onentry><log label="b in"/></onentry>
               <onexit><log label="b out"/></onexit>
             </state>
             <transition event="out" target="z"/>
           </state>
           <state id="z"><transition event="back" target="a"/></state>"#,
    );
    let lines = both_engines(
        UPPER_KEPT_TEST,
        "restored_beside",
        &ir,
        "RUN 0\nto_b\nout\nback\ngo\n",
    );
    // findLCCA: the restored `b` and the source `a` give `C`.
    let step = [("exit", "a out", "a"), ("entry", "b in", "b")];
    assert_eq!(lines[4], expect_line(&ir, "C,b", "h:b", &step));
}

/// A row into a history state whose default names another, whose default
/// names the first in turn, would enter no state with nothing recorded:
/// `resolve` refuses the chart, so no engine is generated for it.
#[test]
fn a_through_history_row_whose_defaults_name_each_other_is_refused() {
    let chart = scxml::parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="b">
           <state id="p">
             <history id="h1"><transition target="h2"/></history>
             <history id="h2"><transition target="h1"/></history>
             <state id="a"/>
             <state id="b"><transition event="go" target="h1"/></state>
           </state></scxml>"#,
    )
    .expect("the chart parses");
    assert_eq!(
        scxml::resolve(&chart).err(),
        Some(scxml::ScxmlError::HistoryDefaultCycle("h1".into()))
    );
}

/// The steps the generated `effective_domain` counts for `back` on a chart
/// whose `w` holds the deep history `hw` and the parallel state `q` of `n`
/// regions, after `go`, `out` and `in` have recorded one leaf of each. The
/// first region's first state has a row on `back` into `hw`, and so does
/// every region's when `every` is set.
fn domain_steps(n: usize, every: bool) -> usize {
    let mut regions = String::new();
    for i in 0..n {
        let back = if i == 0 || every {
            r#"<transition event="back" target="hw"/>"#
        } else {
            ""
        };
        regions.push_str(&format!(
            r#"<state id="r{i}" initial="r{i}a"><state id="r{i}a"><transition event="go" target="r{i}b"/>{back}</state><state id="r{i}b"/></state>"#
        ));
    }
    let ir = chart(
        "restore_from_inside",
        "w",
        &format!(
            r#"<state id="w" initial="q"><history id="hw" type="deep"/><parallel id="q">{regions}</parallel><transition event="out" target="x"/></state><state id="x"><transition event="in" target="w"/></state>"#
        ),
    );
    let counter = "std::sync::atomic::AtomicUsize";
    let count = "STEPS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);";
    let counted = gen_source("restore_from_inside", &ir).replace(
        "fn note_domain_step() {}",
        &format!("fn note_domain_step() {{\n    {count}\n}}"),
    ) + &format!("\npub static STEPS: {counter} = {counter}::new(0);\n");
    assert_eq!(counted.matches(count).count(), 1, "the hook was filled in");
    let test = if every {
        EVERY_ROW_DOMAIN_TEST
    } else {
        LINEAR_DOMAIN_TEST
    };
    let dir = work_dir(test, &format!("regions_{n}"));
    write_into(&dir, "chart.rs", &counted);
    let main = write_into(
        &dir,
        "main.rs",
        "mod chart;\nuse chart::*;\nuse std::sync::atomic::Ordering;\n\nfn main() {\n    \
         let guards = guard_fn(|_, _| true, |_, _, _| true);\n    \
         let mut config = Config::initial(&guards).expect(\"initial\").config;\n    \
         for event in [\"go\", \"out\", \"in\"] {\n        \
         config = config.step_named(event, &guards).expect(\"step\").config;\n    }\n    \
         let before = STEPS.load(Ordering::Relaxed);\n    \
         let back = config.step_named(\"back\", &guards).expect(\"step\");\n    \
         let after = STEPS.load(Ordering::Relaxed);\n    \
         let moved = back.config.active_ids().iter().filter(|s| s.ends_with('b')).count();\n    \
         println!(\"{} {}\", after - before, moved);\n}\n",
    );
    let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    let built = output_within_for(
        rustc().args(["--edition=2024", "-o"]).arg(&exe).arg(&main),
        &format!("regions_{n}: rustc"),
        harness::COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "regions_{n} does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = output_within(
        &mut std::process::Command::new(&exe),
        &format!("regions_{n}: the step"),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let out = String::from_utf8(run.stdout).expect("utf-8");
    let (steps, moved) = out.trim().split_once(' ').expect("two numbers");
    assert_eq!(
        moved,
        n.to_string(),
        "every region restored its second leaf"
    );
    steps.parse().expect("a count")
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_effective_domain_is_linear_in_the_restored_states() {
    let small = domain_steps(1_000, false);
    let large = domain_steps(3_000, false);
    println!("domain steps: {small} at 1,000 regions, {large} at 3,000");
    // The record is read at its first and its last leaf, so the steps do
    // not grow with it.
    for (n, steps) in [(1_000, small), (3_000, large)] {
        assert!((2..=4 * n).contains(&steps), "{steps} at {n} regions");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_effective_domains_of_rows_through_one_history_state_are_linear_in_the_rows() {
    // Every region's first state has a row on `back` into `hw`, whose
    // record holds one leaf of each region: each of the `n` domains reads
    // the first and the last recorded leaf, not the whole record, so twice
    // the regions cost at most twice the steps, and a constant.
    let small = domain_steps(500, true);
    let large = domain_steps(1_000, true);
    println!("domain steps: {small} at 500 regions, {large} at 1,000");
    assert!(small >= 500, "{small} at 500 regions");
    assert!(large <= 2 * small + 4, "{large} at 1,000 against {small}");
}

/// The ids the generated module of a parallel state of `n` regions reads to
/// answer its guards while it steps `go`, each region's `a` going to its `b`
/// under a guard that asks whether the row's source is active, counted by the
/// hook `note_active_read`, which the test fills in, with the number of
/// regions that reached their `b`.
fn ids_read_by_in_guards(n: usize) -> (u64, usize) {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><parallel id="p">"#,
    );
    for i in 0..n {
        xml.push_str(&format!(
            r#"<state id="r{i}" initial="a{i}"><state id="a{i}"><transition event="go" cond="here" target="b{i}"/></state><state id="b{i}"/></state>"#
        ));
    }
    xml.push_str("</parallel></scxml>");
    let ir = from_xml("in_guards", &xml);
    let counter = "std::sync::atomic::AtomicU64";
    let count = "READS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);";
    let hook = "fn note_active_read() {}";
    let source = gen_source("in_guards", &ir);
    assert_eq!(source.matches(hook).count(), 1, "the hook note_active_read");
    let counted = source.replace(hook, &format!("fn note_active_read() {{\n    {count}\n}}"))
        + &format!("\npub static READS: {counter} = {counter}::new(0);\n");
    let dir = work_dir(IN_GUARDS_TEST, &format!("regions_{n}"));
    write_into(&dir, "chart.rs", &counted);
    let main = write_into(
        &dir,
        "main.rs",
        "mod chart;\nuse chart::*;\nuse std::sync::atomic::Ordering;\n\nfn main() {\n    \
         let guards = guard_fn(|_, cx| cx.config.is_active(cx.source), |_, _, _| true);\n    \
         let start = Config::initial(&guards).expect(\"initial\").config;\n    \
         let before = READS.load(Ordering::Relaxed);\n    \
         let next = start.step_named(\"go\", &guards).expect(\"step\");\n    \
         let after = READS.load(Ordering::Relaxed);\n    \
         let moved = next.config.active_ids().iter().filter(|s| s.starts_with('b')).count();\n    \
         println!(\"{} {}\", after - before, moved);\n}\n",
    );
    let exe = dir.join(format!("main{}", std::env::consts::EXE_SUFFIX));
    let built = output_within_for(
        rustc().args(["--edition=2024", "-o"]).arg(&exe).arg(&main),
        &format!("in_guards_{n}: rustc"),
        harness::COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "in_guards_{n} does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = output_within(
        &mut std::process::Command::new(&exe),
        &format!("in_guards_{n}: the step"),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    let out = String::from_utf8(run.stdout).expect("utf-8");
    let (reads, moved) = out.trim().split_once(' ').expect("two numbers");
    (
        reads.parse().expect("a count"),
        moved.parse().expect("a count"),
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_guard_that_asks_whether_a_state_is_active_reads_no_other_state() {
    // Each of the `n` rows asks whether its source is active. The answer
    // is one lookup of the id among the positions and one probe of the
    // active set, so twice the regions cost at most twice the reads, and a
    // constant, where a comparison with each active id is quadratic.
    let (small, moved) = ids_read_by_in_guards(500);
    assert_eq!(moved, 500);
    let (large, moved) = ids_read_by_in_guards(1_000);
    assert_eq!(moved, 1_000);
    println!("ids read: {small} at 500 regions, {large} at 1,000");
    assert!(small >= 500, "{small} at 500 regions");
    assert!(large <= 2 * small + 4, "{large} at 1,000 against {small}");
}

// ── A first resume into a history state ──────────────────────────────────────

/// `main` (entered at `a`, paused on `PAUSE`) holds the history state `hist`
/// of `kind`, whose content is `default`, and `a` and `b`; the chart starts
/// in `paused`, whose `RESUME` enters `hist`.
fn paused_first(name: &str, kind: &str, default: &str) -> ResolvedChart {
    chart(
        name,
        "paused",
        &format!(
            r#"<state id="main" initial="a">
                 <history id="hist" type="{kind}">{default}</history>
                 <state id="a"/>
                 <state id="b"/>
                 <transition event="PAUSE" target="paused"/>
               </state>
               <state id="paused"><transition event="RESUME" target="hist"/></state>"#
        ),
    )
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_first_resume_into_a_history_without_a_default_enters_the_parents_initial_child() {
    for kind in ["shallow", "deep"] {
        let name = format!("first_resume_{kind}");
        let ir = paused_first(&name, kind, "");
        let lines = both_engines(FIRST_RESUME_TEST, &name, &ir, "RUN 0\nRESUME\n");
        assert_eq!(lines[1], "OK active=main,a history= actions=", "{kind}");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_written_history_default_is_entered_and_its_content_runs_once() {
    for kind in ["shallow", "deep"] {
        let name = format!("written_default_{kind}");
        let ir = paused_first(
            &name,
            kind,
            r#"<transition target="b"><log label="defaulted"/></transition>"#,
        );
        let lines = both_engines(WRITTEN_DEFAULT_TEST, &name, &ir, "RUN 0\nRESUME\n");
        let step = [("transition", "defaulted", "hist")];
        assert_eq!(lines[1], expect_line(&ir, "main,b", "", &step), "{kind}");
    }
}

#[cfg(feature = "xstate")]
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn an_imported_xstate_history_resumes_in_generated_code_as_in_the_interpreter() {
    for kind in ["shallow", "deep"] {
        for (target, entered) in [("", "a"), (r#","target":"b""#, "b")] {
            let json = format!(
                r##"{{"id":"m","initial":"paused","states":{{
                     "main":{{"initial":"a","on":{{"PAUSE":"paused"}},"states":{{
                       "hist":{{"type":"history","history":"{kind}"{target}}},
                       "a":{{}},
                       "b":{{}}}}}},
                     "paused":{{"on":{{"RESUME":"#m.main.hist"}}}}}}}}"##
            );
            let machine = scxml::parse_xstate(&json).expect("the machine imports");
            let ir = scxml::resolve(&machine).expect("the machine resolves");
            let name = format!("xstate_history_{kind}_{entered}");
            let lines = both_engines(XSTATE_HISTORY_TEST, &name, &ir, "RUN 0\nRESUME\n");
            assert!(
                lines[1].starts_with(&format!("OK active=main,{entered} ")),
                "{kind} {target}: {lines:?}"
            );
        }
    }
}

// ── A failing quorum ─────────────────────────────────────────────────────────

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_failing_quorum_names_no_guard_in_both_engines() {
    // A row with a quorum and no guard, and a row with both.
    let ir = with_quorums(
        "failing_quorum",
        r#"<state id="a">
             <transition event="go" target="b" gnomes:quorum="2"/>
             <transition event="both" cond="ok" target="b" gnomes:quorum="3"/>
           </state>
           <state id="b"/>"#,
        "a",
    );
    assert_eq!(ir.transitions[0].guard_id, None);
    assert!(ir.transitions[1].guard_id.is_some());
    let lines = agreed(
        FAILING_QUORUM_TEST,
        "failing_quorum",
        &ir,
        "RUN 0\nGUARDS hold\nQUORUM fail\ngo\nboth\nFIRE 0\nFIRE 1\nQUORUM met\ngo\n",
    );
    assert_eq!(
        lines[3..],
        [
            "ERR guard 0 none",
            "ERR guard 1 none",
            "ERR guard 0 none",
            "ERR guard 1 none",
            "QUORUM",
            "OK active=b history= actions=",
        ],
        "refused with no guard named, the configuration left in `a`"
    );
}

// ── Guard errors taken as false ──────────────────────────────────────────────

/// An approval row whose guard fails beside a fallback, a row on `check`
/// with the same guard and none beside it, and an `error.execution` row in
/// `review` and in the fallback's state.
const ERRORS_TAKEN: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="review">
     <state id="review">
       <transition event="approve" cond="signed" target="approved"/>
       <transition event="approve" target="rejected"/>
       <transition event="check" cond="signed" target="approved"/>
       <transition event="error.execution" target="failed"/>
     </state>
     <state id="approved"/>
     <state id="rejected"><transition event="error.execution" target="failed"/></state>
     <state id="failed"><transition event="retry" target="review"/></state>
   </scxml>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_failing_guard_counts_as_false_in_both_engines_in_the_standard_mode() {
    let ir = from_xml("errors_taken", ERRORS_TAKEN);
    let lines = agreed(
        ERRORS_TEST,
        "errors_taken",
        &ir,
        "ERRORS false\nRUN 0\nFAIL 0\nTRACE approve\nretry\nTRACE check\nretry\n\
         MICRO approve\nretry\nFIRE 0\nERRORS refuse\napprove\nERRORS false\nAVAIL\n",
    );
    assert_eq!(
        lines[3],
        "TRACE outcome=Taken halted=- micro=approve|1|review|rejected;\
         error.execution|4|rejected|failed OK active=failed history= actions=",
        "{lines:?}"
    );
    assert_eq!(
        lines[5],
        "TRACE outcome=NoTransition halted=- micro=error.execution|3|review|failed \
         OK active=failed history= actions=",
        "{lines:?}"
    );
    assert_eq!(
        lines[7].matches(" / ").count(),
        1,
        "the error is a microstep of the same macrostep: {lines:?}"
    );
    assert!(
        lines[7].ends_with("OK active=failed history= actions="),
        "{lines:?}"
    );
    assert_eq!(lines[9], "ERR blocked 0", "{lines:?}");
    assert_eq!(lines[11], "ERR guard 0 0", "{lines:?}");
    assert_eq!(
        lines[13],
        "AVAIL 0:review:review:guard:0;1:review:review:holds;\
         2:review:review:guard:0;3:review:review:holds",
        "a failing row is listed as blocked by its guard: {lines:?}"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_guard_error_comes_before_the_events_of_the_chosen_microstep_in_both_engines() {
    // The chosen row raises `r` and enters `p` straight into its final
    // child, queuing `done.state.p`; the error is taken first. The same
    // holds for an eventless row whose guard fails after the last
    // microstep, and through begin and resume.
    let ir = from_xml(
        "errors_first",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a">
               <transition event="go" cond="bad" target="x"/>
               <transition event="go" target="p"><raise event="r"/></transition>
               <transition event="late" target="b"/>
             </state>
             <state id="p" initial="f">
               <final id="f"/>
               <transition event="error.execution" target="e"/>
               <transition event="done.state.p" target="d"/>
               <transition event="r" target="rr"/>
             </state>
             <state id="b">
               <transition cond="bad" target="x"/>
               <transition event="error.execution" target="e"/>
             </state>
             <state id="x"/>
             <state id="e"/>
             <state id="d"/>
             <state id="rr"/>
           </scxml>"#,
    );
    let lines = agreed(
        ERRORS_ORDER_TEST,
        "errors_first",
        &ir,
        "ERRORS false\nFAIL 0\nRUN 0\ngo\nRUN 0\nLOOP go\nRUN 0\nlate\nRUN 0\nMICRO late\n",
    );
    for at in [3, 5, 7] {
        assert!(lines[at].starts_with("OK active=e "), "{at}: {lines:?}");
    }
    assert_eq!(lines[9].matches(" / ").count(), 1, "{lines:?}");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_guard_that_keeps_failing_is_refused_at_the_bound_by_both_engines() {
    // An eventless row whose guard fails at every selection, and an error
    // row whose own guard fails at every error.
    let ir = from_xml(
        "errors_bound",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
             <state id="a">
               <transition event="go" cond="bad" target="b"/>
               <transition event="error.execution" cond="bad" target="b"/>
               <transition event="stay" target="s"/>
             </state>
             <state id="s"><transition cond="bad" target="b"/></state>
             <state id="b"/>
           </scxml>"#,
    );
    let lines = agreed(
        ERRORS_BOUND_TEST,
        "errors_bound",
        &ir,
        "ERRORS false\nLIMITS 10 100000 10000\nRUN 0\nFAIL 0\ngo\nstay\n\
         LIMITS 1000 100000 10000\ngo\nstay\n",
    );
    assert!(lines[4].starts_with("ERR livelock 10 a "), "{lines:?}");
    assert!(lines[5].starts_with("ERR livelock 10 s "), "{lines:?}");
    assert!(lines[7].starts_with("ERR livelock 1000 a "), "{lines:?}");
    assert!(lines[8].starts_with("ERR livelock 1000 s "), "{lines:?}");
}

// ── Delayed transitions wait for their timer ─────────────────────────────────

/// A state that leaves for `expired` through an eventless delayed row, and
/// for `other` on `leave`.
const WAITING: &str = r#"<state id="w">
       <transition target="expired" delay="PT48H"/>
       <transition event="leave" target="other"/>
   </state>
   <state id="other"/>
   <final id="expired"/>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_eventless_delayed_row_waits_for_its_timer() {
    let ir = chart("waiting", "w", WAITING);
    let lines = both_engines(WAITS_TEST, "waiting", &ir, "RUN 0\nTIMERS\nFIRE 0\n");
    assert_eq!(
        lines,
        [
            "OK active=w history= actions=",
            "TIMERS start:w:0:PT48H",
            "OK active=expired history= actions=",
        ]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_delayed_row_whose_state_has_left_is_refused_when_fired() {
    let ir = chart("waiting_left", "w", WAITING);
    let lines = both_engines(LEFT_TEST, "waiting_left", &ir, "RUN 0\nleave\nFIRE 0\n");
    assert_eq!(lines[1], "OK active=other history= actions=");
    assert_eq!(lines[2], "ERR not-active 0 w");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_delayed_row_whose_guard_is_false_is_blocked_when_fired() {
    let ir = chart(
        "late",
        "w",
        r#"<state id="w"><transition cond="late" target="expired" delay="PT1H"/></state>
           <final id="expired"/>"#,
    );
    let lines = both_engines(
        BLOCKED_DELAY_TEST,
        "late",
        &ir,
        "GUARDS fail\nRUN 0\nFIRE 0\n",
    );
    assert_eq!(
        lines[1..],
        ["OK active=w history= actions=", "ERR blocked 0"]
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_delayed_row_with_an_event_is_taken_by_fire_and_by_its_event() {
    let ir = chart(
        "delayed_event",
        "w",
        r#"<state id="w"><transition event="a b" target="x" delay="PT1H"/></state>
           <state id="x"/>"#,
    );
    let lines = both_engines(
        EVENT_DELAY_TEST,
        "delayed_event",
        &ir,
        "RUN 0\nFIRE 0\nRUN 1\na\nRUN 2\nb\n",
    );
    for at in [1, 3, 5] {
        assert_eq!(lines[at], "OK active=x history= actions=", "{lines:?}");
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_eventless_delayed_row_shadows_no_row() {
    let ir = chart(
        "shadowless",
        "w",
        r#"<state id="w">
               <transition target="x" delay="PT1H"/>
               <transition cond="ready" target="y"/>
           </state>
           <state id="x"/>
           <state id="y"/>"#,
    );
    let lines = both_engines(
        SHADOW_TEST,
        "shadowless",
        &ir,
        "GUARDS hold\nRUN 0\nSET w\nAVAIL\n",
    );
    assert_eq!(lines[3], "AVAIL 0:w:w:holds;1:w:w:holds");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_timers_of_settlement_equal_the_interpreters() {
    let ir = examples::resolved("settlement");
    let row = ir
        .transitions
        .iter()
        .position(|t| t.delay.is_some_and(|d| d.to_string() == "PT48H"))
        .expect("the PT48H row");
    let owner = ir.states[ir.transitions[row].source.index()].id.to_string();
    let n = charts()
        .iter()
        .position(|(c, _)| c == "settlement")
        .expect("an example");
    let lines = both_engines(
        SETTLEMENT_TIMERS_TEST,
        "settlement",
        &ir,
        &script_for(&ir, seed_of(n)),
    );
    let start = format!("start:{owner}:{row}:PT48H");
    let started = lines.iter().filter(|l| l.contains(&start)).count();
    let fired = lines
        .windows(2)
        .filter(|w| w[0].starts_with("TIMERS") && w[1].starts_with("OK "))
        .count();
    println!("settlement: {started} starts of the PT48H timer, {fired} steps after a timer line");
    assert!(started > 0, "the PT48H row's timer never started");
}

/// A state with a delayed transition and an external self-transition.
const TIMED: &str = r#"<state id="a">
     <transition event="timeout" target="b" delay="PT1M"/>
     <transition event="again" target="a"/>
     <transition event="go" target="b"/>
   </state>
   <state id="b">
     <transition event="timeout" target="c" delay="PT5M"/>
     <transition target="c"/>
   </state>
   <state id="c"/>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_self_transition_cancels_and_restarts_its_timer() {
    let ir = chart("timed", "a", TIMED);
    let lines = both_engines(
        RESTART_TEST,
        "timed",
        &ir,
        "RUN 0\nTIMERS\nagain\nTIMERS\ngo\nTIMERS\n",
    );
    assert_eq!(lines[1], "TIMERS start:a:0:PT1M");
    assert_eq!(lines[3], "TIMERS cancel:a;start:a:0:PT1M");
    // `b` is entered and left within one step: neither its start nor a
    // cancel.
    assert_eq!(lines[5], "TIMERS cancel:a");
}

#[cfg(feature = "xstate")]
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn an_xstate_machine_with_two_delays_yields_two_generated_timers() {
    let machine = scxml::parse_xstate(
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"1500":"x","5000":"y"}},
            "x":{"type":"final"},"y":{"type":"final"}}}"#,
    )
    .expect("the machine imports");
    let ir = scxml::resolve(&machine).expect("the machine resolves");
    let rows: Vec<usize> = (0..ir.transitions.len())
        .filter(|&i| ir.transitions[i].delay.is_some())
        .collect();
    assert_eq!(rows.len(), 2);
    let script = format!("RUN 0\nTIMERS\nFIRE {}\nRUN 1\nFIRE {}\n", rows[0], rows[1]);
    let lines = both_engines(XSTATE_DELAYS_TEST, "xstate_delays", &ir, &script);
    assert_eq!(lines[1].matches("start:a:").count(), 2, "{lines:?}");
    assert!(lines[2].starts_with("OK active=x "), "{lines:?}");
    assert!(lines[4].starts_with("OK active=y "), "{lines:?}");
}

// ── Content the caller runs ──────────────────────────────────────────────────

/// `idle` moves to `s` on `start`; `s` runs `body` on entry and moves to
/// `t` on `go`.
fn raising(name: &str, body: &str) -> ResolvedChart {
    chart(
        name,
        "idle",
        &format!(
            r#"<state id="idle"><transition event="start" target="s"/></state>
               <state id="s"><onentry>{body}</onentry><transition event="go" target="t"/></state>
               <state id="t"/>"#
        ),
    )
}

/// The first entry action of the state `id`.
fn first_entry_action(ir: &ResolvedChart, id: &str) -> usize {
    ir.state(ir.state_id(id).expect("a state"))
        .expect("a state")
        .on_entry_ids[0]
        .index()
}

const RAISE_IN_IF: &str = r#"<if cond="c"><raise event="go"/></if>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_raise_inside_an_if_is_refused_naming_its_action() {
    let ir = raising("raise_in_if", RAISE_IN_IF);
    let lines = both_engines(RAISE_IF_TEST, "raise_in_if", &ir, "RUN 0\nstart\n");
    let marked = first_entry_action(&ir, "s");
    assert_eq!(lines[1], format!("ERR needs-content {marked}"));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_raise_two_levels_deep_is_marked() {
    let ir = raising(
        "raise_two_deep",
        r#"<if cond="c"><foreach array="xs" item="x"><raise event="go"/></foreach></if>"#,
    );
    let lines = both_engines(RAISE_DEEP_TEST, "raise_two_deep", &ir, "RUN 0\nstart\n");
    let marked = first_entry_action(&ir, "s");
    assert_eq!(lines[1], format!("ERR needs-content {marked}"));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_begin_and_resume_take_the_transition_of_a_raise_the_caller_reports() {
    let ir = raising("raise_reported", RAISE_IN_IF);
    let lines = both_engines(
        REPORTED_TEST,
        "raise_reported",
        &ir,
        "RUN 0\nLOOP start\nRUN 1\nMICRO start\n",
    );
    let marked = first_entry_action(&ir, "s");
    // The caller reports `go` after the marked action: the resumed
    // microstep takes it.
    assert_eq!(
        lines[1],
        format!("OK active=t history= actions=entry:{marked}:s")
    );
    assert!(lines[3].contains("OK active=t "), "{lines:?}");
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_chart_whose_first_entry_raises_inside_an_if_starts_through_begin() {
    let ir = chart(
        "first_entry_raises",
        "s",
        &format!(
            r#"<state id="s"><onentry>{RAISE_IN_IF}</onentry><transition event="go" target="t"/></state>
               <state id="t"/>"#
        ),
    );
    let lines = both_engines(BEGIN_TEST, "first_entry_raises", &ir, "RUN 0\nBEGIN 0\n");
    let marked = first_entry_action(&ir, "s");
    assert_eq!(lines[0], format!("ERR needs-content {marked}"));
    assert_eq!(
        lines[1],
        format!("OK active=t history= actions=entry:{marked}:s")
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_internal_send_is_queued_like_a_raise() {
    let ir = raising(
        "internal_send",
        r##"<send event="go" target="#_internal"/>"##,
    );
    let lines = both_engines(
        INTERNAL_SEND_TEST,
        "internal_send",
        &ir,
        "RUN 0\nTRACE start\n",
    );
    assert!(lines[1].ends_with(&format!(
        "OK active=t history= actions=entry:{}:s",
        first_entry_action(&ir, "s")
    )));
    assert_eq!(
        lines[1].matches('|').count(),
        6,
        "two microsteps: {lines:?}"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_delayed_or_external_send_is_not_queued() {
    for (n, body) in [
        r##"<send event="go" target="#_internal" delay="1s"/>"##,
        r##"<send event="go" target="#_parent"/>"##,
        r##"<send event="go" targetexpr="where"/>"##,
        r##"<send event="go" target="_internal"/>"##,
    ]
    .into_iter()
    .enumerate()
    {
        let name = format!("not_queued_{n}");
        let ir = raising(&name, body);
        let lines = both_engines(NOT_QUEUED_TEST, &name, &ir, "RUN 0\nstart\n");
        assert!(lines[1].starts_with("OK active=s "), "{body}: {lines:?}");
    }
}

// ── Completion through parallel ancestors ────────────────────────────────────

/// `outer` has a compound region and a region that is itself a parallel
/// state; the done events of `checks` and `outer` each log. `ALL` enters a
/// final state in every region at once, and a second `done.state.outer`
/// would log in `finished`.
const NESTED_JOIN: &str = r#"<parallel id="outer">
     <transition event="done.state.outer" target="finished"><log label="outer done"/></transition>
     <transition event="done.state.checks"><log label="checks done"/></transition>
     <transition event="ALL" target="sent virus_ok hash_ok"/>
     <state id="transfer" initial="sending">
       <state id="sending"><transition event="UPLOADED" target="sent"/></state>
       <final id="sent"/>
     </state>
     <parallel id="checks">
       <state id="virus" initial="scanning">
         <state id="scanning"><transition event="CHECKED" target="virus_ok"/></state>
         <final id="virus_ok"/>
       </state>
       <state id="hash" initial="hashing">
         <state id="hashing"><transition event="CHECKED" target="hash_ok"/></state>
         <final id="hash_ok"/>
       </state>
     </parallel>
   </parallel>
   <state id="finished">
     <transition event="done.state.outer"><log label="outer done again"/></transition>
   </state>"#;

/// Whichever region of `outer` finishes last, and when every region
/// finishes in one microstep, both engines take `done.state.checks` once and
/// then `done.state.outer` once.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_parallel_state_completes_whichever_region_reaches_its_final_state_last() {
    let ir = chart("nested_join", "outer", NESTED_JOIN);
    let lines = both_engines(
        NESTED_JOIN_TEST,
        "nested_join",
        &ir,
        "RUN 0\nCHECKED\nUPLOADED\nRUN 1\nUPLOADED\nCHECKED\nRUN 2\nALL\n",
    );
    assert_eq!(lines.len(), 8, "{lines:?}");
    let start =
        "OK active=outer,transfer,sending,checks,virus,scanning,hash,hashing history= actions=";
    let checks = ("transition", "checks done", "outer");
    let outer = ("transition", "outer done", "outer");
    assert_eq!(lines[0], start);
    assert_eq!(
        lines[1],
        expect_line(
            &ir,
            "outer,transfer,sending,checks,virus,virus_ok,hash,hash_ok",
            "",
            &[checks]
        )
    );
    assert_eq!(lines[2], expect_line(&ir, "finished", "", &[outer]));
    assert_eq!(lines[3], start);
    assert_eq!(
        lines[4],
        "OK active=outer,transfer,sent,checks,virus,scanning,hash,hashing history= actions="
    );
    assert_eq!(lines[5], expect_line(&ir, "finished", "", &[checks, outer]));
    assert_eq!(lines[6], start);
    assert_eq!(lines[7], expect_line(&ir, "finished", "", &[checks, outer]));
}

/// `outer`'s two regions are parallel states whose regions hold final
/// states, and only `outer`'s completion has a row.
const DEEP_JOIN: &str = r#"<parallel id="outer">
     <transition event="done.state.outer" target="finished"/>
     <parallel id="left">
       <state id="l1" initial="l1a"><state id="l1a"><transition event="go" target="l1f"/></state><final id="l1f"/></state>
       <state id="l2" initial="l2a"><state id="l2a"><transition event="go" target="l2f"/></state><final id="l2f"/></state>
     </parallel>
     <parallel id="right">
       <state id="r1" initial="r1a"><state id="r1a"><transition event="go" target="r1f"/></state><final id="r1f"/></state>
       <state id="r2" initial="r2a"><state id="r2a"><transition event="go" target="r2f"/></state><final id="r2f"/></state>
     </parallel>
   </parallel>
   <state id="finished"/>"#;

/// The step on `go` takes `done.state.outer` after the microstep that
/// enters the last final state, two parallel levels above it, so the
/// generated module says the chart has follow-ups.
#[test]
fn the_follow_up_constant_holds_for_a_completion_two_parallel_levels_up() {
    let ir = chart("deep_join", "outer", DEEP_JOIN);
    let (lines, _) = interpreter_lines(&ir, "RUN 0\ngo\n");
    assert_eq!(
        lines[1], "OK active=finished history= actions=",
        "{lines:?}"
    );
    let source = gen_source("deep_join", &ir);
    assert!(
        source.contains("pub const FOLLOW_UPS: bool = true;"),
        "FOLLOW_UPS is not true"
    );
}

/// `outer` is a parallel state of one region, `inner`, itself a parallel
/// state of two compound regions; the done events of `inner` and `outer`
/// each log.
const ONE_REGION_JOIN: &str = r#"<parallel id="outer">
     <transition event="done.state.outer" target="finished"><log label="outer done"/></transition>
     <transition event="done.state.inner"><log label="inner done"/></transition>
     <parallel id="inner">
       <state id="a" initial="a1">
         <state id="a1"><transition event="go" target="a2"/></state>
         <final id="a2"/>
       </state>
       <state id="b" initial="b1">
         <state id="b1"><transition event="go" target="b2"/></state>
         <final id="b2"/>
       </state>
     </parallel>
   </parallel>
   <state id="finished"/>"#;

/// When both regions of `inner` finish, both engines take
/// `done.state.inner` once and then `done.state.outer` once.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_parallel_state_of_one_region_completes_when_its_parallel_region_does() {
    let ir = chart("one_region_join", "outer", ONE_REGION_JOIN);
    let lines = both_engines(ONE_REGION_JOIN_TEST, "one_region_join", &ir, "RUN 0\ngo\n");
    assert_eq!(
        lines[0],
        "OK active=outer,inner,a,a1,b,b1 history= actions="
    );
    let inner = ("transition", "inner done", "outer");
    let outer = ("transition", "outer done", "outer");
    assert_eq!(lines[1], expect_line(&ir, "finished", "", &[inner, outer]));
}

// ── Default-history content and initial content ──────────────────────────────

/// `out` enters `p`'s history `h` on `go`; with nothing recorded, `h` takes
/// its default to `c`, whose content logs `h`. `p` logs `p` on entry, `c`
/// logs `c`, and `leave` takes `p` back to `out`.
const HISTORY_CONTENT: &str = r#"<state id="out"><transition event="go" target="h"/></state>
   <state id="p" initial="a">
       <onentry><log label="p"/></onentry>
       <history id="h"><transition target="c"><log label="h"/></transition></history>
       <state id="a"><transition event="back" target="h"/></state>
       <state id="c"><onentry><log label="c"/></onentry></state>
       <transition event="leave" target="out"/>
   </state>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_default_history_content_runs_after_its_parents_entry_and_before_its_childs() {
    let ir = chart("history_content", "out", HISTORY_CONTENT);
    let lines = both_engines(HISTORY_ORDER_TEST, "history_content", &ir, "RUN 0\ngo\n");
    let step = [
        ("entry", "p", "p"),
        ("transition", "h", "h"),
        ("entry", "c", "c"),
    ];
    assert_eq!(lines[1], expect_line(&ir, "p,c", "", &step));
}

/// `go` enters the history states `h1` and `h2` of `P`, written in the
/// other order, both without a record: both engines run each default's
/// content, in the document order of the history states.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn two_history_states_of_one_parent_each_run_their_default_content_in_both_engines() {
    let ir = chart(
        "two_defaults",
        "out",
        r#"<state id="out"><transition event="go" target="h2 h1"/></state>
           <state id="P">
             <history id="h1"><transition target="a"><log label="one"/></transition></history>
             <history id="h2"><transition target="a"><log label="two"/></transition></history>
             <state id="a"><transition event="leave" target="out"/></state>
           </state>"#,
    );
    let lines = both_engines(TWO_DEFAULTS_TEST, "two_defaults", &ir, "RUN 0\ngo\n");
    let step = [("transition", "one", "h1"), ("transition", "two", "h2")];
    assert_eq!(lines[1], expect_line(&ir, "P,a", "", &step));
}

/// `P` holds the deep history states `h2` and then `h1`; `h1`'s default
/// names `h2`, whose default names `p1`. `go` enters `h1` with nothing
/// recorded, so the entry takes `h1`'s default and then `h2`'s.
const CHAINED_DEFAULTS: &str = r#"<state id="out"><transition event="go" target="h1"/></state>
   <state id="P">
     <history id="h2" type="deep"><transition target="p1"><raise event="b"/></transition></history>
     <history id="h1" type="deep"><transition target="h2"><raise event="a"/></transition></history>
     <state id="p1">
       <transition event="a" target="x"/>
       <transition event="b" target="y"/>
     </state>
     <state id="x"/>
     <state id="y"/>
   </state>"#;

/// On [`CHAINED_DEFAULTS`], both engines run `h2`'s content and then
/// `h1`'s, in the document order of the history states, so `b` is raised
/// first and takes `p1` to `y`.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_history_default_that_names_an_earlier_history_state_runs_its_content_after_it_in_both_engines()
{
    let ir = chart("chained_defaults", "out", CHAINED_DEFAULTS);
    let lines = both_engines(
        CHAINED_DEFAULTS_TEST,
        "chained_defaults",
        &ir,
        "RUN 0\ngo\n",
    );
    let raise = |event: &str| {
        ir.actions
            .iter()
            .position(|a| matches!(&a.kind, ActionKind::Raise { event: e } if e.as_str() == event))
            .expect("a raise")
    };
    assert_eq!(
        lines[1],
        format!(
            "OK active=P,y history= actions=transition:{}:h2;transition:{}:h1",
            raise("b"),
            raise("a")
        )
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn an_event_raised_by_generated_default_history_content_is_dequeued_before_the_childs_raise() {
    let ir = chart(
        "history_raises",
        "out",
        r#"<state id="out"><transition event="go" target="h"/></state>
           <state id="p">
               <history id="h"><transition target="c"><raise event="first"/></transition></history>
               <state id="c">
                   <onentry><raise event="second"/></onentry>
                   <transition event="first" target="x"/>
                   <transition event="second" target="y"/>
               </state>
               <state id="x"/>
               <state id="y"/>
           </state>"#,
    );
    let lines = both_engines(HISTORY_RAISE_TEST, "history_raises", &ir, "RUN 0\ngo\n");
    let raise = |event: &str| {
        ir.actions
            .iter()
            .position(|a| matches!(&a.kind, ActionKind::Raise { event: e } if e.as_str() == event))
            .expect("a raise")
    };
    assert_eq!(
        lines[1],
        format!(
            "OK active=p,x history= actions=transition:{}:h;entry:{}:c",
            raise("first"),
            raise("second")
        )
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_default_history_content_does_not_run_when_a_record_exists() {
    let ir = chart("history_recorded", "out", HISTORY_CONTENT);
    let lines = both_engines(
        HISTORY_RECORD_TEST,
        "history_recorded",
        &ir,
        "RUN 0\ngo\nleave\ngo\n",
    );
    let step = [("entry", "p", "p"), ("entry", "c", "c")];
    assert_eq!(lines[3], expect_line(&ir, "p,c", "h:c", &step));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_default_history_content_does_not_run_when_the_parent_is_not_entered() {
    let ir = chart("history_inside", "p", HISTORY_CONTENT);
    let lines = both_engines(HISTORY_INSIDE_TEST, "history_inside", &ir, "RUN 0\nback\n");
    assert_eq!(
        lines[1],
        expect_line(&ir, "p,c", "", &[("entry", "c", "c")])
    );
}

/// `go` enters `p`, whose `<initial>` content logs `init`; `p` and `a` log
/// their ids on entry.
const INITIAL_CONTENT: &str = r#"<state id="out">
       <transition event="go" target="p"/>
       <transition event="to_a" target="a"/>
       <transition event="to_h" target="h"/>
   </state>
   <state id="p">
       <onentry><log label="p"/></onentry>
       <initial><transition target="a"><log label="init"/></transition></initial>
       <history id="h"/>
       <state id="a"><onentry><log label="a"/></onentry></state>
   </state>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn generated_initial_content_runs_after_the_parents_entry_and_before_the_childs() {
    let ir = chart("initial_content", "out", INITIAL_CONTENT);
    let lines = both_engines(
        INITIAL_ORDER_TEST,
        "initial_content",
        &ir,
        "RUN 0\ngo\nRUN 1\nto_a\nRUN 2\nto_h\n",
    );
    let step = [
        ("entry", "p", "p"),
        ("transition", "init", "p"),
        ("entry", "a", "a"),
    ];
    assert_eq!(lines[1], expect_line(&ir, "p,a", "", &step));
    // A transition to the initial child, or into a history state without
    // a transition, runs no initial content.
    let plain = [("entry", "p", "p"), ("entry", "a", "a")];
    assert_eq!(lines[3], expect_line(&ir, "p,a", "", &plain));
    assert_eq!(lines[5], expect_line(&ir, "p,a", "", &plain));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_compound_whose_initial_names_its_history_runs_initial_then_history_content() {
    let ir = chart(
        "initial_history_content",
        "out",
        r#"<state id="out"><transition event="go" target="p"/></state>
           <state id="p">
               <onentry><log label="p"/></onentry>
               <initial><transition target="h"><log label="init"/></transition></initial>
               <history id="h"><transition target="a"><log label="hist"/></transition></history>
               <state id="a"><onentry><log label="a"/></onentry></state>
           </state>"#,
    );
    let lines = both_engines(
        INITIAL_HISTORY_TEST,
        "initial_history_content",
        &ir,
        "RUN 0\ngo\n",
    );
    let step = [
        ("entry", "p", "p"),
        ("transition", "init", "p"),
        ("transition", "hist", "h"),
        ("entry", "a", "a"),
    ];
    assert_eq!(lines[1], expect_line(&ir, "p,a", "", &step));
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_generated_compound_initial_list_of_two_regions_enters_both_leaves() {
    let ir = chart(
        "initial_two_regions",
        "c",
        r#"<state id="c" initial="x2 y2">
               <parallel id="q">
                   <state id="x"><state id="x1"/><state id="x2"/></state>
                   <state id="y"><state id="y1"/><state id="y2"/></state>
               </parallel>
           </state>"#,
    );
    let lines = both_engines(TWO_LEAVES_TEST, "initial_two_regions", &ir, "RUN 0\n");
    assert_eq!(lines[0], "OK active=c,q,x,x2,y,y2 history= actions=");
}

// ── Default entry against the transcription of Appendix D ───────────────────

/// The chart of `body` whose `<scxml>` names `initial`, as `chart` writes it,
/// resolved and as the model the transcription reads.
fn chart_and_model(name: &str, initial: &str, body: &str) -> (ResolvedChart, scxml::Statechart) {
    let xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    );
    let model = scxml::parse_xml(&xml).unwrap_or_else(|e| panic!("{name} does not parse: {e}"));
    (from_xml(name, &xml), model)
}

/// The line the engines print for what the transcription answers; every
/// action of the chart is a `<log>`, named by its label.
fn oracle_line(ir: &ResolvedChart, answer: &Answer) -> String {
    let history: Vec<String> = answer
        .history
        .iter()
        .map(|(h, rec)| format!("{h}:{}", rec.join(",")))
        .collect();
    let actions: Vec<(&str, &str, &str)> = answer
        .actions
        .iter()
        .map(|item| {
            let phase = match item.phase {
                oracle::Phase::Exit => "exit",
                oracle::Phase::Transition => "transition",
                oracle::Phase::Entry => "entry",
            };
            let ActionKind::Log {
                label: Some(label), ..
            } = &item.action.kind
            else {
                panic!("an action that is not a labelled log: {item:?}");
            };
            (phase, label.as_str(), item.state.as_str())
        })
        .collect();
    expect_line(
        ir,
        &answer.configuration.join(","),
        &history.join(";"),
        &actions,
    )
}

/// The lines the transcription of Appendix D gives from the start and after
/// each of `events`, every guard holding, in the form the engines print.
fn oracle_lines(ir: &ResolvedChart, model: &scxml::Statechart, events: &[&str]) -> Vec<String> {
    let oracle = Oracle::new(model);
    let mut answer = oracle.initial(&Holds);
    let mut lines = vec![oracle_line(ir, &answer)];
    for event in events {
        answer = oracle.step(&answer.configuration, &answer.history, event, &Holds);
        lines.push(oracle_line(ir, &answer));
    }
    lines
}

/// `outer`'s initial names `leaf`, inside the region `left` of the parallel
/// `both`: `left` is entered as an ancestor of `leaf`, so its `<initial>`
/// content does not run; `again` enters `both` as a target, which enters
/// `left` by default, and then it runs.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_region_entered_as_an_ancestor_of_an_initial_target_runs_no_initial_content_in_either_engine() {
    let (ir, model) = chart_and_model(
        "ancestor_region",
        "outer",
        r#"<state id="outer" initial="leaf">
               <transition event="again" target="both"/>
               <parallel id="both">
                   <state id="left">
                       <initial><transition target="leaf"><log label="left initial"/></transition></initial>
                       <state id="leaf"/>
                   </state>
                   <state id="right"/>
               </parallel>
           </state>"#,
    );
    let lines = both_engines(
        ANCESTOR_REGION_TEST,
        "ancestor_region",
        &ir,
        "RUN 0\nagain\n",
    );
    // Appendix D, addDescendantStatesToEnter of `outer` adds `leaf`, then
    // addAncestorStatesToEnter adds `both` and `left`; `both` enters only
    // `right`, its region with no descendant in statesToEnter, by default.
    let every = "outer,both,left,leaf,right";
    assert_eq!(lines[0], expect_line(&ir, every, "", &[]));
    assert_eq!(
        lines[1],
        expect_line(&ir, every, "", &[("transition", "left initial", "left")])
    );
    assert_eq!(lines, oracle_lines(&ir, &model, &["again"]));
}

/// `outer`'s initial names `inner`, a compound state inside the region
/// `left` of the parallel `both`: `inner` is entered by default, so its
/// `<initial>` content runs, while `left` is entered as its ancestor.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_compound_state_an_initial_list_names_below_a_parallel_state_runs_its_initial_content() {
    let (ir, model) = chart_and_model(
        "named_below",
        "outer",
        r#"<state id="outer" initial="inner">
               <parallel id="both">
                   <state id="left">
                       <initial><transition target="inner"><log label="left initial"/></transition></initial>
                       <state id="inner">
                           <initial><transition target="deep"><log label="inner initial"/></transition></initial>
                           <state id="deep"/>
                       </state>
                   </state>
                   <state id="right"/>
               </parallel>
           </state>"#,
    );
    let lines = both_engines(NAMED_BELOW_TEST, "named_below", &ir, "RUN 0\n");
    assert_eq!(
        lines[0],
        expect_line(
            &ir,
            "outer,both,left,inner,deep,right",
            "",
            &[("transition", "inner initial", "inner")]
        )
    );
    assert_eq!(lines, oracle_lines(&ir, &model, &[]));
}

/// `outer` writes no initial, so its first child `first` is entered by
/// default and its `<initial>` content runs.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_first_child_entered_by_default_runs_its_initial_content() {
    let (ir, model) = chart_and_model(
        "first_child",
        "outer",
        r#"<state id="outer">
               <state id="first">
                   <initial><transition target="leaf"><log label="first initial"/></transition></initial>
                   <state id="leaf"/>
               </state>
               <state id="second"/>
           </state>"#,
    );
    let lines = both_engines(FIRST_CHILD_TEST, "first_child", &ir, "RUN 0\n");
    assert_eq!(
        lines[0],
        expect_line(
            &ir,
            "outer,first,leaf",
            "",
            &[("transition", "first initial", "first")]
        )
    );
    assert_eq!(lines, oracle_lines(&ir, &model, &[]));
}

/// From a configuration the caller writes, `s` with its eventless row
/// enabled, an event that enables nothing: `begin` takes no microstep, and
/// the microstep `resume` then takes carries `begin`'s outcome.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_resumed_microstep_carries_the_outcome_of_begin_in_both_engines() {
    let ir = chart(
        "resumed_outcome",
        "t",
        r#"<state id="s"><transition target="t"><log label="on"/></transition></state>
           <state id="t"/>"#,
    );
    let lines = both_engines(
        RESUMED_OUTCOME_TEST,
        "resumed_outcome",
        &ir,
        "RUN 0\nSET s\nMICRO nothing\n",
    );
    assert_eq!(lines[1], "SET");
    let micros: Vec<&str> = lines[2].split(" / ").collect();
    assert_eq!(micros.len(), 2, "{lines:?}");
    assert!(
        micros[0].starts_with("NoTransition - OK active=s "),
        "{lines:?}"
    );
    assert!(micros[1].starts_with("NoTransition "), "{lines:?}");
    assert!(
        micros[1].ends_with(&expect_line(&ir, "t", "", &[("transition", "on", "s")])),
        "{lines:?}"
    );
}

// ── The drawn charts and the domain of a row into a history state ────────────

/// The position of each state's parent, `None` at the top.
fn parent_of(ir: &ResolvedChart, i: usize) -> Option<usize> {
    ir.states[i].parent.map(|p| p.index())
}

/// Whether the state at `d` is a proper descendant of the state at `a`.
fn below(ir: &ResolvedChart, d: usize, a: usize) -> bool {
    let mut cur = parent_of(ir, d);
    while let Some(p) = cur {
        if p == a {
            return true;
        }
        cur = parent_of(ir, p);
    }
    false
}

/// The states a history child of the state at `p` enters by default when it
/// writes no transition: a compound state's initial states, or its first
/// child that is not a history state when they name one; every region of a
/// parallel state.
fn default_of_parent(ir: &ResolvedChart, p: usize) -> Vec<usize> {
    let is_history = |i: usize| matches!(ir.states[i].kind, scxml::StateKind::History(_));
    let real: Vec<usize> = ir.states[p]
        .children
        .iter()
        .map(|c| c.index())
        .filter(|&c| !is_history(c))
        .collect();
    match ir.states[p].kind {
        scxml::StateKind::Parallel => real,
        _ => {
            let initial: Vec<usize> = ir.states[p].initial.iter().map(|s| s.index()).collect();
            if initial.iter().any(|&i| is_history(i)) {
                real.into_iter().take(1).collect()
            } else {
                initial
            }
        }
    }
}

/// Appendix D's getTransitionDomain of the row `row`, over its effective
/// targets read from the records of `cfg`, the search ending at `upper`
/// (`None` for the chart): the interpreter's rule, written here from the
/// text, so that the count does not read the engine it checks.
fn domain_through_history(
    ir: &ResolvedChart,
    row: &scxml::ResolvedTransition,
    upper: Option<usize>,
    cfg: &Configuration,
) -> Option<usize> {
    use scxml::resolve::HistoryDefaultTargets;
    let mut found = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    let mut replaced = std::collections::BTreeSet::new();
    let mut work: Vec<usize> = row.targets.iter().rev().map(|t| t.index()).collect();
    while let Some(s) = work.pop() {
        let state = &ir.states[s];
        if !matches!(state.kind, scxml::StateKind::History(_)) {
            if seen.insert(s) {
                found.push(s);
            }
            continue;
        }
        if !replaced.insert(s) {
            continue;
        }
        if let Some(record) = cfg.history.get(&state.id).filter(|r| !r.is_empty()) {
            for id in record {
                let r = ir.state_id(id).expect("a recorded state").index();
                if seen.insert(r) {
                    found.push(r);
                }
            }
            continue;
        }
        let default: Vec<usize> = match state.history_default.as_ref().map(|d| &d.targets) {
            Some(HistoryDefaultTargets::Written { targets, .. }) => {
                targets.iter().map(|t| t.index()).collect()
            }
            _ => parent_of(ir, s).map_or_else(Vec::new, |p| default_of_parent(ir, p)),
        };
        work.extend(default.into_iter().rev());
    }
    let (Some(&first), Some(&last)) = (found.iter().min(), found.iter().max()) else {
        return upper;
    };
    let compound = |a: usize| ir.states[a].kind == scxml::StateKind::Compound;
    let holds_all = |a: usize| below(ir, first, a) && below(ir, last, a);
    let source = row.source.index();
    if row.transition_type == scxml::TransitionType::Internal
        && compound(source)
        && holds_all(source)
    {
        return Some(source);
    }
    let mut cur = parent_of(ir, source);
    while let Some(a) = cur {
        if Some(a) == upper || (compound(a) && holds_all(a)) {
            return Some(a);
        }
        cur = parent_of(ir, a);
    }
    None
}

/// What the drawn charts hold and what their scripts take of rows into a
/// history state.
#[derive(Debug, Default)]
struct HistoryRows {
    /// Rows whose targets name a history state.
    into_history: usize,
    /// Those whose source lies inside the history state's parent.
    from_inside: usize,
    /// Microsteps that took such a row with a domain below the written one.
    taken_below: usize,
    /// Those with an entry or an exit action on an active state between the
    /// two domains, which a step on the written domain would run.
    with_action_between: usize,
}

/// Count, over the drawn charts and the scripts the differential replays,
/// the rows into a history state and the microsteps that took one whose
/// domain lies below the domain written for it. Each microstep's record is
/// rebuilt from the configuration before the step and the states each
/// earlier microstep of the step exited and entered.
fn history_rows(drawn: &[(u64, ResolvedChart)]) -> HistoryRows {
    let mut counts = HistoryRows::default();
    for (seed, ir) in drawn {
        for row in &ir.transitions {
            let history = row
                .targets
                .iter()
                .any(|t| matches!(ir.states[t.index()].kind, scxml::StateKind::History(_)));
            counts.into_history += usize::from(history);
            counts.from_inside += usize::from(matches!(
                row.exit_entry.domain,
                scxml::Domain::ThroughHistory { .. }
            ));
        }
        let mut observe = |before: &Configuration, micros: &[scxml::interpret::Microstep]| {
            let mut cfg = before.clone();
            for micro in micros {
                for t in &micro.transitions {
                    let row = &ir.transitions[t.index()];
                    let scxml::Domain::ThroughHistory { upper } = row.exit_entry.domain else {
                        continue;
                    };
                    let upper = upper.map(|u| u.index());
                    let domain = domain_through_history(ir, row, upper, &cfg);
                    if domain == upper {
                        continue;
                    }
                    counts.taken_below += 1;
                    let between = |s: usize| {
                        upper.is_none_or(|u| below(ir, s, u))
                            && domain.is_none_or(|d| !below(ir, s, d))
                    };
                    let acted = cfg.active.iter().any(|id| {
                        let s = ir.state_id(id).expect("an active state").index();
                        let state = &ir.states[s];
                        between(s)
                            && !(state.on_entry_ids.is_empty() && state.on_exit_ids.is_empty())
                    });
                    counts.with_action_between += usize::from(acted);
                }
                // The records the exits write, then the configuration.
                for id in &micro.exited {
                    let s = id.index();
                    for h in &ir.states[s].children {
                        let deep = match ir.states[h.index()].kind {
                            scxml::StateKind::History(scxml::HistoryKind::Deep) => true,
                            scxml::StateKind::History(scxml::HistoryKind::Shallow) => false,
                            _ => continue,
                        };
                        let recorded =
                            cfg.active
                                .iter()
                                .filter(|a| {
                                    let x = ir.state_id(a).expect("active").index();
                                    if deep {
                                        below(ir, x, s)
                                            && !ir.states[x].children.iter().any(|c| {
                                                cfg.active.contains(&ir.states[c.index()].id)
                                            })
                                    } else {
                                        parent_of(ir, x) == Some(s)
                                    }
                                })
                                .cloned()
                                .collect();
                        cfg.history
                            .insert(ir.states[h.index()].id.clone(), recorded);
                    }
                }
                let exited: Vec<&str> = micro
                    .exited
                    .iter()
                    .map(|s| ir.states[s.index()].id.as_str())
                    .collect();
                cfg.active.retain(|a| !exited.contains(&a.as_str()));
                for s in &micro.entered {
                    let id = ir.states[s.index()].id.clone();
                    if !cfg.active.contains(&id) {
                        cfg.active.push(id);
                    }
                }
            }
        };
        interpreter_lines_observed(ir, &drawn_script(ir, *seed), &mut observe);
    }
    counts
}

/// The fewest microsteps of the drawn scripts that take a row into a
/// history state on a domain below the written one, with an action on a
/// state between the two: about a ninth of the 4,426 the fixed seed gives,
/// so that a generator that stops drawing the shape is noticed.
const BELOW_UPPER_MIN: usize = 500;

#[test]
fn the_drawn_charts_take_history_rows_whose_domain_lies_below_the_written_one() {
    let counts = history_rows(&drawn_charts());
    println!("drawn charts, rows into a history state: {counts:?}");
    assert!(
        counts.with_action_between >= BELOW_UPPER_MIN,
        "{counts:?}: fewer than {BELOW_UPPER_MIN}"
    );
}

// ── The drawn charts, delays and content ─────────────────────────────────────

/// What the drawn scripts reached of delays and content, each counted in
/// the interpreter's lines: timers started and delayed rows fired, actions
/// of sends the engine queues, content the caller ran, history-default
/// content and initial content run.
#[derive(Debug, Default)]
struct DelaysAndContent {
    timers_started: usize,
    delayed_fired: usize,
    internal_sends: usize,
    caller_content: usize,
    history_content: usize,
    initial_content: usize,
}

/// The fewest of each shape the drawn scripts reach: the fixed seed gives
/// from 331 (history-default content) to 5,813 (delayed rows fired).
const DELAY_AND_CONTENT_MIN: usize = 100;

#[test]
fn the_drawn_charts_reach_every_delay_and_content_shape() {
    let mut reached = DelaysAndContent::default();
    for (seed, ir) in drawn_charts() {
        let sends: Vec<usize> = (0..ir.actions.len())
            .filter(|&i| {
                matches!(
                    &ir.actions[i].kind,
                    ActionKind::Send { target: Some(scxml::ValueOrExpr::Value(t)), .. }
                        if t == "#_internal"
                ) && !marked_action(&ir.actions[i])
            })
            .collect();
        let marked: Vec<usize> = (0..ir.actions.len())
            .filter(|&i| marked_action(&ir.actions[i]))
            .collect();
        let history: Vec<usize> = ir
            .states
            .iter()
            .filter_map(|s| match s.history_default.as_ref().map(|d| &d.targets) {
                Some(scxml::resolve::HistoryDefaultTargets::Written { action_ids, .. }) => {
                    Some(action_ids.iter().map(|a| a.index()).collect::<Vec<_>>())
                }
                _ => None,
            })
            .flatten()
            .collect();
        let initial: Vec<usize> = ir
            .states
            .iter()
            .flat_map(|s| s.initial_action_ids.iter().map(|a| a.index()))
            .collect();
        let script = drawn_script(&ir, seed);
        let (lines, _) = interpreter_lines(&ir, &script);
        for (asked, line) in script.lines().zip(&lines) {
            if line.starts_with("TIMERS ") {
                reached.timers_started += line.matches("start:").count();
            }
            if asked.starts_with("FIRE ") && line.starts_with("OK ") {
                reached.delayed_fired += 1;
            }
            let Some((_, actions)) = line.split_once(" actions=") else {
                continue;
            };
            for action in actions.split(';').filter(|a| !a.is_empty()) {
                let Some(id) = action
                    .split(':')
                    .nth(1)
                    .and_then(|i| i.parse::<usize>().ok())
                else {
                    continue;
                };
                reached.internal_sends += usize::from(sends.contains(&id));
                reached.caller_content += usize::from(marked.contains(&id));
                reached.history_content += usize::from(history.contains(&id));
                reached.initial_content += usize::from(initial.contains(&id));
            }
        }
    }
    println!("drawn charts, delays and content reached: {reached:?}");
    for (shape, count) in [
        ("timers started", reached.timers_started),
        ("delayed rows fired", reached.delayed_fired),
        ("internal sends", reached.internal_sends),
        ("content the caller ran", reached.caller_content),
        ("history-default content", reached.history_content),
        ("initial content", reached.initial_content),
    ] {
        assert!(
            count >= DELAY_AND_CONTENT_MIN,
            "{shape}: {count} reached: {reached:?}"
        );
    }
}

// ── Shared mode ──────────────────────────────────────────────────────────────
//
// The chart modules generated in shared mode, in one crate with one engine, replay the
// scripts the embedded modules replay; each must print the interpreter's lines.

/// Build the chart modules of `sources` in shared mode in one crate with the engine
/// `engine`, in the working directory of `test` and `name`, replay each module's script
/// on it and return what each printed, one entry for each line.
fn run_shared(
    test: &str,
    name: &str,
    engine: &str,
    sources: &[String],
    scripts: &[String],
) -> Vec<Vec<String>> {
    let dir = work_dir(test, name);
    write_into(&dir, "engine.rs", engine);
    let has = Has::of(&sources[0]);
    let mut transitions = Vec::new();
    for (n, source) in sources.iter().enumerate() {
        assert_eq!(
            Has::of(source),
            has,
            "chart {n}: one driver serves every module"
        );
        transitions.push(asks_transition(source));
        write_into(&dir, &format!("c{n}.rs"), source);
    }
    let driver = write_into(
        &dir,
        "driver.rs",
        &shared_multi_driver_source(&transitions, has),
    );
    let exe = dir.join(format!("driver{}", std::env::consts::EXE_SUFFIX));
    let started = std::time::Instant::now();
    let built = output_within_for(
        rustc()
            .args(["--edition=2024", "-D", "warnings", "-o"])
            .arg(&exe)
            .arg(&driver),
        &format!("{name}: rustc of the shared driver"),
        COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "{name}: the shared driver does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    println!(
        "{name}: {} shared chart modules and their engine built by one rustc in {:?}",
        sources.len(),
        started.elapsed()
    );
    scripts
        .iter()
        .enumerate()
        .map(|(n, script)| {
            let path = write_into(&dir, &format!("script{n}.txt"), script);
            let run = output_within(
                std::process::Command::new(&exe)
                    .arg(n.to_string())
                    .arg(&path),
                &format!("{name}: the shared driver on chart {n}"),
            )
            .unwrap_or_else(|e| panic!("{e}"));
            assert!(
                run.status.success(),
                "{name}: the shared driver failed on chart {n}:\n{}",
                String::from_utf8_lossy(&run.stderr)
            );
            String::from_utf8(run.stdout)
                .expect("utf-8")
                .lines()
                .map(String::from)
                .collect()
        })
        .collect()
}

/// Fail the test at the first line where `actual` differs from `expected`.
fn same_lines(name: &str, expected: &[String], actual: &[String]) {
    assert_eq!(actual.len(), expected.len(), "{name}: line count");
    if let Some(at) = (0..expected.len()).find(|&i| expected[i] != actual[i]) {
        panic!(
            "{name}: first difference at output line {at}\n  interpreter: {}\n  generated:   {}",
            expected[at], actual[at]
        );
    }
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_code_agrees_with_the_interpreter_in_shared_mode() {
    let charts = charts();
    let mut sources = Vec::new();
    let mut scripts = Vec::new();
    let mut asked = Vec::new();
    for (n, (name, ir)) in charts.iter().enumerate() {
        let source = gen_shared_source(name, ir);
        // The script of the embedded run, the `transition` asks after the steps.
        let asks = if asks_transition(&source) {
            transition_script(ir)
        } else {
            String::new()
        };
        asked.push(asks.lines().count());
        scripts.push(format!("{}{asks}", script_for(ir, seed_of(n))));
        sources.push(source);
    }
    let runs = run_shared(
        SHARED_AGREE_TEST,
        "charts",
        &gen_engine(),
        &sources,
        &scripts,
    );
    let mut lines = 0;
    for (n, ((name, ir), mut actual)) in charts.iter().zip(runs).enumerate() {
        let script = script_for(ir, seed_of(n));
        let (expected, counts) = interpreter_lines(ir, &script);
        assert!(actual.len() >= asked[n], "{name}: output too short");
        let transition_actual = actual.split_off(actual.len() - asked[n]);
        let asks = &scripts[n][script.len()..];
        assert_eq!(
            transition_actual,
            interpreter_transitions(ir, asks),
            "{name}: transition"
        );
        same_lines(name, &expected, &actual);
        assert_eq!(counts.runs, RUNS, "{name}");
        lines += expected.len() + asked[n];
    }
    println!(
        "shared mode: {} charts in one crate, {lines} lines equal to the interpreter's",
        charts.len()
    );
    assert!(
        asked.iter().any(|&a| a > 0),
        "no chart was asked for transition"
    );
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_drawn_charts_agree_with_the_interpreter_in_shared_mode() {
    let drawn = drawn_charts();
    let sources: Vec<String> = drawn
        .iter()
        .map(|(seed, ir)| gen_shared_source(&format!("generated_{seed}"), ir))
        .collect();
    let scripts: Vec<String> = drawn
        .iter()
        .map(|(seed, ir)| drawn_script(ir, *seed))
        .collect();
    let runs = run_shared(
        SHARED_DRAWN_TEST,
        "drawn",
        &gen_engine(),
        &sources,
        &scripts,
    );
    let (mut steps, mut moved) = (0, 0);
    for (((seed, ir), script), actual) in drawn.iter().zip(&scripts).zip(runs) {
        let (expected, counts) = interpreter_lines(ir, script);
        same_lines(&format!("generated_{seed}"), &expected, &actual);
        steps += counts.steps;
        moved += counts.moved;
    }
    println!(
        "shared mode: {} drawn charts in one crate, {steps} steps, {moved} moved",
        drawn.len()
    );
    assert!(moved > 0, "{steps} {moved}");
}

/// A chart whose `go` exits two nested states, each with an exit action, so that the
/// order of the exits shows in the order of the actions.
const NESTED_EXITS: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
  <state id="p">
    <onexit><log label="p"/></onexit>
    <state id="a">
      <onexit><log label="a"/></onexit>
      <transition event="go" target="b"/>
    </state>
  </state>
  <state id="b"><transition event="back" target="p"/></state>
</scxml>"#;

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_differential_notices_a_mutation_of_the_shared_engine() {
    let ir = from_xml("nested_exits", NESTED_EXITS);
    let script = "RUN 0\ngo\nback\ngo\n".to_string();
    let (expected, _) = interpreter_lines(&ir, &script);
    let source = gen_shared_source("nested_exits", &ir);
    let engine = gen_engine();
    // The rule changed: exit in document order, the outermost state first.
    let reversed = "        let order: Vec<usize> = exit.iter().rev().copied().collect();\n";
    assert_eq!(
        engine.matches(reversed).count(),
        1,
        "the rule is written once"
    );
    let mutated = engine.replace(
        reversed,
        "        let order: Vec<usize> = exit.iter().copied().collect();\n",
    );
    let sources = [source];
    let scripts = [script];
    let runs = run_shared(SHARED_MUTATION_TEST, "engine", &engine, &sources, &scripts);
    same_lines("nested_exits", &expected, &runs[0]);
    let runs = run_shared(
        SHARED_MUTATION_TEST,
        "mutated",
        &mutated,
        &sources,
        &scripts,
    );
    assert_ne!(runs[0], expected, "a mutated shared engine went unnoticed");
}

// ── Depth past the default ───────────────────────────────────────────────────

/// A chain of compound states `l0` (depth 0) to `l{last - 1}` around the atomic
/// state `l{last}`, beside the top-level state `out`: `go` leaves the deepest
/// state for `out`, and `back` enters it again.
fn chain_beside_out(last: usize) -> scxml::Statechart {
    use scxml::{State, Statechart, Transition};
    let mut state = State::atomic(format!("l{last}"));
    state.transitions.push(Transition::new("go", "out"));
    for i in (0..last).rev() {
        state = State::compound(format!("l{i}"), format!("l{}", i + 1), vec![state]);
    }
    let mut out = State::atomic("out");
    out.transitions
        .push(Transition::new("back", format!("l{last}")));
    Statechart::new("l0", vec![state, out])
}

/// A chart resolved at depth 100, past the default of 64, is refused by the
/// generator's plain form, whose check applies the default; under the limits it
/// was resolved with the generator writes a module that compiles and steps as
/// the interpreter does under the same limits.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn a_chart_resolved_past_the_default_depth_is_generated_under_its_limits() {
    use harness::interpreter::show;
    use scxml::codegen::{CodegenError, generate_with};
    use scxml::interpret::Machine;
    use scxml::{Depth, IrError, ResolveLimits, resolve_with};

    let depth = Depth::new(100).expect("within the ceiling");
    let limits = ResolveLimits::default().with_max_depth(depth);
    let ir = resolve_with(&chain_beside_out(100), &limits).expect("the chain resolves at 100");
    let opts = CodegenOptions::default().with_source("depth_100.scxml");
    match generate(&ir, &opts) {
        Err(CodegenError::Ir(IrError::TooDeep { limit, .. })) => assert_eq!(limit, 64),
        other => panic!("the plain form checks at the default depth: {other:?}"),
    }
    let source = generate_with(&ir, &opts, &limits).expect("generated under its limits");

    let guards = guard_fn(|_, _, _| Ok(true), |_, _, _| Ok(true));
    let env = Env::new(&guards);
    let machine = Machine::try_new_with(&ir, &limits).expect("the interpreter takes the chain");
    let first = machine.initial(&env);
    let mut expected = vec![show(&first)];
    let mut config = first.expect("the chain starts").configuration;
    for name in ["go", "back"] {
        let r = machine.step(&config, &Event::new(name), &env);
        expected.push(show(&r));
        config = r.expect("the chain steps").configuration;
    }
    assert_eq!(expected[0].matches(',').count(), 100, "{}", expected[0]);
    assert_eq!(
        run_source(DEPTH_TEST, "depth_100", &source, "RUN 0\ngo\nback\n"),
        expected
    );
}

// ── The order of the content of the transitions one microstep takes ─────────

/// A parallel state `P` whose targetless `go` is written before its regions
/// `a` and `b`, or after them: `a1` takes its own `go` with `P`'s, which `b1`
/// selects. Each transition logs the name of its source.
fn content_order_chart(before: bool) -> String {
    let own = r#"<transition event="go"><log label="P"/></transition>"#;
    let (first, last) = if before { (own, "") } else { ("", own) };
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="P">
  <parallel id="P">
    {first}
    <state id="a"><state id="a1"><transition event="go"><log label="a"/></transition></state></state>
    <state id="b"><state id="b1"/></state>
    {last}
  </parallel>
</scxml>"#
    )
}

/// The mirror: `a1` has no `go` and selects `P`'s, written after both
/// regions, before `b1` selects its own.
const CONTENT_ORDER_MIRROR: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="P">
  <parallel id="P">
    <state id="a"><state id="a1"/></state>
    <state id="b"><state id="b1"><transition event="go"><log label="b"/></transition></state></state>
    <transition event="go"><log label="P"/></transition>
  </parallel>
</scxml>"#;

/// Section 3.13 runs the content of the transitions in document order: `P`'s
/// first when it is written before the regions, `a1`'s first when it is
/// written after them, though `a1` selects first either way; and `b1`'s
/// first when `P`'s, written after it, is selected first.
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_content_of_a_microsteps_transitions_runs_in_document_order_in_both_engines() {
    // Each action as its phase, its position in the action table and the state that owns it.
    for (name, source, order) in [
        (
            "content_before_regions",
            content_order_chart(true),
            [("P", "P"), ("a", "a1")],
        ),
        (
            "content_after_regions",
            content_order_chart(false),
            [("a", "a1"), ("P", "P")],
        ),
        (
            "content_mirror",
            CONTENT_ORDER_MIRROR.to_string(),
            [("b", "b1"), ("P", "P")],
        ),
    ] {
        let ir = from_xml(name, &source);
        let actions: Vec<String> = order
            .iter()
            .map(|(label, owner)| format!("transition:{}:{owner}", log_action(&ir, label)))
            .collect();
        assert_eq!(
            both_engines(CONTENT_ORDER_TEST, name, &ir, "RUN 0\ngo\n"),
            [
                "OK active=P,a,a1,b,b1 history= actions=".to_string(),
                format!(
                    "OK active=P,a,a1,b,b1 history= actions={}",
                    actions.join(";")
                ),
            ],
            "{name}"
        );
    }
}

/// The charts of `docs/appendix-d.md`, in the page's order. The page writes
/// the last one without its `<scxml>`, which is put around it here.
fn charts_of_the_page() -> Vec<String> {
    let page = include_str!("../docs/appendix-d.md");
    page.split("```xml\n")
        .skip(1)
        .map(|rest| rest.split("```").next().expect("the block ends"))
        .map(|chart| {
            if chart.starts_with("<scxml") {
                chart.to_owned()
            } else {
                format!(
                    r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="P">{chart}</scxml>"#
                )
            }
        })
        .collect()
}

#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_charts_of_the_appendix_d_page_run_as_the_page_says_in_both_engines() {
    let charts = charts_of_the_page();
    let run = |position: usize, name: &str, chart: &str, script: &str| -> Vec<String> {
        let ir = from_xml(name, chart);
        let lines = both_engines(PAGE_TEST, &format!("page_{position}_{name}"), &ir, script);
        lines.into_iter().skip(1).collect()
    };
    let [below, domain, replaced, order, mirror] = charts.as_slice() else {
        panic!(
            "the page holds {} charts, and this test reads five",
            charts.len()
        );
    };

    // "the configuration after `again` is `P, Q, R1, a1, R2, b1`, the same
    // as before, with `b1` exited and entered once".
    let lines = run(1, "below", below, "RUN 0\ngo\nMICRO again\n");
    assert!(lines[0].starts_with("OK active=P,Q,R1,a1,R2,b1 history= "));
    assert!(
        lines[1].contains("|b1|b1 OK active=P,Q,R1,a1,R2,b1 "),
        "{lines:?}"
    );

    // "`go` exits `A2, A, R, P`, records `A2`, and enters `P, R, A, A2`".
    let lines = run(2, "domain", domain, "RUN 0\nnext\nMICRO go\n");
    assert!(lines[0].starts_with("OK active=P,R,A,A2 history= "));
    assert!(
        lines[1].contains("|A2,A,R,P|P,R,A,A2 OK active=P,R,A,A2 history=H:A2 "),
        "{lines:?}"
    );

    // "`go` enters `P, a, r1, x2, r2, y2` in either written order".
    let other = replaced.replace("h1 h2", "h2 h1");
    assert_ne!(replaced, &other);
    for (name, chart) in [("replaced", replaced), ("replaced_other", &other)] {
        let lines = run(3, name, chart, "RUN 0\ngo\n");
        assert!(
            lines[0].starts_with("OK active=P,a,r1,x2,r2,y2 "),
            "{lines:?}"
        );
    }

    // "`P` is logged, then `a`", and "`b`, then `P`" in the mirror chart.
    // With `P`'s transition written after `b`, "`a` is logged first".
    let row = "    <transition event=\"go\"><log label=\"P\"/></transition>\n";
    let after = order
        .replace(row, "")
        .replace("  </parallel>", &format!("{row}  </parallel>"));
    assert_ne!(order, &after);
    for (name, chart, first, second) in [
        ("order", order, ("P", "P"), ("a", "a1")),
        ("order_after", &after, ("a", "a1"), ("P", "P")),
        ("mirror", mirror, ("b", "b1"), ("P", "P")),
    ] {
        let ir = from_xml(name, chart);
        let lines = run(4, name, chart, "RUN 0\ngo\n");
        let active = lines[0].split(' ').nth(1).expect("a configuration");
        let active = active.trim_start_matches("active=");
        let steps = [first, second].map(|(label, state)| ("transition", label, state));
        assert_eq!(lines[0], expect_line(&ir, active, "", &steps), "{name}");
    }
}
