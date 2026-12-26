# Conformance, statement by statement

Each normative statement (must, must not, should) of sections 3 to 6 of the [W3C SCXML Recommendation](https://www.w3.org/TR/2015/REC-scxml-20150901/), one row each, and each procedure of Appendix D, which is informative. Required attributes and the attributes that exclude each other count as statements.

The [errata](https://www.w3.org/2015/08/scxml-errata.html) of the Recommendation, last updated on 28 December 2016 and read on 25 December 2026, list seven entries, all editorial. None changes a statement below. The one in sections 3 to 6 corrects an example in 3.12.1: `errOr.send`, with a capital letter, does not match the descriptor `error`.

| Status | Meaning |
|---|---|
| crate | The crate meets it. For a constraint on documents: the crate refuses a document that breaks it. |
| caller | The crate leaves it to the caller, as the README's [coverage table](../README.md#w3c-scxml-coverage) and the module docs of `interpret` ("What the caller does") say. |
| departure *n* | The crate departs from it: item *n* of the README's [Departures from the Recommendation](../README.md#departures-from-the-recommendation). |
| not checked | A constraint on conformant documents that no reader checks; what a processor does with such a document is undefined. |
| differs *n* | Item *n* of [appendix-d.md](appendix-d.md), where the normative text and the pseudocode disagree. |

Code is a file under `src/` and the item in it. The generated engine (`src/codegen/engine.rs`) holds the same algorithm under the same names, and `tests/codegen_differential.rs` holds the two equal. A test is given as its file under `tests/` and its name; "W3C" and a number is a document of the W3C suite, whose verdict is in [conformance.tsv](../tests/w3c/conformance.tsv). In a row marked "caller" such a document passes through the caller written in the test, in both engines. A "caller" row with no test is one the crate has no part in, or one whose documents need what the test-side caller leaves out: ECMAScript, data from another document, HTTP or a person who judges.

The suite also tests Appendices B and C, which this page leaves out: of those documents 189 passes by the crate's work and 190 to 193, 278, 347 to 352, 495, 496, 500 and 501 through the test-side caller.

## Section 3, core constructs

| Section | Statement | Status | Code | Test | Note |
|---|---|---|---|---|---|
| 3.1.2 | An active child has its parent active; an active compound state has exactly one active child | crate | `interpret/machine.rs check_entry`, `interpret/check.rs` | `interpret_semantics::an_illegal_configuration_is_refused_by_name`, `interpret_semantics::a_microstep_into_an_illegal_configuration_is_refused` |  |
| 3.1.4 | A compound target also enters one of its children, by default its initial state | crate | `resolve/entry_exit.rs` | `interpret_semantics::compound_state_is_entered_through_its_initial_child`, W3C 364 |  |
| 3.2.1 | `xmlns` MUST be the SCXML namespace | crate | `parse/xml.rs` | `parser_hardening::default_namespace_other_than_scxml_is_refused` | a document that declares none is read as SCXML |
| 3.2.1 | `version` is required and MUST be "1.0" | not checked | `parse/xml.rs` | `w3c_subset::constraints_on_documents_that_no_reader_checks` | kept as written; an absent one reads as 1.0 |
| 3.2.1 | `initial` is a legal state specification; by default the first child in document order | crate | `resolve/structure.rs` | `validation_rules::an_initial_list_beside_its_own_ancestor_is_refused`, `type_shapes::an_empty_chart_initial_resolves_like_its_first_state`, W3C 355 |  |
| 3.2.1 | `binding` is `early` (the default) or `late` | crate | `parse/xml.rs` | `parser_hardening::unknown_binding_is_refused` |  |
| 3.2.2 | The document MUST have at least one `<state>`, `<parallel>` or `<final>` child | crate | `resolve/structure.rs` | `type_shapes::a_chart_with_no_state_is_refused` |  |
| 3.2.2 | MUST terminate when a top-level final state is reached | crate | `interpret/machine.rs exit_if_halted` | `interpret_semantics::reaching_a_final_state_runs_its_exit_last_and_names_it`, `interpret_semantics::a_halted_machine_answers_halted` |  |
| 3.2.2 | MUST enter the states of `initial` when it is present | crate | `interpret/machine.rs first_entry` | `interpret_semantics::the_chart_initial_list_enters_every_state_it_names`, W3C 576 |  |
| 3.2.2 | MUST enter the first state in document order when it is absent | crate | `interpret/machine.rs first_entry` | W3C 355 |  |
| 3.2.2 | Platforms SHOULD document their default data model | crate |  |  | there is none: README, coverage table |
| 3.3.1 | `initial` MUST NOT stand beside an `<initial>` child | crate | `parse/xml.rs` | `parser_hardening::initial_element_and_attribute_together_are_refused` |  |
| 3.3.1 | `initial` MUST NOT occur in an atomic state | crate | `resolve/structure.rs` | `parser_hardening::an_initial_on_a_state_that_takes_none_is_refused_at_the_read` |  |
| 3.5.1 | `event` is a list of event descriptors | departure 8 | `resolve/events.rs` | `validation_rules::validate_refuses_an_empty_descriptor_as_resolve_does` | `.*` alone is refused |
| 3.5.1 | `target` is a legal state specification | crate | `resolve/structure.rs`, `interpret/machine.rs target_below` | `validation_rules::legal_sets_are_accepted_across_regions`, `validation_rules::a_target_beside_its_own_ancestor_is_refused`, `interpret_semantics::a_target_below_another_one_after_replacement_is_refused` | history states in the list are replaced first; where only the run shows the fault, the microstep is refused |
| 3.5.1 | `type` is `external` (the default) or `internal` | crate | `parse/xml.rs` | `parser_hardening::unknown_transition_type_is_refused`, `w3c_subset::internal_transition_type` |  |
| 3.5.2 | A transition MUST have at least one of `event`, `cond` and `target` | not checked |  | `w3c_subset::constraints_on_documents_that_no_reader_checks` | one with none is a transition that ends at `max_microsteps` |
| 3.6.2 | The transition of `<initial>` MUST NOT have `cond` or `event` | crate | `parse/xml.rs` | `parser_hardening::initial_transition_with_event_or_cond_is_refused` |  |
| 3.6.2 | It MUST name a target, a valid specification of descendants of the state | crate | `parse/xml.rs`, `resolve/structure.rs` | `parser_hardening::malformed_initial_forms_are_typed`, `validation_rules::initial_outside_the_state_is_refused` |  |
| 3.7.2 | MUST generate `done.state.id` of the parent after the `<onentry>` of its final child | crate | `interpret/machine.rs enter_states` | `interpret_semantics::an_event_raised_between_two_actions_is_queued_at_its_place`, W3C 372 |  |
| 3.7.2 | MUST then generate `done.state.id` of a parallel grandparent whose children are all in final states | crate | `interpret/machine.rs enter_states`, `in_final` | `interpret_semantics::parallel_regions_join_when_every_region_is_final`, W3C 570 |  |
| 3.7.2 | MUST terminate on a final child of `<scxml>` | crate | `interpret/machine.rs exit_if_halted` | `interpret_semantics::reaching_a_final_state_runs_its_exit_last_and_names_it` |  |
| 3.7.2 | An invoked session MUST return `done.invoke.id` after termination | caller |  | W3C 247 |  |
| 3.8.2 | MUST execute the `<onentry>` handlers in document order | crate | `interpret/machine.rs enter_states` | W3C 375 |  |
| 3.8.2 | MUST treat each `<onentry>` handler as a separate block | departure 7 | `parse/xml.rs finish_list` | `w3c_subset::the_handlers_of_one_state_are_one_list`, W3C 376 (fails) |  |
| 3.9.2 | MUST execute the `<onexit>` handlers in document order | crate | `interpret/machine.rs microstep` | W3C 377 |  |
| 3.9.2 | MUST treat each `<onexit>` handler as a separate block | departure 7 | `parse/xml.rs finish_list` | `w3c_subset::the_handlers_of_one_state_are_one_list`, W3C 378 (fails) |  |
| 3.10.1 | `type` is `shallow` (the default) or `deep` | crate | `parse/xml.rs` | `parser_hardening::unknown_history_type_is_refused` |  |
| 3.10.2 | The `<transition>` of `<history>` occurs once | departure 5 | `resolve/structure.rs` | `interpret_semantics::history_with_nothing_recorded_and_no_default_row_takes_its_parents_default_entry`, `validation_rules::history_transitions_are_refused_by_name` | a second one is refused, a missing one is not |
| 3.10.2 | It MUST NOT have `cond` or `event`, and MUST name a valid target | crate | `resolve/structure.rs` | `validation_rules::history_transitions_are_refused_by_name` |  |
| 3.10.2 | The target of a shallow history MUST be immediate children of the parent | crate | `resolve/structure.rs` | `validation_rules::history_transitions_are_refused_by_name` |  |
| 3.10.2 | The target of a deep history MUST be descendants of the parent | crate | `resolve/structure.rs` | `validation_rules::history_transitions_are_refused_by_name` |  |
| 3.10.2 | Several default states under a `<state>` MUST be atomic descendants of a `<parallel>`, with type `deep` | crate | `resolve/structure.rs` | `history_legal::two_history_states_of_a_compound_state_whose_defaults_enter_two_children_are_refused`, `validation_rules::a_history_default_beside_its_own_ancestor_is_refused` | the list must be legal together; a compound state in it is accepted and completed |
| 3.10.2 | A shallow history MUST record the active children of its parent before the exit | crate | `interpret/machine.rs record` | `interpret_semantics::shallow_history_resumes_the_child_and_enters_it_by_default`, `interpret_semantics::history_records_what_was_active_at_each_exit` |  |
| 3.10.2 | A deep history MUST record the active atomic descendants before the exit | crate | `interpret/machine.rs record` | `interpret_semantics::deep_history_resumes_the_exact_step` |  |
| 3.10.2 | With a record, MUST behave as if the transition had the stored configuration as its target | crate | `interpret/machine.rs stored` | W3C 388, `interpret_semantics::a_deep_history_under_a_parallel_state_restores_one_child_per_region` |  |
| 3.10.2 | Without one, MUST behave as if it had the default stored configuration as its target | crate | `interpret/machine.rs stored_defaults` | W3C 387, 579, 580, `interpret_semantics::history_with_nothing_recorded_takes_its_default_row` |  |
| 3.10.2 | MUST execute the content of the default transition after the parent's `<onentry>` and `<initial>` content | crate | `interpret/machine.rs enter_states` | `interpret_semantics::default_history_content_runs_after_its_parents_entry_and_before_its_childs`, `interpret_semantics::a_compound_whose_initial_names_its_history_runs_initial_then_history_content` |  |
| 3.11 | The document MUST place the machine only in legal configurations | crate | `resolve/structure.rs`, `interpret/machine.rs check_entry` | `interpret_semantics::a_microstep_into_an_illegal_configuration_is_refused`, `history_legal::history_states_of_one_parent_that_disagree_are_refused` |  |
| 3.11 | An `initial` or `target` MUST be empty or a legal state specification | departure 10 | `parse/xml.rs` | `parser_hardening::initial_attribute_without_an_id_is_refused` | an empty `target` is read as none, an empty `initial` is refused |
| 3.11 | The states of a state's `initial`, and of the target in `<initial>` and `<history>`, MUST be descendants of the containing state | crate | `resolve/structure.rs` | `validation_rules::initial_outside_the_state_is_refused`, `validation_rules::history_transitions_are_refused_by_name` |  |
| 3.12 | MUST make the data of an event accessible through `_event` | caller |  | W3C 294, 176 |  |
| 3.12 | MUST make the name of an event accessible through `_event` | caller | `interpret/mod.rs Microstep::event` | W3C 342 |  |
| 3.12 | MUST match that same name against the `event` of transitions | crate | `resolve/events.rs EventDescriptor::matches` | W3C 396 |  |
| 3.12.1 | A transition matches when one of its descriptors is `*`, the event's name or a prefix of its tokens; a trailing `.*` or `.` is ignored | crate | `resolve/events.rs` | `interpret_semantics::event_descriptors_match_prefixes_and_wildcards`, W3C 399 |  |
| 3.12.2 | MUST signal errors as events whose names begin with `error.` | departure 2 | `interpret/machine.rs ask` | `interpret_semantics::a_guard_error_counts_as_false_and_queues_error_execution_in_the_standard_mode` | a guard error is the one error the crate meets; the caller signals its own |
| 3.12.2 | MUST place them in the internal queue and process them like any other event | crate | `interpret/machine.rs enqueue`, `advance` | W3C 402, `interpret_semantics::begin_and_resume_take_the_transition_of_a_raise_the_caller_reports` | W3C 401 is about an error the caller reports |
| 3.13 | A targetless transition has no exit set; a transition exits below its domain; an internal one keeps a compound source whose descendants are its targets | crate | `resolve/entry_exit.rs`, `interpret/machine.rs exit_set` | `ir_entry_exit::entry_exit_targetless_exits_and_enters_nothing`, `ir_entry_exit::entry_exit_lcca_is_nearest_common_compound_ancestor`, W3C 503, 504, 505, 506, 533 |  |
| 3.13 | The entry set holds the effective targets and their ancestors; every child of a parallel state in it MUST be added, and the default initial states of a compound one with no child in it | crate | `resolve/entry_exit.rs` | `ir_entry_exit::entry_exit_parallel_target_enters_every_region`, `ir_entry_exit::entry_exit_target_inside_one_region_enters_the_others_by_default` |  |
| 3.13 | Of two transitions whose exit sets meet, the one of a descendant source, else the first selected, is taken | crate | `interpret/machine.rs remove_conflicting` | `interpret_semantics::overlapping_transitions_keep_the_first_in_document_order`, `interpret_semantics::a_descendant_source_displaces_an_ancestor_source`, W3C 403a, 403b, 403c |  |
| 3.13 | A microstep MUST execute the transitions of the optimal enabled set | crate | `interpret/machine.rs select`, `microstep` | W3C 403a, 403b, 403c |  |
| 3.13 | It MUST first exit the states of the exit set in exit order | crate | `interpret/machine.rs microstep` | W3C 404 |  |
| 3.13 | It MUST then execute the content of the transitions in document order | crate | `interpret/machine.rs microstep` | `interpret_semantics::the_content_of_a_microsteps_transitions_runs_in_their_document_order`, W3C 405 |  |
| 3.13 | It MUST then enter the states of the entry set in entry order | crate | `interpret/machine.rs enter_states` | W3C 406 |  |
| 3.13 | To exit a state it MUST execute its `<onexit>` | crate | `interpret/machine.rs microstep` | W3C 407 |  |
| 3.13 | Then it MUST cancel the invocations of the state | caller | `interpret/mod.rs Microstep::exited` |  | the caller learns the states exited |
| 3.13 | Finally it MUST remove the state from the active states | caller | `interpret/machine.rs microstep` | W3C 409 | the crate returns the configuration after the microstep; what `In()` answers inside an `<onexit>` is the caller's |
| 3.13 | To enter a state it MUST add it to the active states | caller | `interpret/machine.rs enter_states` | W3C 411 | as above, inside an `<onentry>` |
| 3.13 | Then it MUST execute its `<onentry>` | crate | `interpret/machine.rs enter_states` | W3C 406 |  |
| 3.13 | For a default entry with an `<initial>` child it MUST then execute that child's content | crate | `interpret/machine.rs enter_states` | `interpret_semantics::initial_content_runs_after_the_parents_entry_and_before_the_childs`, W3C 412 |  |
| 3.13 | At startup it MUST enter the configuration of `initial` | crate | `interpret/machine.rs first_entry` | W3C 413 |  |
| 3.13 | After the first entry and each microstep it MUST check for final states entered | crate | `interpret/machine.rs enter_states`, `final_state` | `interpret_semantics::a_chart_that_starts_final_is_halted`, W3C 416 |  |
| 3.13 | It MUST halt on a final child of `<scxml>` | crate | `interpret/machine.rs advance` | `interpret_semantics::reaching_a_final_state_runs_its_exit_last_and_names_it` | W3C 415 is judged by hand |
| 3.13 | It MUST generate `done.state.id` for a final child of a compound state | crate | `interpret/machine.rs enter_states` | W3C 416 |  |
| 3.13 | It MUST generate `done.state.id` of a parallel state all of whose children are in final states | crate | `interpret/machine.rs in_final` | W3C 417, `interpret_semantics::the_join_is_order_independent` |  |
| 3.13 | It MUST then select the transitions enabled by NULL | crate | `interpret/machine.rs advance` | `interpret_semantics::eventless_transition_fires_as_soon_as_its_state_is_entered`, W3C 419 |  |
| 3.13 | It MUST execute that set when it is not empty | crate | `interpret/machine.rs advance` | W3C 419 |  |
| 3.13 | Otherwise it MUST remove internal events until one enables a set | crate | `interpret/machine.rs advance` | W3C 421 |  |
| 3.13 | It MUST execute that set as a microstep | departure 1 | `interpret/machine.rs tick` | `interpret_semantics::an_eventless_cycle_is_refused_by_name_with_its_bound`, `interpret_semantics::the_bound_is_the_one_configured` | up to `max_microsteps` |
| 3.13 | After a macrostep it MUST execute the `<invoke>` handlers of the states entered in it, in document order | caller | `resolve ResolvedChart::invokes`, `interpret/mod.rs Microstep::entered` | W3C 422 |  |
| 3.13 | It MUST then remove external events until one enables a set | crate | `interpret/machine.rs step` | `interpret_semantics::an_event_nothing_matches_changes_nothing`, W3C 423 | one event per call; the caller holds the queue |
| 3.13 | It MUST execute that set as a microstep | crate | `interpret/machine.rs step` | `interpret_semantics::atomic_state_is_entered_and_left_by_a_plain_transition`, W3C 423 |  |
| 3.14 | Ids MUST be unique within the session | crate | `validate.rs`, `parse/xml.rs` | `validation_rules::semantic_rules_are_typed`, `validation_rules::repeated_data_ids_are_refused`, `w3c_subset::constraints_on_documents_that_no_reader_checks` | unique among states, among data, among sends and among invocations; an id shared between two of these kinds is not checked |
| 3.14 | MUST generate an id for a state that leaves it out, at load time | crate | `parse/xml.rs state_id_attr` | ids: `tests/ids/` |  |
| 3.14 | MUST generate an id for a `<send>` or `<invoke>` that leaves it out, each time it is executed | caller |  | W3C 225 |  |

## Section 4, executable content

| Section | Statement | Status | Code | Test | Note |
|---|---|---|---|---|---|
| 4.2.1 | `event` of `<raise>` is required | crate | `parse/xml.rs open_action` | `parser_hardening::every_typed_refusal_of_the_reader_has_a_case` | its form, an NMTOKEN, is checked by the untrusted readers alone |
| 4.2.2 | MUST place the raised event at the rear of the internal queue | crate | `interpret/machine.rs push_actions`, `enqueue` | `interpret_semantics::raised_event_is_consumed_inside_the_same_step`, W3C 144 |  |
| 4.3.1 | `cond` of `<if>` is required | crate | `parse/xml.rs open_action` | `type_shapes::an_if_without_cond_is_refused` |  |
| 4.3.2 | `<else>` MUST come after every `<elseif>` | crate | `parse/xml.rs` | `type_shapes::an_elseif_after_else_is_refused` |  |
| 4.3.2 | MUST execute the first partition whose `cond` is true | caller |  | W3C 147 |  |
| 4.3.2 | Otherwise MUST execute the `<else>` partition | caller |  | W3C 148 |  |
| 4.3.2 | Otherwise MUST NOT execute any of the content | caller |  | W3C 149 |  |
| 4.4.1 | `cond` of `<elseif>` is required | crate | `parse/xml.rs` | `type_shapes::an_if_without_cond_is_refused` |  |
| 4.6.2 | `array` and `item` of `<foreach>` are required | crate | `parse/xml.rs open_action` | `parser_hardening::a_foreach_or_cancel_without_its_required_attribute_is_refused` |  |
| 4.6.3 | MUST declare the `item` variable when it is new | caller |  | W3C 150 |  |
| 4.6.3 | MUST declare the `index` variable when it is new | caller |  | W3C 151 |  |
| 4.6.3 | An illegal `array` or `item` MUST end the block with `error.execution` | caller | `interpret/mod.rs Raised`, `Micro::skip` | W3C 152 |  |
| 4.6.3 | MUST act as if on a shallow copy of the collection | caller |  | W3C 525 |  |
| 4.6.3 | A change to the collection MUST NOT affect the iteration | caller |  | W3C 525 |  |
| 4.6.3 | MUST go from the first item to the last | caller |  | W3C 153 |  |
| 4.6.3 | MUST assign each item to the variable | caller |  | W3C 153 |  |
| 4.6.3 | MUST evaluate the child content after the assignment | caller |  | W3C 155 |  |
| 4.6.3 | MUST then proceed to the next item | caller |  | W3C 155 |  |
| 4.6.3 | An error in a child MUST end the `<foreach>` and its block | caller | `interpret/mod.rs Micro::skip` | W3C 156 |  |
| 4.7.3 | `<log>` MUST have no side effect on interpretation | caller | `interpret/content.rs` |  | the engines queue nothing for it |
| 4.8 | Executable content MUST NOT occur elsewhere than where it is allowed | crate | `parse/xml.rs` | `type_shapes::an_invoke_inside_executable_content_is_refused`, `parser_hardening::every_typed_refusal_of_the_reader_has_a_case` |  |
| 4.9 | MUST execute the elements of a block in document order | crate | `interpret/machine.rs push_actions` | `interpret_semantics::traces_match_the_actions_on_every_example`, W3C 158 | the order of the actions returned |
| 4.9 | After an error MUST NOT process the rest of the block | caller | `interpret/mod.rs Micro::skip` | `interpret_semantics::an_action_the_caller_skips_raises_no_event`, `codegen_differential::an_action_skipped_raises_nothing_and_an_event_between_two_keeps_its_place_in_both_engines`, W3C 159 |  |
| 4.10 | Platform content MUST NOT change state except by raising events | caller | `interpret/mod.rs Micro` |  | a caller has no way to change the configuration between `begin` and `resume` |
| 4.10 | Extensions MUST NOT be defined in the SCXML namespace | not checked | `parse/xml.rs` | `parser_hardening::unknown_scxml_element_in_executable_content_is_a_custom_action_in_both_forms` | an unknown SCXML element in content is kept as a custom action |

## Section 5, data model

| Section | Statement | Status | Code | Test | Note |
|---|---|---|---|---|---|
| 5.3.1 | `id` of `<data>` is required | crate | `parse/xml.rs` | `parser_hardening::data_id_declared_twice_is_refused_at_the_parse` | a missing one is `MissingAttribute` |
| 5.3.2 | `<data>` MUST NOT have both `src` and `expr` | crate | `parse/xml.rs` | `parser_hardening::inline_data_content_is_kept` |  |
| 5.3.2 | With either, it MUST NOT have children | crate | `parse/xml.rs` | `parser_hardening::inline_data_content_is_kept` |  |
| 5.3.2 | Values from the environment MUST replace those of top-level `<data>` | caller |  | W3C 276 |  |
| 5.3.2 | MUST evaluate `expr` at the time `binding` says and assign it | caller | `model/datamodel.rs`, `resolve ResolvedChart::binding` | W3C 550 |  |
| 5.3.2 | MUST fetch `src` at that time and assign it | caller |  |  |  |
| 5.3.2 | MUST assign child content at that time | caller |  | W3C 551 |  |
| 5.3.2 | A value that is not legal MUST raise `error.execution` and leave an empty element | caller | `interpret/mod.rs Micro::raise_before` | W3C 277 |  |
| 5.3.2 | Implementations SHOULD NOT assume predefined variables | crate |  |  | the crate defines none |
| 5.3.3 | Early binding MUST create and assign all data at initialization | caller |  | W3C 279 |  |
| 5.3.3 | Late binding MUST assign when the state is first entered, before its `<onentry>` | caller | `interpret/mod.rs Microstep::entered` | W3C 280, `w3c_conformance::data_is_bound_when_its_state_is_entered_only_in_a_document_that_binds_late` |  |
| 5.4.1 | `location` of `<assign>` is required | crate | `parse/xml.rs open_action` | `parser_hardening::assign_content_done_data_and_the_chart_script_are_read` |  |
| 5.4.2 | `<assign>` MUST have `expr` or children, not both | crate | `parse/xml.rs open_action` | `parser_hardening::both_of_a_pair_are_refused`, `w3c_subset::constraints_on_documents_that_no_reader_checks` | both are refused; neither is read as an empty `expr` |
| 5.4.2 | An invalid location or value MUST raise `error.execution` | caller |  | W3C 286, 487 |  |
| 5.4.2 | Otherwise MUST place the value at the location | caller |  | W3C 287 |  |
| 5.5.2 | `<donedata>` MUST have one `<content>` or one or more `<param>`, not both | crate | `parse/xml.rs donedata` | `parser_hardening::assign_content_done_data_and_the_chart_script_are_read`, `parser_hardening::both_of_a_pair_are_refused` |  |
| 5.5.2 | MUST evaluate it when `done` is generated and place it in `_event.data` | caller | `interpret/mod.rs Micro::raise_before` | `interpret_semantics::an_event_raised_between_two_actions_is_queued_at_its_place`, W3C 294 |  |
| 5.5.2 | Otherwise SHOULD return the data to the environment | caller | `resolve ResolvedChart` | `type_shapes::the_chart_script_and_done_data_reach_the_ir` |  |
| 5.6.2 | `<content>` MUST NOT have both `expr` and children | crate | `parse/xml.rs` | `parser_hardening::both_of_a_pair_are_refused` |  |
| 5.6.2 | MUST use the value of `expr` when it is present | caller |  | W3C 527 |  |
| 5.6.2 | An error in it MUST raise `error.execution` and give the empty string | caller | `interpret/mod.rs Micro::raise_before` | W3C 528 |  |
| 5.6.2 | Otherwise MUST use the children | caller |  | W3C 529 |  |
| 5.7.1 | `name` of `<param>` is required | crate | `parse/xml.rs` | `parser_hardening::every_typed_refusal_of_the_reader_has_a_case` |  |
| 5.7.1 | `<param>` MUST have either `expr` or `location`, not both | crate | `parse/xml.rs` | `parser_hardening::both_of_a_pair_are_refused` |  |
| 5.7.1 | An error in either MUST raise `error.execution` and drop the pair | caller | `interpret/mod.rs Micro::raise_before` | W3C 298, 343, 488 |  |
| 5.8.1 | `src` gives the location of the script | departure 10 | `parse/xml.rs script` | `parser_hardening::every_typed_refusal_of_the_reader_has_a_case` | refused |
| 5.8.2 | `<script>` MUST have `src` or child content, not both | departure 10 | `parse/xml.rs script` | `parser_hardening::every_typed_refusal_of_the_reader_has_a_case` | `src` is refused; an empty script is read |
| 5.8.2 | MUST download the script of `src` at load time | departure 10 | `parse/xml.rs script` | `parser_hardening::every_typed_refusal_of_the_reader_has_a_case` |  |
| 5.8.2 | MUST reject a document whose script cannot be downloaded | departure 10 | `parse/xml.rs script` | `parser_hardening::every_typed_refusal_of_the_reader_has_a_case` | every document with `src` is rejected |
| 5.8.2 | MUST evaluate a `<script>` child of `<scxml>` at load time | caller | `model Statechart::script` | `type_shapes::the_chart_script_and_done_data_reach_the_ir` |  |
| 5.8.2 | MUST evaluate every other `<script>` as executable content | caller |  | `w3c_subset::script_is_stored_as_a_descriptor` |  |
| 5.9 | Under late binding, data not yet loaded MUST behave as data that does not exist | caller |  |  |  |
| 5.9.1 | A condition that is no boolean, or fails, MUST count as false and raise `error.execution` | departure 2 | `interpret/machine.rs verdict` | W3C 309, 344, `interpret_semantics::the_default_limits_refuse_a_guard_error`, `interpret_semantics::a_guard_error_counts_as_false_and_queues_error_execution_in_the_standard_mode` | with `Limits::with_guard_errors_as_false(true)` |
| 5.9.1 | Every data model MUST support `In()` | crate | `interpret/mod.rs GuardContext` | `interpret_semantics::a_guard_context_tells_an_active_state_as_its_configuration_does`, W3C 310, 436 | `GuardContext` gives the caller's guard the active states |
| 5.9.1 | Conditions SHOULD NOT have side effects | caller |  |  |  |
| 5.9.2 | An invalid location MUST raise `error.execution` | caller |  | W3C 311 (fails: its document uses `event=".*"`, departure 8), 286 |  |
| 5.9.3 | An illegal value MUST raise `error.execution` | caller |  | W3C 312 (fails: its document uses `event=".*"`, departure 8), 487 |  |
| 5.9.4 | Errors found at run time MUST be raised where the expression is evaluated | caller | `interpret/mod.rs Raised`, `Micro::raise_before` | `interpret_semantics::an_event_raised_between_two_actions_is_queued_at_its_place` |  |
| 5.10 | MUST keep a protected part of the data model | caller |  |  |  |
| 5.10 | MUST provide the system variables | caller |  |  |  |
| 5.10 | `_event` MUST hold the name and the data of the current event | caller | `interpret/mod.rs Microstep::event` | W3C 342 |  |
| 5.10 | MUST bind `_event` when the event is taken and keep it until the next | caller | `interpret/mod.rs Microstep::event` | W3C 318 |  |
| 5.10 | MUST NOT bind `_event` before the first event | caller | `interpret/mod.rs Microstep::event` | W3C 319 |  |
| 5.10 | Data that cannot be translated MUST raise `error.execution` | caller |  |  |  |
| 5.10 | In this case MUST leave the data unbound | caller |  |  |  |
| 5.10 | MUST bind `_sessionid` at load time | caller |  | W3C 321 |  |
| 5.10 | MUST keep it until the session ends | caller |  | W3C 322 |  |
| 5.10 | MUST bind `_name` at load time to `name` of `<scxml>` | caller | `model Statechart::name` | W3C 323 |  |
| 5.10 | MUST keep it until the session ends | caller |  | W3C 324 |  |
| 5.10 | MUST bind `_ioprocessors` to the processors supported | caller |  | W3C 325 |  |
| 5.10 | MUST keep it until the session ends | caller |  | W3C 326 |  |
| 5.10 | Platform variables MUST stand under `_x` | caller |  |  |  |
| 5.10 | `<data>` MUST NOT have an id that begins with `_` | not checked |  | `w3c_subset::constraints_on_documents_that_no_reader_checks` |  |
| 5.10 | A change to a system variable MUST fail and raise `error.execution` | caller |  | W3C 329, 346 |  |
| 5.10.1 | MUST give every event the fields of the structure | caller |  |  | W3C 330 uses a construct the test-side caller does not write |
| 5.10.1 | MUST set `name` to the name of the event | caller |  | W3C 342 |  |
| 5.10.1 | MUST set `type` to platform, internal or external | caller |  | W3C 331 |  |
| 5.10.1 | `sendid`: MUST be the value the sender gave | caller |  | W3C 332 |  |
| 5.10.1 | `sendid`: MUST be the id of the `<send>` that failed, for its error event | caller |  | W3C 332 |  |
| 5.10.1 | `sendid`: otherwise MUST be blank | caller |  | W3C 333 |  |
| 5.10.1 | `origin`: SHOULD let the receiver answer an external event | caller |  | W3C 336 |  |
| 5.10.1 | `origin`: MUST be blank for internal and platform events | caller |  | W3C 335 |  |
| 5.10.1 | `origintype`: SHOULD let the receiver answer an external event | caller |  | W3C 336 |  |
| 5.10.1 | `origintype`: MUST be blank for internal and platform events | caller |  | W3C 337 |  |
| 5.10.1 | `invokeid`: MUST be the id of the invocation that raised the event | caller |  | W3C 338 |  |
| 5.10.1 | `invokeid`: otherwise MUST be blank | caller |  | W3C 339 |  |
| 5.10.1 | `data`: SHOULD be put in the form of the data model, and MUST NOT be changed otherwise | caller |  | W3C 176 |  |
| 5.10.1 | `data`: MUST be blank, with `error.execution`, when that is not possible | caller |  |  |  |

## Section 6, external communications

| Section | Statement | Status | Code | Test | Note |
|---|---|---|---|---|---|
| 6.2.2 | `event`, `target`, `type`, `id` and `delay` MUST NOT stand beside their expression forms | crate | `parse/xml.rs pair`, `send` | `parser_hardening::both_of_a_pair_are_refused` |  |
| 6.2.2 | MUST evaluate `eventexpr` with the `<send>` | caller |  | W3C 172 |  |
| 6.2.2 | MUST evaluate `targetexpr` with the `<send>` | caller |  | W3C 173 |  |
| 6.2.2 | MUST evaluate `typeexpr` with the `<send>` | caller |  | W3C 174 |  |
| 6.2.2 | MUST evaluate `delayexpr` with the `<send>` | caller |  | W3C 175 |  |
| 6.2.2 | `delay` is a CSS2 time | departure 9 | `validate.rs` | `w3c_subset::a_send_delay_is_a_css2_time_or_an_iso_8601_duration` | an ISO 8601 duration is accepted too |
| 6.2.2 | `delay` and `delayexpr` must not occur with the target `_internal` | not checked | `interpret/content.rs` | `w3c_subset::constraints_on_documents_that_no_reader_checks`, `interpret_semantics::a_delayed_or_external_send_is_not_queued` | the engines leave such a send to the caller |
| 6.2.2 | `namelist` must not occur with `<content>` | crate | `parse/xml.rs send` | `parser_hardening::both_of_a_pair_are_refused` |  |
| 6.2.3 | MUST evaluate `<param>` with the `<send>` and pass its data with the message | caller |  | W3C 176 |  |
| 6.2.3 | MUST evaluate `<content>` with the `<send>` and pass its data with the message | caller |  |  | W3C 179 has both `event` and `<content>`, which this section forbids |
| 6.2.3 | Exactly one of `event`, `eventexpr` and `<content>` MUST be given | crate | `parse/xml.rs send` | `type_shapes::a_send_without_an_event_is_refused`, `parser_hardening::both_of_a_pair_are_refused` |  |
| 6.2.3 | `namelist` and `<param>` MUST NOT stand beside `<content>` | crate | `parse/xml.rs send` | `parser_hardening::both_of_a_pair_are_refused` |  |
| 6.2.3 | MUST include every attribute and value, repeats too | caller | `model SendMessage` | `parser_hardening::a_send_is_read_attribute_for_attribute` | the model keeps each in order; W3C 178 is judged by hand |
| 6.2.3 | MUST store a generated id in `idlocation` | caller |  | W3C 183 |  |
| 6.2.3 | MUST read `delay` and `delayexpr` as a time | caller |  | W3C 185, `w3c_conformance::a_delay_is_read_as_a_css2_time` |  |
| 6.2.3 | MUST dispatch only when the delay has elapsed | caller |  | W3C 185 |  |
| 6.2.3 | MUST evaluate the arguments when `<send>` is evaluated, not at dispatch | caller |  | W3C 186 |  |
| 6.2.3 | An error in an argument MUST discard the message | caller |  | W3C 553 |  |
| 6.2.3 | A session that ends before the delay MUST discard the message | caller |  | W3C 187 |  |
| 6.2.4 | A target not supported or invalid MUST raise `error.execution` | caller |  | W3C 194 |  |
| 6.2.4 | A message that cannot be dispatched MUST raise `error.communication` | caller |  | W3C 521 |  |
| 6.2.5 | `type` names the method the processor MUST use | caller |  | W3C 174 |  |
| 6.2.5 | Without `type` and `typeexpr` MUST assume the SCXML Event I/O Processor | crate | `interpret/content.rs internal` | `interpret_semantics::an_internal_send_is_queued_like_a_raise`, W3C 189 | for a send to `#_internal`; the caller carries out the others (W3C 198) |
| 6.2.5 | A type not supported MUST raise `error.execution` | caller |  | W3C 199 |  |
| 6.2.5 | MUST support the SCXML Event I/O Processor | caller | `interpret/content.rs internal` | W3C 200 | the engines queue a send to `#_internal` |
| 6.2.5 | HTTP POST is optional; a processor that supports it must use the Basic HTTP type | caller |  |  |  |
| 6.2.5 | Other types SHOULD be the URI of their description | caller |  |  |  |
| 6.2.6 | MUST NOT alter the content of `<send>`, and MUST include it in the message | caller | `model SendMessage` | `parser_hardening::a_send_is_read_attribute_for_attribute`, W3C 205 |  |
| 6.3 | `<cancel>` MUST NOT affect events of another session | caller |  | W3C 207 |  |
| 6.3 | SHOULD make its best attempt to cancel every delayed event of the id | caller |  | W3C 208 |  |
| 6.3.1 | Exactly one of `sendid` and `sendidexpr` MUST be given | crate | `parse/xml.rs open_action` | `parser_hardening::both_of_a_pair_are_refused`, `parser_hardening::a_foreach_or_cancel_without_its_required_attribute_is_refused` |  |
| 6.3.1 | MUST evaluate `sendidexpr` with the `<cancel>` | caller |  | W3C 210 |  |
| 6.4.1 | `type`, `src` and `id` MUST NOT stand beside their expression forms, nor `src` beside `<content>`, nor `namelist` beside `<param>` | crate | `parse/xml.rs open_invoke`, `invoke_child` | `parser_hardening::both_of_a_pair_are_refused`, `parser_hardening::an_invoke_is_read_with_its_params_and_finalize` |  |
| 6.4.1 | `autoforward` is `true` or `false` | crate | `parse/xml.rs open_invoke` | `parser_hardening::an_invoke_is_read_with_its_params_and_finalize` |  |
| 6.4.1 | MUST evaluate `typeexpr` and `srcexpr` with the `<invoke>` | caller |  | W3C 215, 216 |  |
| 6.4.2 | MUST evaluate `<param>` and `<content>` with the `<invoke>` and pass the data to the service | caller |  | W3C 530, 554 |  |
| 6.4.2 | MUST support the SCXML type | caller |  | W3C 220 |  |
| 6.4.2 | SHOULD give other types the URI of their description | caller |  |  |  |
| 6.4.2 | `id` and `idlocation` MUST NOT both be given | crate | `parse/xml.rs open_invoke` | `parser_hardening::both_of_a_pair_are_refused` |  |
| 6.4.2 | MUST generate an id and store it in `idlocation` | caller |  | W3C 223 |  |
| 6.4.2 | The id MUST have the form `stateid.platformid`, unique in the session | caller |  | W3C 224, 225 |  |
| 6.4.2 | An error in an argument MUST end the element | caller |  | W3C 554 |  |
| 6.4.2 | Otherwise MUST start a new instance of the service | caller |  | W3C 226 |  |
| 6.4.2 | MUST keep the invokeid in every event the service returns | caller |  | W3C 228 |  |
| 6.4.2 | With `autoforward` MUST send the service a copy of every external event | caller |  | W3C 229 |  |
| 6.4.2 | The fields of the copy MUST have the same values | caller |  |  |  |
| 6.4.2 | MUST forward the event when it is taken from the external queue | caller |  |  |  |
| 6.4.2 | MUST execute the `<finalize>` of the invocation before its event is processed | caller |  | W3C 233 |  |
| 6.4.2 | MUST NOT execute the `<finalize>` of another invocation | caller |  | W3C 234 |  |
| 6.4.2 | The service MUST return `done.invoke.id` when it finishes | caller |  | W3C 235 |  |
| 6.4.2 | It MUST NOT generate an event after that | caller |  | W3C 236 |  |
| 6.4.2 | MUST cancel the service when the state is exited first | caller | `interpret/mod.rs Microstep::exited` | W3C 237 |  |
| 6.4.2 | The cancel MUST act as the last `<onexit>` handler of the state | caller | `interpret/mod.rs Microstep::exited` |  |  |
| 6.4.2 | The service MUST read `<content>` or `src` as markup to execute | caller |  | W3C 239 |  |
| 6.4.2 | It MUST read `<param>` or `namelist` as values for its data model | caller |  | W3C 240 |  |
| 6.4.2 | It MUST treat `<param>` and `namelist` alike | caller |  | W3C 241 |  |
| 6.4.2 | It MUST treat `src` and `<content>` alike | caller |  | W3C 242 |  |
| 6.4.3 | A `<param>` that names a top-level `<data>` of the invoked session MUST give its initial value | caller |  | W3C 243 |  |
| 6.4.3 | A `namelist` key that names one MUST do the same | caller |  | W3C 244 |  |
| 6.4.3 | A name that matches none MUST NOT be added | caller |  | W3C 245 |  |
| 6.4.3 | A top-level final state of the invoked session MUST place `done.invoke.id` on the external queue of the invoking one | caller |  | W3C 247 |  |
| 6.4.3 | A cancelled session MUST exit at the end of the next microstep | caller |  |  |  |
| 6.4.3 | It MUST run the `<onexit>` of its active states and MUST NOT generate `done.invoke.id` | caller |  |  |  |
| 6.4.3 | Its later events MUST be ignored | caller |  |  |  |
| 6.4.3 | They MUST NOT enter the external queue | caller |  | W3C 252 |  |
| 6.4.3 | MUST support the SCXML Event I/O Processor between the two sessions | caller |  | W3C 253 |  |
| 6.5.2 | `<finalize>` MUST NOT raise events or invoke external actions | not checked |  | `w3c_subset::constraints_on_documents_that_no_reader_checks` |  |
| 6.5.2 | `<send>` and `<raise>` MUST NOT occur in it | not checked |  | `w3c_subset::constraints_on_documents_that_no_reader_checks` |  |
| 6.5.2 | MUST execute its content for each event of the invoked process | caller | `resolve ResolvedInvoke` | `type_shapes::finalize_content_is_interned`, W3C 233 |  |
| 6.5.2 | MUST execute it right before the event is taken | caller |  | W3C 233 |  |
| 6.5.2 | MUST NOT execute it at any other time | caller |  | W3C 234 |  |
| 6.5.2 | An empty `<finalize>` MUST update the data model for each event | departure 11 | `parse/xml.rs` | `w3c_subset::an_empty_finalize_reads_as_none` |  |
| 6.5.2 | It MUST update each `namelist` item and `<param>` with a `location` from the values returned | departure 11 | `parse/xml.rs` | `w3c_subset::an_empty_finalize_reads_as_none` |  |

## Appendix D, algorithm (informative)

| Section | Statement | Status | Code | Test | Note |
|---|---|---|---|---|---|
| D | Run to completion: an external event is taken only when the macrostep before it has ended | crate | `interpret/machine.rs step` | `interpret_semantics::a_step_of_k_microsteps_passes_with_bound_k_and_fails_with_k_minus_one` |  |
| D | An event returned must have a cause among the events provided | crate | `interpret/machine.rs` | simulator, `interpret_replay`: `interpret_replay::a_run_restored_at_every_step_of_an_example_finishes_as_the_uninterrupted_run` |  |
| D | The same events must always give the same behaviour | crate | `interpret/machine.rs` | `semantics_properties::the_determinism_property_notices_a_host_that_answers_by_call_count` |  |
| D | `<parallel>` must not introduce nondeterminism | crate | `interpret/machine.rs select` | `semantics_properties::the_determinism_property_notices_a_host_that_answers_by_call_count`, `interpret_semantics::the_join_is_order_independent` |  |
| D | The document must completely specify the behaviour | crate | `interpret/machine.rs` | `semantics_properties::the_transcription_and_the_interpreter_agree_on_a_history_row_below_its_parent` |  |
| D | Source states must be exited, then actions run, then target states entered, in lock step | crate | `interpret/machine.rs microstep` | W3C 404, 405, 406 |  |
| D | `interpret`: load, bind data, run the scripts, enter the initial states | caller | `interpret/machine.rs initial`, `begin_initial` | `semantics_properties::the_interpreter_runs_as_the_algorithm_does` | the first entry is the crate's; data, scripts and the external queue are the caller's |
| D | `mainEventLoop`: eventless transitions, then internal events, then one external event | crate | `interpret/machine.rs advance`, `step` | `semantics_properties::the_interpreter_runs_as_the_algorithm_does`, `semantics_properties::step_equals_the_begin_and_resume_loop` | the caller loops over external events, runs `<invoke>`, `<finalize>` and autoforward |
| D | `exitInterpreter`: run the `<onexit>` of the active states, innermost first | crate | `interpret/machine.rs exit_if_halted` | `interpret_semantics::reaching_a_final_state_runs_its_exit_last_and_names_it` | `done.invoke` is the caller's |
| D | `selectEventlessTransitions`, `selectTransitions`: the first enabled transition of each atomic state or its nearest ancestor | crate | `interpret/machine.rs select`, `choose` | `semantics_properties::the_interpreter_runs_as_the_algorithm_does` |  |
| D | `removeConflictingTransitions`: a descendant source preempts, else the earlier transition stays | crate | `interpret/machine.rs remove_conflicting` | `semantics_properties::the_interpreter_runs_as_the_algorithm_does`, `semantics_properties::the_run_comparison_notices_an_oracle_that_keeps_both_conflicting_transitions` |  |
| D | `microstep`: exit, execute, enter | crate | `interpret/machine.rs microstep` | `semantics_properties::the_interpreter_runs_as_the_algorithm_does` |  |
| D | `exitStates`: record history, run `<onexit>`, leave, in exit order | crate | `interpret/machine.rs microstep`, `record` | `semantics_properties::the_run_comparison_notices_an_oracle_that_exits_in_document_order`, `semantics_properties::the_history_comparison_notices_an_oracle_that_records_deep_history_as_shallow` |  |
| D | `computeExitSet`: the active descendants of the domain | crate | `interpret/machine.rs exit_set` | `semantics_properties::the_interpreter_runs_as_the_algorithm_does` |  |
| D | `executeTransitionContent`: the content of each transition, in the order given | differs 6 | `interpret/machine.rs microstep` | `interpret_semantics::the_content_runs_in_document_order_where_the_outer_transition_is_selected_first` |  |
| D | `enterStates`: enter, run `<onentry>`, `<initial>` and default history content, generate `done.state` | differs 2, 3 | `interpret/machine.rs enter_states`, `in_final` | `interpret_semantics::two_history_states_of_one_parent_each_run_their_default_content`, `interpret_semantics::a_parallel_state_of_one_region_completes_when_its_parallel_region_does` |  |
| D | `computeEntrySet`: the targets, their descendants and the ancestors below the domain | differs 1, 4, 5 | `interpret/machine.rs Entry walk`, `resolve/entry_exit.rs` | `interpret_semantics::a_history_row_below_the_domain_enters_no_state_between_the_domain_and_the_parent`, `semantics_properties::the_transcription_takes_the_domain_before_the_exits_as_the_interpreter_does` |  |
| D | `addDescendantStatesToEnter`: history by record or default, compound by initial, parallel by every region | differs 1, 5 | `interpret/machine.rs substitute`, `descend`, `regions` | `interpret_semantics::a_history_row_enters_no_state_outside_its_domain`, `interpret_semantics::two_history_states_whose_defaults_enter_two_regions_complete_the_parallel_state_once` |  |
| D | `addAncestorStatesToEnter`: the ancestors up to the domain, a parallel one with its other regions | crate | `interpret/machine.rs regions` | `interpret_semantics::a_history_default_deep_in_one_region_leaves_the_other_region_as_it_is`, `semantics_properties::the_interpreter_runs_as_the_algorithm_does` |  |
| D | `isInFinalState`: a compound state by a final child, a parallel one by every child | crate | `interpret/machine.rs in_final` | `interpret_semantics::a_parallel_state_of_one_region_completes_when_its_region_is_final` |  |
| D | `getTransitionDomain`: none without targets, the source of an internal transition into it, else the LCCA | differs 4 | `resolve/entry_exit.rs`, `interpret/domain.rs` | `ir_entry_exit::entry_exit_internal_to_descendant_keeps_source`, `interpret_semantics::a_history_row_inside_a_parallel_state_of_one_region_takes_its_domain_before_the_exits` |  |
| D | `findLCCA`: the nearest compound ancestor that holds every state | crate | `resolve/entry_exit.rs` | `ir_entry_exit::entry_exit_lcca_is_nearest_common_compound_ancestor` |  |
| D | `getEffectiveTargetStates`: a history state stands for its record or its default | crate | `interpret/domain.rs effective_span` | `interpret_semantics::a_transition_into_a_history_with_no_record_takes_the_domain_of_its_default` |  |
