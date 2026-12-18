//! Parse and validate all example SCXML files to ensure they stay valid.

#[path = "common/examples.rs"]
pub mod examples;

use scxml::{flatten, parse_xml, stats, validate};

#[cfg(feature = "xstate")]
use scxml::xstate::parse_xstate;

fn load_example(name: &str) -> String {
    std::fs::read_to_string(format!("examples/{name}")).unwrap()
}

#[test]
fn example_new_product_approval() {
    let xml = load_example("new_product_approval.scxml");
    let chart = parse_xml(&xml).unwrap();
    validate(&chart).unwrap();

    let s = stats(&chart);
    assert_eq!(s.total_states, 7);
    assert_eq!(s.final_states, 1);
    assert!(s.guarded_transitions > 0);
    assert!(s.deadline_transitions > 0);
    assert_eq!(chart.datamodel.items.len(), 3);

    // Quorum is parsed.
    let committee = &chart.states[4]; // committee_review
    assert_eq!(committee.transitions[0].quorum, Some(3));
}

#[test]
fn example_document_lifecycle() {
    let xml = load_example("document_lifecycle.scxml");
    let chart = parse_xml(&xml).unwrap();
    validate(&chart).unwrap();

    let s = stats(&chart);
    assert_eq!(s.total_states, 5);
    assert_eq!(s.final_states, 1);
}

#[test]
fn example_settlement() {
    let xml = load_example("settlement.scxml");
    let chart = parse_xml(&xml).unwrap();
    validate(&chart).unwrap();

    let s = stats(&chart);
    assert_eq!(s.total_states, 6);
    assert_eq!(s.deadline_transitions, 1);

    // Flatten produces correct counts.
    let (states, _transitions) = flatten::flatten(&chart);
    assert_eq!(states.len(), 6);
}

#[test]
fn example_parallel_checks() {
    let xml = load_example("parallel_checks.scxml");
    let chart = parse_xml(&xml).unwrap();
    validate(&chart).unwrap();

    let s = stats(&chart);
    assert_eq!(s.parallel_states, 1);
    assert_eq!(s.compound_states, 2); // credit_check + aml_check
    assert!(s.max_depth > 0);
}

#[test]
fn example_onboarding_approval() {
    let xml = load_example("onboarding_approval.scxml");
    let chart = parse_xml(&xml).unwrap();
    validate(&chart).unwrap();

    let s = stats(&chart);

    // Top-level: intake, parallel_checks, committee_review, approved, active, rejected
    // Inside parallel: kyc(3), credit(3), aml(4) compound states with children
    assert_eq!(s.parallel_states, 1);
    assert!(s.compound_states >= 3); // kyc, credit, aml
    assert!(s.final_states >= 2); // active + rejected + region finals
    assert!(s.guarded_transitions > 0);
    assert!(s.deadline_transitions > 0); // P14D timeout
    assert_eq!(chart.datamodel.items.len(), 2); // client_id, risk_rating

    // Parallel state has exit transitions (the join pattern).
    let parallel = chart.find_state("parallel_checks").unwrap();
    assert_eq!(parallel.kind, scxml::model::StateKind::Parallel);
    assert_eq!(parallel.children.len(), 3); // kyc, credit, aml
    assert!(
        parallel.transitions.len() >= 2,
        "parallel state should have exit transitions (checks_complete + checks_failed)"
    );

    // Committee review has quorum.
    let committee = chart.find_state("committee_review").unwrap();
    assert_eq!(committee.transitions[0].quorum, Some(2));
    assert_eq!(
        committee.transitions[0].guard.as_deref(),
        Some("approval.committee")
    );

    // Flatten includes all nested states.
    let (flat_states, flat_transitions) = flatten::flatten(&chart);
    assert!(flat_states.len() >= 16, "should flatten all nested states");
    assert!(
        flat_transitions.len() >= 10,
        "should flatten all transitions"
    );

    // DOT export includes the parallel subgraph.
    let dot = scxml::export::dot::to_dot(&chart);
    assert!(dot.contains("cluster_parallel_checks"));
    assert!(dot.contains("cluster_kyc"));
    assert!(dot.contains("cluster_credit"));
    assert!(dot.contains("cluster_aml"));

    // Mermaid export renders the parallel state.
    let mermaid = scxml::export::mermaid::to_mermaid(&chart);
    assert!(mermaid.contains("state parallel_checks"));
    assert!(mermaid.contains("--")); // parallel region separator

    // XML roundtrip preserves structure.
    let xml_out = scxml::export::xml::to_xml(&chart).unwrap();
    let chart2 = parse_xml(&xml_out).unwrap();
    validate(&chart2).unwrap();
    assert_eq!(
        chart.iter_all_states().count(),
        chart2.iter_all_states().count()
    );
}

#[test]
fn all_examples_produce_valid_dot() {
    for name in examples::names() {
        let xml = examples::text(&name);
        let chart = parse_xml(&xml).unwrap();
        let dot = scxml::export::dot::to_dot(&chart);
        assert!(
            dot.contains("digraph statechart"),
            "DOT missing header for {name}"
        );
        assert!(dot.contains("__start"), "DOT missing start node for {name}");
    }
}

/// Verify the XState JSON example matches the SCXML version structurally.
#[cfg(feature = "xstate")]
#[test]
fn example_document_lifecycle_xstate() {
    let json = load_example("document_lifecycle.xstate.json");
    let from_xstate = parse_xstate(&json).unwrap();
    validate(&from_xstate).unwrap();

    let xml = load_example("document_lifecycle.scxml");
    let from_scxml = parse_xml(&xml).unwrap();

    // Same structure.
    assert_eq!(from_xstate.states.len(), from_scxml.states.len());
    assert_eq!(from_xstate.initial, from_scxml.initial);

    let s = stats(&from_xstate);
    assert_eq!(s.total_states, 5);
    assert_eq!(s.final_states, 1);
}

/// Verify the XState JSON onboarding example matches the SCXML version.
#[cfg(feature = "xstate")]
#[test]
fn example_onboarding_approval_xstate() {
    let json = load_example("onboarding_approval.xstate.json");
    let from_xstate = parse_xstate(&json).unwrap();
    validate(&from_xstate).unwrap();

    let s = stats(&from_xstate);
    assert_eq!(s.parallel_states, 1);
    assert!(s.compound_states >= 3);
    assert!(s.final_states >= 2);

    // Parallel state has exit transitions.
    let parallel = from_xstate.find_state("parallel_checks").unwrap();
    assert_eq!(parallel.kind, scxml::model::StateKind::Parallel);
    assert_eq!(parallel.children.len(), 3);
    assert!(parallel.transitions.len() >= 2);
}

/// `resolve()` smoke + invariant check across every example.
///
/// Invariants any well-formed `ResolvedChart` must satisfy:
/// - Every source state appears in the resolved chart (preserves hierarchy)
/// - Every transition is listed by its source, and only by it
/// - The `events` catalog is sorted, deduplicated, and a superset of every
///   transition's `event`
/// - Top-level resolved states have `parent == None`; nested ones have `parent
///   == Some(..)`, a state before them that lists them as a child
/// - Every state of `initial` is a proper descendant, and a compound state
///   has one
#[test]
fn all_examples_resolve_with_valid_invariants() {
    use std::collections::HashSet;

    for name in examples::names() {
        let xml = examples::text(&name);
        let chart = parse_xml(&xml).unwrap();
        validate(&chart).unwrap();
        let resolved = scxml::resolve(&chart).unwrap();

        let source_state_count = chart.iter_all_states().count();
        assert_eq!(
            resolved.states.len(),
            source_state_count,
            "resolved chart drops or invents states for {name}"
        );

        let event_set: HashSet<&str> = resolved.events.iter().map(|e| e.as_str()).collect();

        // Event catalog sorted + deduplicated.
        let mut sorted = resolved.events.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(
            resolved.events, sorted,
            "events catalog not sorted+deduped for {name}"
        );

        for (index, state) in resolved.states.iter().enumerate() {
            for initial in &state.initial {
                let mut at = resolved.states[initial.index()].parent;
                while at.is_some_and(|p| p.index() != index) {
                    at = at.and_then(|p| resolved.states[p.index()].parent);
                }
                assert!(
                    at.is_some(),
                    "{name}: state {} enters {} by default, which is not below it",
                    state.id,
                    resolved.states[initial.index()].id
                );
            }
            if state.kind == scxml::StateKind::Compound {
                assert!(
                    !state.initial.is_empty(),
                    "{name}: {} has no initial",
                    state.id
                );
            }

            if state.depth == 0 {
                assert!(
                    state.parent.is_none(),
                    "{name}: depth-0 state {} has parent",
                    state.id
                );
            } else {
                let parent = state.parent.expect("a nested state has a parent");
                assert!(
                    parent.index() < index
                        && resolved.states[parent.index()]
                            .children
                            .iter()
                            .any(|c| c.index() == index),
                    "{name}: nested state {} has a parent that does not list it",
                    state.id
                );
            }

            for t in &state.transitions {
                assert_eq!(
                    resolved.transitions[t.index()].source.index(),
                    index,
                    "{name}: state {} lists a transition of another state",
                    state.id
                );
            }
        }
        let listed: usize = resolved.states.iter().map(|s| s.transitions.len()).sum();
        assert_eq!(listed, resolved.transitions.len(), "{name}: unlisted rows");
        let source_events: HashSet<&str> = chart
            .iter_all_states()
            .flat_map(|s| s.transitions.iter().filter_map(|t| t.event.as_deref()))
            .collect();
        assert!(
            source_events.is_subset(&event_set),
            "{name}: an event is missing from the catalog"
        );
    }
}

/// Pin the inheritance contract on the onboarding example: every descendant of
/// `parallel_checks` should inherit its `checks_complete` and `checks_failed`
/// exit transitions. This is the most semantically interesting `resolve()`
/// behavior: it makes implicit W3C inheritance explicit.
#[test]
fn onboarding_descendants_inherit_parallel_exit_transitions() {
    let xml = load_example("onboarding_approval.scxml");
    let chart = parse_xml(&xml).unwrap();
    let resolved = scxml::resolve(&chart).unwrap();

    // Every descendant of `parallel_checks` (kyc, credit, aml, and their
    // children) must have `checks_complete` and `checks_failed` in its
    // effective transitions, with `parallel_checks` as their source.
    let parallel = resolved
        .states
        .iter()
        .position(|s| s.id == "parallel_checks")
        .expect("the example has parallel_checks");
    let descendant_ids: Vec<&str> = resolved
        .states
        .iter()
        .filter(|s| {
            let mut cursor = s.parent;
            while let Some(p) = cursor {
                if p.index() == parallel {
                    return true;
                }
                cursor = resolved.states[p.index()].parent;
            }
            false
        })
        .map(|s| s.id.as_str())
        .collect();

    assert!(
        !descendant_ids.is_empty(),
        "no descendants found under parallel_checks"
    );

    for id in &descendant_ids {
        let at = resolved.states.iter().position(|s| s.id == *id).unwrap();
        let takes = |event: &str| {
            resolved
                .effective_transitions(scxml::StateId::new(at as u32))
                .map(|t| &resolved.transitions[t.index()])
                .any(|t| {
                    t.source.index() == parallel
                        && t.descriptors.iter().any(|d| d.name() == Some(event))
                })
        };
        let has_complete = takes("checks_complete");
        let has_failed = takes("checks_failed");
        assert!(
            has_complete,
            "descendant {id} missing inherited checks_complete from parallel_checks"
        );
        assert!(
            has_failed,
            "descendant {id} missing inherited checks_failed from parallel_checks"
        );
    }
}

#[test]
fn all_examples_roundtrip_xml() {
    for name in examples::names() {
        let xml = examples::text(&name);
        let chart = parse_xml(&xml).unwrap();
        let exported = scxml::export::xml::to_xml(&chart).unwrap();
        let chart2 = parse_xml(&exported).unwrap();
        validate(&chart2).unwrap();
        assert_eq!(
            chart.states.len(),
            chart2.states.len(),
            "state count mismatch after roundtrip for {name}"
        );
    }
}

/// The state kinds each example file holds, in the order compound, parallel,
/// history. The table in examples/README.md names a kind for a file only when
/// the file holds it; `examples_readme_names_only_kinds_the_files_hold`
/// reads the table and checks that.
const EXAMPLE_STATE_KINDS: [(&str, bool, bool, bool); 6] = [
    // (file, compound, parallel, history)
    ("document_lifecycle.scxml", false, false, false),
    ("history_modes.scxml", true, false, true),
    ("new_product_approval.scxml", false, false, false),
    ("onboarding_approval.scxml", true, true, false),
    ("parallel_checks.scxml", true, true, false),
    ("settlement.scxml", false, false, false),
];

#[test]
fn examples_contain_the_state_kinds_their_table_names() {
    use scxml::StateKind;

    let mut listed: Vec<&str> = EXAMPLE_STATE_KINDS.iter().map(|k| k.0).collect();
    listed.sort_unstable();
    let mut on_disk: Vec<String> = std::fs::read_dir("examples")
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|n| n.ends_with(".scxml"))
        .collect();
    on_disk.sort_unstable();
    assert_eq!(listed, on_disk, "every example file has a row in the list");

    for (file, compound, parallel, history) in EXAMPLE_STATE_KINDS {
        let chart = parse_xml(&load_example(file)).unwrap();
        let has = |want: fn(&StateKind) -> bool| chart.iter_all_states().any(|s| want(&s.kind));
        assert_eq!(
            has(|k| *k == StateKind::Compound),
            compound,
            "{file}: compound states"
        );
        assert_eq!(
            has(|k| *k == StateKind::Parallel),
            parallel,
            "{file}: parallel states"
        );
        assert_eq!(
            has(|k| matches!(k, StateKind::History(_))),
            history,
            "{file}: history states"
        );
        assert!(
            has(|k| *k == StateKind::Final),
            "{file}: every example ends in a final state"
        );
    }
}

/// The words of the "Key features" column of examples/README.md that name a
/// state kind, in the order compound, parallel, history. A cell names a kind
/// when it holds one of the kind's words, in any case.
const KIND_WORDS: [&[&str]; 3] = [
    &["compound", "nested hierarchy", "hierarchical"],
    &["parallel"],
    &["history"],
];

/// The rows of the table of SCXML definitions in examples/README.md: each
/// file and its "Key features" cell. Fails when the table cannot be read.
fn readme_rows() -> Vec<(String, String)> {
    let readme = std::fs::read_to_string("examples/README.md").expect("examples/README.md is read");
    let mut lines = readme.lines().map(str::trim);
    let header = lines
        .by_ref()
        .find(|l| l.starts_with('|') && l.contains("File") && l.contains("Key features"))
        .expect("examples/README.md holds a table with the columns File and Key features");
    let columns: Vec<&str> = header.trim_matches('|').split('|').map(str::trim).collect();
    let file_at = columns
        .iter()
        .position(|c| *c == "File")
        .expect("a File column");
    let features_at = columns
        .iter()
        .position(|c| *c == "Key features")
        .expect("a Key features column");
    let rule = lines.next().expect("the table has a rule under its header");
    assert!(
        rule.starts_with('|') && rule.chars().all(|c| matches!(c, '|' | '-' | ':' | ' ')),
        "the line under the header is not a table rule: {rule}"
    );
    let rows: Vec<(String, String)> = lines
        .take_while(|l| l.starts_with('|'))
        .map(|row| {
            let cells: Vec<&str> = row.trim_matches('|').split('|').map(str::trim).collect();
            assert_eq!(
                cells.len(),
                columns.len(),
                "a row with another number of cells: {row}"
            );
            (
                cells[file_at].trim_matches('`').to_string(),
                cells[features_at].to_lowercase(),
            )
        })
        .collect();
    assert!(
        !rows.is_empty(),
        "the table of examples/README.md has no row"
    );
    rows
}

#[test]
fn examples_readme_names_only_kinds_the_files_hold() {
    use scxml::StateKind;

    let rows = readme_rows();
    let mut in_table: Vec<&str> = rows.iter().map(|(file, _)| file.as_str()).collect();
    in_table.sort_unstable();
    let mut listed: Vec<&str> = EXAMPLE_STATE_KINDS.iter().map(|k| k.0).collect();
    listed.sort_unstable();
    assert_eq!(
        in_table, listed,
        "the table and the example files name the same files"
    );

    let mut wrong = Vec::new();
    for (file, features) in &rows {
        let chart = parse_xml(&load_example(file)).unwrap();
        let held = [
            chart
                .iter_all_states()
                .any(|s| s.kind == StateKind::Compound),
            chart
                .iter_all_states()
                .any(|s| s.kind == StateKind::Parallel),
            chart
                .iter_all_states()
                .any(|s| matches!(s.kind, StateKind::History(_))),
        ];
        for ((words, held), kind) in KIND_WORDS
            .iter()
            .zip(held)
            .zip(["compound", "parallel", "history"])
        {
            if words.iter().any(|w| features.contains(w)) && !held {
                wrong.push(format!(
                    "{file}: the table names {kind} states, the file holds none"
                ));
            }
        }
    }
    assert!(
        wrong.is_empty(),
        "examples/README.md disagrees with the files: {wrong:#?}"
    );
}
