//! The state graph of a resolved chart, read against the resolved chart
//! itself.

// Public, so that the items this file does not use are not dead code here:
// the examples of `examples/` and the chart of every form.
#[path = "common/examples.rs"]
pub mod examples;

// Public for the same reason: the hostile resolved charts and their refusals.
#[path = "common/hostile_ir.rs"]
pub mod hostile_ir;

// Public for the same reason: the validator of the JSON schemas.
#[path = "common/json_schema.rs"]
pub mod json_schema;

// Public for the same reason: the generator of valid charts, which calls
// `validate`.
#[path = "common/chart_gen.rs"]
pub mod chart_gen;

use std::collections::HashMap;

use compact_str::CompactString;
use hostile_ir::Tier;
use scxml::export::graph::{
    GraphHistoryDefault, STATE_GRAPH_SCHEMA, StateGraph, state_graph, state_graph_with,
};
use scxml::resolve::{HistoryDefaultTargets, IrError};
use scxml::{
    Depth, EventDescriptor, IsoDuration, ResolveLimits, ResolvedChart, State, StateId, StateKind,
    Statechart, Transition, TransitionType, parse_xml, resolve, resolve_with,
};
use serde_json::{Value, json};

// ── Helpers ────────────────────────────────────────────────────────────────

/// The ids of the states at `at` in `ir`.
fn names(ir: &ResolvedChart, at: &[StateId]) -> Vec<CompactString> {
    at.iter().map(|s| ir.states[s.index()].id.clone()).collect()
}

/// The graph of `ir`, which must be built.
fn graph_of(ir: &ResolvedChart) -> StateGraph {
    state_graph(ir).unwrap_or_else(|e| panic!("the graph is refused: {e}"))
}

/// The chart `xml`, parsed and resolved.
fn resolved(xml: &str) -> ResolvedChart {
    let chart = parse_xml(xml).unwrap_or_else(|e| panic!("the chart does not parse: {e}"));
    resolve(&chart).unwrap_or_else(|e| panic!("the chart does not resolve: {e}"))
}

/// `body` inside an `<scxml>` element.
fn scxml(attributes: &str, body: &str) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0"{attributes}>{body}</scxml>"#
    )
}

/// The node named `id` in `graph`.
fn node<'g>(graph: &'g StateGraph, id: &str) -> &'g scxml::export::graph::GraphNode {
    graph
        .nodes
        .iter()
        .find(|n| n.id == id)
        .unwrap_or_else(|| panic!("no node {id}"))
}

/// Whether the state at `at` in `ir` is a history state.
fn is_history(ir: &ResolvedChart, at: StateId) -> bool {
    matches!(ir.states[at.index()].kind, StateKind::History(_))
}

/// The default of the history state `state` as the graph should list it.
fn history_default_of(
    ir: &ResolvedChart,
    state: &scxml::ResolvedState,
) -> Option<GraphHistoryDefault> {
    state.history_default.as_ref().map(|d| match &d.targets {
        HistoryDefaultTargets::Written { targets, .. } => GraphHistoryDefault::Written {
            targets: names(ir, targets),
        },
        HistoryDefaultTargets::ParentsDefault => GraphHistoryDefault::ParentsDefault,
    })
}

/// What a child of the state at `p` whose default is its parent's enters,
/// by a rule of this file's own: a compound state's initial states, or its
/// first child that is not a history state when they name a history state;
/// every child of a parallel state that is not a history state; empty when
/// no child's default is its parent's.
fn reference_default_for_history(ir: &ResolvedChart, p: usize) -> Vec<CompactString> {
    let state = &ir.states[p];
    let takes_parents = state.children.iter().any(|c| {
        matches!(
            ir.states[c.index()]
                .history_default
                .as_ref()
                .map(|d| &d.targets),
            Some(HistoryDefaultTargets::ParentsDefault)
        )
    });
    if !takes_parents {
        return Vec::new();
    }
    let real: Vec<StateId> = state
        .children
        .iter()
        .copied()
        .filter(|&c| !is_history(ir, c))
        .collect();
    match state.kind {
        StateKind::Compound if state.initial.iter().any(|&i| is_history(ir, i)) => {
            names(ir, &real[..1])
        }
        StateKind::Compound => names(ir, &state.initial),
        StateKind::Parallel => names(ir, &real),
        _ => Vec::new(),
    }
}

/// The graph read against the resolved chart field by field: the same
/// number of nodes and edges, node `i` against state `i`, edge `j` against
/// transition `j`, and the chart's first states.
fn assert_reads(ir: &ResolvedChart, graph: &StateGraph) {
    assert_eq!(graph.nodes.len(), ir.states.len(), "one node per state");
    assert_eq!(
        graph.edges.len(),
        ir.transitions.len(),
        "one edge per transition"
    );
    assert_eq!(graph.initial, names(ir, &ir.initial), "the first states");
    for (i, (state, node)) in ir.states.iter().zip(&graph.nodes).enumerate() {
        assert_eq!(node.id, state.id, "node {i}");
        assert_eq!(node.kind, state.kind, "the kind of {}", state.id);
        assert_eq!(
            node.parent,
            state.parent.map(|p| ir.states[p.index()].id.clone()),
            "the parent of {}",
            state.id
        );
        assert_eq!(node.depth, state.depth, "the depth of {}", state.id);
        assert_eq!(
            node.initial,
            names(ir, &state.initial),
            "the default states of {}",
            state.id
        );
        assert_eq!(
            node.history_default,
            history_default_of(ir, state),
            "the history default of {}",
            state.id
        );
        assert_eq!(
            node.default_for_history,
            reference_default_for_history(ir, i),
            "the default of the history children of {}",
            state.id
        );
    }
    for (j, (transition, edge)) in ir.transitions.iter().zip(&graph.edges).enumerate() {
        assert_eq!(
            edge.source,
            ir.states[transition.source.index()].id,
            "edge {j}"
        );
        assert_eq!(
            edge.targets,
            names(ir, &transition.targets),
            "the targets of edge {j}"
        );
        assert_eq!(edge.descriptors, transition.descriptors, "edge {j}");
        assert_eq!(
            edge.guard.as_deref(),
            transition.guard_id.and_then(|g| ir.guard(g)),
            "the guard of edge {j}"
        );
        assert_eq!(edge.delay, transition.delay, "edge {j}");
        assert_eq!(edge.quorum, transition.quorum, "edge {j}");
        assert_eq!(edge.transition_type, transition.transition_type, "edge {j}");
    }
}

/// Every example and the chart of every form, resolved, by name.
fn every_chart() -> Vec<(String, ResolvedChart)> {
    let mut charts = examples::all_resolved();
    let every_form = resolve(&examples::every_form()).expect("the chart of every form resolves");
    charts.push(("every form".to_owned(), every_form));
    charts
}

/// A chain of compound states `s0` down to the atomic `s<depth>`, whose
/// deepest state lies at `depth`, resolved under a depth limit of `depth`.
fn chain(depth: usize) -> (ResolvedChart, ResolveLimits) {
    let mut state = State::atomic(format!("s{depth}"));
    for level in (0..depth).rev() {
        state = State::compound(format!("s{level}"), format!("s{}", level + 1), vec![state]);
    }
    let limits = ResolveLimits::default()
        .with_max_depth(Depth::new(depth).expect("a depth within the ceiling"));
    let ir = resolve_with(&Statechart::new("s0", vec![state]), &limits)
        .unwrap_or_else(|e| panic!("the chain does not resolve: {e}"));
    (ir, limits)
}

// ── Nodes and edges ────────────────────────────────────────────────────────

#[test]
fn every_example_graphs_as_its_resolved_chart_reads() {
    for (name, ir) in examples::all_resolved() {
        let graph = state_graph(&ir).unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_reads(&ir, &graph);
    }
}

#[test]
fn the_chart_of_every_form_graphs_as_its_resolved_chart_reads() {
    let ir = resolve(&examples::every_form()).expect("the chart of every form resolves");
    assert_reads(&ir, &graph_of(&ir));
}

#[test]
fn every_generated_chart_graphs_as_its_resolved_chart_reads() {
    use proptest::prelude::*;
    use proptest::test_runner::{Config, TestRunner};
    use std::sync::atomic::{AtomicUsize, Ordering};

    let resolved = AtomicUsize::new(0);
    let refused = AtomicUsize::new(0);
    let mut runner = TestRunner::new(Config {
        max_global_rejects: 10_000,
        ..Config::default()
    });
    runner
        .run(&chart_gen::arb_chart(), |chart| {
            let Ok(ir) = resolve(&chart) else {
                refused.fetch_add(1, Ordering::Relaxed);
                return Ok(());
            };
            resolved.fetch_add(1, Ordering::Relaxed);
            let graph = state_graph(&ir);
            prop_assert!(graph.is_ok(), "{:?}", graph);
            let graph = graph.unwrap();
            assert_reads(&ir, &graph);
            let at: HashMap<&str, usize> = graph
                .nodes
                .iter()
                .enumerate()
                .map(|(i, n)| (n.id.as_str(), i))
                .collect();
            for (i, n) in graph.nodes.iter().enumerate() {
                if let Some(p) = &n.parent {
                    prop_assert!(at[p.as_str()] < i, "{} comes before its parent", n.id);
                }
            }
            prop_assert!(
                listed(&graph) <= bound(&ir),
                "the graph is linear in the IR"
            );
            Ok(())
        })
        .unwrap();
    let (resolved, refused) = (resolved.into_inner(), refused.into_inner());
    eprintln!("generated charts: {resolved} resolved, {refused} refused");
    assert!(resolved > refused, "population: more than half resolve");
}

/// The state ids the lists of `graph` hold together: the first states, the
/// default states and history defaults of every node, and every edge's
/// targets.
fn listed(graph: &StateGraph) -> usize {
    graph.initial.len()
        + graph.nodes.iter().map(|n| n.initial.len()).sum::<usize>()
        + history_ids(graph)
        + graph.edges.iter().map(|e| e.targets.len()).sum::<usize>()
}

/// The state ids the lists of `ir` that the graph reads hold together, and
/// one per state: the chart's initial list, every state's, every
/// transition's targets and every written history target.
fn bound(ir: &ResolvedChart) -> usize {
    let written: usize = ir
        .states
        .iter()
        .filter_map(|s| s.history_default.as_ref())
        .map(|d| match &d.targets {
            HistoryDefaultTargets::Written { targets, .. } => targets.len(),
            HistoryDefaultTargets::ParentsDefault => 0,
        })
        .sum();
    ir.initial.len()
        + ir.states.iter().map(|s| s.initial.len()).sum::<usize>()
        + ir.transitions
            .iter()
            .map(|t| t.targets.len())
            .sum::<usize>()
        + written
        + ir.states.len()
}

#[test]
fn every_parent_comes_before_its_children() {
    for (name, ir) in every_chart() {
        let graph = graph_of(&ir);
        let at: HashMap<&str, usize> = graph
            .nodes
            .iter()
            .enumerate()
            .map(|(i, n)| (n.id.as_str(), i))
            .collect();
        let mut children: Vec<Vec<CompactString>> = vec![Vec::new(); graph.nodes.len()];
        for (i, n) in graph.nodes.iter().enumerate() {
            if let Some(p) = &n.parent {
                let p = at[p.as_str()];
                assert!(p < i, "{name}: {} comes before its parent", n.id);
                children[p].push(n.id.clone());
            }
        }
        for (i, state) in ir.states.iter().enumerate() {
            assert_eq!(
                children[i],
                names(&ir, &state.children),
                "{name}: the children of {} in order",
                state.id
            );
        }
    }
}

#[test]
fn a_chart_without_an_initial_enters_its_first_state() {
    let ir = resolved(&scxml("", r#"<state id="a"/><state id="b"/>"#));
    assert_eq!(graph_of(&ir).initial, ["a"]);
}

#[test]
fn a_compound_state_without_an_initial_enters_its_first_child_that_is_not_a_history_state() {
    let ir = resolved(&scxml(
        "",
        r#"<state id="p"><history id="h"/><state id="x"/><state id="y"/></state>
           <state id="outer" initial="leaf"><state id="mid"><state id="leaf"/></state><state id="other"/></state>"#,
    ));
    let graph = graph_of(&ir);
    assert_eq!(node(&graph, "p").initial, ["x"]);
    assert_eq!(node(&graph, "outer").initial, ["leaf"], "as declared");
    assert_eq!(node(&graph, "mid").initial, ["leaf"]);
    assert!(node(&graph, "x").initial.is_empty(), "an atomic state");
}

#[test]
fn a_transition_to_two_targets_is_one_edge() {
    let ir = resolved(&scxml(
        r#" initial="s""#,
        r#"<state id="s"><transition event="go" target="b2 a2"/></state>
           <parallel id="p">
             <state id="r1"><state id="a1"/><state id="a2"/></state>
             <state id="r2"><state id="b1"/><state id="b2"/></state>
           </parallel>"#,
    ));
    let graph = graph_of(&ir);
    assert_eq!(graph.edges.len(), 1);
    assert_eq!(graph.edges[0].source, "s");
    assert_eq!(graph.edges[0].targets, ["a2", "b2"], "in document order");
}

#[test]
fn a_transition_without_a_target_is_an_edge_with_no_target() {
    let ir = resolved(&scxml(
        "",
        r#"<state id="a"><transition event="tick"/></state>"#,
    ));
    let graph = graph_of(&ir);
    assert_eq!(graph.edges.len(), 1);
    assert_eq!(graph.edges[0].source, "a");
    assert!(graph.edges[0].targets.is_empty());
}

#[test]
fn event_descriptors_are_listed_as_the_resolved_chart_lists_them() {
    let ir = resolved(&scxml(
        "",
        r#"<state id="a">
             <transition event="b a.* a.c" target="b"/>
             <transition event="* x" target="b"/>
             <transition target="b"/>
           </state>
           <state id="b"/>"#,
    ));
    let graph = graph_of(&ir);
    let descriptors: Vec<&[EventDescriptor]> = graph
        .edges
        .iter()
        .map(|e| e.descriptors.as_slice())
        .collect();
    assert_eq!(
        descriptors,
        [
            &[
                EventDescriptor::Prefix("a".into()),
                EventDescriptor::Prefix("b".into())
            ][..],
            &[EventDescriptor::Any][..],
            &[][..],
        ]
    );
}

#[test]
fn guard_delay_quorum_and_type_are_fields_of_their_own() {
    let timed = Transition::new("go", "c")
        .with_guard("  ready ")
        .with_delay("PT1.5S")
        .with_quorum(2)
        .internal();
    let blank = Transition::new("stop", "c").with_guard("   ");
    let mut p = State::compound("p", "c", vec![State::atomic("c")]);
    p.transitions = vec![timed, blank];
    let ir = resolve(&Statechart::new("p", vec![p])).expect("the chart resolves");
    let graph = graph_of(&ir);
    let (timed, blank) = (&graph.edges[0], &graph.edges[1]);
    assert_eq!(timed.guard.as_deref(), Some("ready"));
    assert_eq!(blank.guard, None, "a blank guard is no guard");
    let delay = timed.delay.expect("a delay");
    assert_eq!(Some(delay), IsoDuration::parse("PT1.5S").ok());
    assert_eq!((delay.seconds(), delay.nanos()), (1, 500_000_000));
    assert_eq!(blank.delay, None);
    assert_eq!(timed.quorum, Some(2));
    assert_eq!(blank.quorum, None);
    assert_eq!(timed.transition_type, TransitionType::Internal);
    assert_eq!(blank.transition_type, TransitionType::External);
}

#[test]
fn the_graph_refuses_what_the_structural_check_refuses() {
    let rows = hostile_ir::hostile();
    assert!(
        rows.iter().any(|r| r.tier == Tier::Structural)
            && rows.iter().any(|r| r.tier == Tier::Full),
        "population: rows of both tiers"
    );
    for row in rows {
        match row.tier {
            Tier::Structural => {
                assert_eq!(state_graph(&row.chart), Err(row.refusal), "{}", row.what);
            }
            Tier::Full => {
                let graph = state_graph(&row.chart);
                assert!(graph.is_ok(), "{}: drawn as stored: {graph:?}", row.what);
            }
        }
    }
}

#[test]
fn a_chart_deeper_than_the_default_limit_graphs_under_its_own_limit() {
    let (ir, limits) = chain(100);
    assert!(
        matches!(state_graph(&ir), Err(IrError::TooDeep { .. })),
        "the default limit refuses it"
    );
    let graph = state_graph_with(&ir, &limits).expect("its own limit admits it");
    assert_eq!(graph.nodes.len(), 101);
    assert_reads(&ir, &graph);
}

// ── History defaults ───────────────────────────────────────────────────────

/// The state ids every node's history default and default for its history
/// children list together.
fn history_ids(graph: &StateGraph) -> usize {
    graph
        .nodes
        .iter()
        .map(|n| {
            let written = match &n.history_default {
                Some(GraphHistoryDefault::Written { targets }) => targets.len(),
                Some(GraphHistoryDefault::ParentsDefault) | None => 0,
            };
            written + n.default_for_history.len()
        })
        .sum()
}

#[test]
fn a_history_state_that_writes_a_transition_enters_its_targets() {
    let ir = resolved(&scxml(
        "",
        r#"<state id="p" initial="a">
             <history id="h"><transition target="b"/></history>
             <state id="a"/><state id="b"/>
           </state>"#,
    ));
    let graph = graph_of(&ir);
    assert_eq!(
        node(&graph, "h").history_default,
        Some(GraphHistoryDefault::Written {
            targets: vec!["b".into()]
        })
    );
    assert!(node(&graph, "p").default_for_history.is_empty());
    assert_eq!(
        node(&graph, "a").history_default,
        None,
        "not a history state"
    );
    assert_reads(&ir, &graph);
}

#[test]
fn a_history_state_that_writes_no_transition_takes_its_parents_default() {
    let ir = resolved(&scxml(
        "",
        r#"<state id="p" initial="b"><history id="h"/><state id="a"/><state id="b"/></state>"#,
    ));
    let graph = graph_of(&ir);
    assert_eq!(
        node(&graph, "h").history_default,
        Some(GraphHistoryDefault::ParentsDefault)
    );
    assert_eq!(node(&graph, "p").default_for_history, ["b"]);
    assert_reads(&ir, &graph);
}

#[test]
fn a_history_child_of_a_parallel_state_takes_every_region() {
    let ir = resolved(&scxml(
        "",
        r#"<parallel id="q"><history id="h" type="deep"/><state id="r1"/><state id="r2"/></parallel>"#,
    ));
    let graph = graph_of(&ir);
    assert_eq!(
        node(&graph, "h").history_default,
        Some(GraphHistoryDefault::ParentsDefault)
    );
    assert_eq!(node(&graph, "q").default_for_history, ["r1", "r2"]);
    assert_reads(&ir, &graph);
}

#[test]
fn a_history_child_beside_an_initial_that_names_a_history_state_takes_the_first_other_child() {
    let ir = resolved(&scxml(
        "",
        r#"<state id="p" initial="h0"><history id="h0"/><state id="x"/><state id="y"/></state>"#,
    ));
    let graph = graph_of(&ir);
    assert_eq!(node(&graph, "p").initial, ["h0"]);
    assert_eq!(node(&graph, "p").default_for_history, ["x"]);
    assert_reads(&ir, &graph);
}

/// `xml`, read by `parse_untrusted` at the default limits and resolved.
fn untrusted(xml: &str) -> ResolvedChart {
    use scxml::sanitize::{InputLimits, parse_untrusted};
    let chart = parse_untrusted(xml, &InputLimits::default()).expect("the chart reads");
    resolve(&chart).expect("the chart resolves")
}

/// A parallel state of 2,000 regions, each holding a final state, with
/// 3,000 history children that write no transition, resolved.
fn shared_history_chart() -> ResolvedChart {
    let mut shared = String::from(r#"<parallel id="p">"#);
    for i in 0..3_000 {
        shared.push_str(&format!(r#"<history id="h{i}"/>"#));
    }
    for i in 0..2_000 {
        shared.push_str(&format!(r#"<state id="r{i}"><final id="f{i}"/></state>"#));
    }
    shared.push_str("</parallel>");
    untrusted(&scxml(r#" initial="p""#, &shared))
}

/// The compound state `p`, whose initial names the first of its 3,000
/// history children, none of which writes a transition, beside the parallel
/// state `a` of 2,000 regions, each holding a final state, resolved.
fn substituted_history_chart() -> ResolvedChart {
    let mut substituted = String::from(r#"<state id="p" initial="h0">"#);
    for i in 0..3_000 {
        substituted.push_str(&format!(r#"<history id="h{i}"/>"#));
    }
    substituted.push_str(r#"<parallel id="a">"#);
    for i in 0..2_000 {
        substituted.push_str(&format!(r#"<state id="r{i}"><final id="f{i}"/></state>"#));
    }
    substituted.push_str("</parallel></state>");
    untrusted(&scxml(r#" initial="p""#, &substituted))
}

#[test]
fn the_parents_default_is_listed_once_for_all_its_history_children() {
    let ir = shared_history_chart();
    let graph = graph_of(&ir);
    let bytes = serde_json::to_string(&graph)
        .expect("the graph writes")
        .len();
    eprintln!("the graph's JSON: {bytes} bytes");
    assert_eq!(history_ids(&graph), 2_000, "the regions, listed once");
    assert_reads(&ir, &graph);

    let ir = substituted_history_chart();
    let graph = graph_of(&ir);
    assert_eq!(history_ids(&graph), 1, "the first other child, listed once");
    assert_reads(&ir, &graph);
}

// ── The JSON form and its schema ───────────────────────────────────────────

/// The schema of the graph's JSON, parsed.
fn graph_schema() -> Value {
    serde_json::from_str(STATE_GRAPH_SCHEMA).expect("the schema is JSON")
}

/// The faults of the JSON of `graph` against the schema.
fn schema_errors(schema: &Value, graph: &StateGraph) -> Vec<String> {
    let doc = serde_json::to_value(graph).expect("the graph writes");
    json_schema::errors(schema, &doc)
}

#[test]
fn every_graph_matches_the_schema() {
    use proptest::test_runner::{Config, TestRunner};
    use std::sync::atomic::{AtomicUsize, Ordering};

    let schema = graph_schema();
    let mut charts = every_chart();
    charts.push(("shared history".to_owned(), shared_history_chart()));
    charts.push((
        "substituted history".to_owned(),
        substituted_history_chart(),
    ));
    for (name, ir) in &charts {
        assert_eq!(
            schema_errors(&schema, &graph_of(ir)),
            Vec::<String>::new(),
            "{name}"
        );
    }
    let checked = AtomicUsize::new(0);
    let mut runner = TestRunner::new(Config {
        cases: 256,
        max_global_rejects: 10_000,
        ..Config::default()
    });
    runner
        .run(&chart_gen::arb_chart(), |chart| {
            if let Ok(ir) = resolve(&chart) {
                checked.fetch_add(1, Ordering::Relaxed);
                let graph = graph_of(&ir);
                proptest::prop_assert_eq!(schema_errors(&schema, &graph), Vec::<String>::new());
            }
            Ok(())
        })
        .unwrap();
    let checked = checked.into_inner();
    eprintln!("generated graphs checked: {checked}");
    assert!(checked > 0, "population: some generated charts resolve");
}

#[test]
fn the_schema_names_its_layout_and_the_rule_by_which_the_form_evolves() {
    let schema = graph_schema();
    assert_eq!(
        schema["$id"],
        "https://github.com/GnomesOfZurich/scxml/schema/state-graph.layout-1.schema.json"
    );
    assert_eq!(schema["title"], "scxml StateGraph, layout 1");
    let description = schema["description"].as_str().expect("a description");
    for rule in [
        "layout 1",
        "each layout has one closed schema",
        "the schema of a released layout is never edited",
        "A field added, removed or retyped makes a new layout",
    ] {
        assert!(description.contains(rule), "the description states: {rule}");
    }
}

#[test]
fn the_schema_is_closed_at_every_level() {
    let schema = graph_schema();
    let mut objects = 0;
    let mut stack = vec![&schema];
    while let Some(v) = stack.pop() {
        match v {
            Value::Object(map) => {
                if let Some(Value::Object(properties)) = map.get("properties") {
                    objects += 1;
                    assert_eq!(
                        map.get("additionalProperties"),
                        Some(&Value::Bool(false)),
                        "closed: {v}"
                    );
                    let mut required: Vec<&str> = map
                        .get("required")
                        .and_then(Value::as_array)
                        .map(|r| r.iter().filter_map(Value::as_str).collect())
                        .unwrap_or_default();
                    let mut named: Vec<&str> = properties.keys().map(String::as_str).collect();
                    required.sort_unstable();
                    named.sort_unstable();
                    assert_eq!(required, named, "every property required: {v}");
                }
                stack.extend(map.values());
            }
            Value::Array(items) => stack.extend(items),
            _ => {}
        }
    }
    assert!(objects >= 6, "population: {objects} object schemas");
}

#[cfg(feature = "json")]
#[test]
fn the_schema_describes_the_shared_types_as_the_resolved_chart_schema_does() {
    let graph = graph_schema();
    let ir: Value = serde_json::from_str(scxml::RESOLVED_CHART_SCHEMA).expect("the IR schema");
    for name in [
        "state_kind",
        "history_kind",
        "event_descriptor",
        "duration",
        "index",
    ] {
        let copied = &graph["$defs"][name];
        assert!(!copied.is_null(), "the graph schema defines {name}");
        assert_eq!(copied, &ir["$defs"][name], "{name}");
    }
}

#[test]
fn a_graph_reads_back_from_its_json() {
    for (name, ir) in every_chart() {
        let graph = graph_of(&ir);
        let text = serde_json::to_string(&graph).expect("the graph writes");
        let back: StateGraph = serde_json::from_str(&text).expect("the graph reads back");
        assert_eq!(back, graph, "{name}");
    }
}

#[test]
fn the_json_of_an_edge_holds_each_part_as_a_field() {
    let timed = Transition::new("b a", "c")
        .with_guard("  ready ")
        .with_delay("PT1.5S")
        .with_quorum(2)
        .internal();
    let mut p = State::compound("p", "c", vec![State::atomic("c")]);
    p.transitions = vec![timed];
    let ir = resolve(&Statechart::new("p", vec![p])).expect("the chart resolves");
    let doc = serde_json::to_value(graph_of(&ir)).expect("the graph writes");
    assert_eq!(
        doc["edges"][0],
        json!({
            "source": "p",
            "targets": ["c"],
            "descriptors": [{ "prefix": "a" }, { "prefix": "b" }],
            "guard": "ready",
            "delay": {
                "years": 0,
                "months": 0,
                "weeks": 0,
                "days": 0,
                "hours": 0,
                "minutes": 0,
                "seconds": 1,
                "nanos": 500_000_000
            },
            "quorum": 2,
            "transition_type": "internal"
        })
    );
}

/// The deepest nesting of `v`, counted without recursion: 1 for a value
/// that holds no array or object.
fn nesting(v: &Value) -> usize {
    let mut deepest = 0;
    let mut stack = vec![(v, 1)];
    while let Some((v, depth)) = stack.pop() {
        deepest = deepest.max(depth);
        match v {
            Value::Object(map) => stack.extend(map.values().map(|x| (x, depth + 1))),
            Value::Array(items) => stack.extend(items.iter().map(|x| (x, depth + 1))),
            _ => {}
        }
    }
    deepest
}

#[test]
fn the_graph_json_nests_the_same_number_of_levels_at_any_depth() {
    let levels = |depth: usize| {
        let (ir, limits) = chain(depth);
        let graph = state_graph_with(&ir, &limits).expect("the chain graphs under its limit");
        assert_eq!(graph.nodes.len(), depth + 1);
        nesting(&serde_json::to_value(&graph).expect("the graph writes"))
    };
    assert_eq!(levels(1), levels(Depth::CEILING));
}
