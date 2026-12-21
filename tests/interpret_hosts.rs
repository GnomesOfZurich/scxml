//! What a host or a protocol checker reads from the interpreter: the bounded
//! graph of the configurations a chart can reach, and the guard verdicts a
//! step relied on, recorded through the caller's evaluator.
#![cfg(feature = "interpret")]

#[path = "common/chart_gen.rs"]
pub mod chart_gen;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::Mutex;

use proptest::strategy::{Strategy, ValueTree};
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use scxml::interpret::{
    Configuration, ConfigurationGraph, Env, Event, GuardContext, GuardError, GuardEvaluator,
    Machine, ReachLimits, StepResult, configuration_graph, reachable,
};
use scxml::{GuardId, ResolvedChart, StateId, Statechart, TransitionId, parse_xml, resolve};

const EXAMPLES: [&str; 6] = [
    "document_lifecycle.scxml",
    "history_modes.scxml",
    "new_product_approval.scxml",
    "onboarding_approval.scxml",
    "parallel_checks.scxml",
    "settlement.scxml",
];

fn example(file: &str) -> Statechart {
    let path = format!("{}/examples/{file}", env!("CARGO_MANIFEST_DIR"));
    parse_xml(&std::fs::read_to_string(&path).expect("example readable")).expect("example parses")
}

fn doc(body: &str, initial: &str) -> Statechart {
    parse_xml(&format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    ))
    .expect("the chart parses")
}

/// The first `n` charts of the generator on a fixed seed.
fn generated(n: usize) -> Vec<Statechart> {
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let strategy = chart_gen::arb_chart();
    (0..n)
        .map(|_| {
            strategy
                .new_tree(&mut runner)
                .expect("the generator draws a chart")
                .current()
        })
        .collect()
}

/// A small generator of numbers, so that every run of the suite draws the
/// same events and verdicts.
struct Draw(u64);

impl Draw {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

/// Answers each guard and quorum by a fixed function of its id and the
/// step's seed, so that the answers are the same within a step, as the
/// evaluator's contract asks, and differ between steps.
struct Seeded(u64);

impl Seeded {
    fn answer(&self, key: u64) -> bool {
        (key.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ self.0) >> 61 & 1 == 0
    }
}

impl GuardEvaluator for Seeded {
    fn holds(&self, guard: GuardId, _: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
        Ok(self.answer(guard.index() as u64))
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        _: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(self.answer(1 << 32 | transition.index() as u64))
    }
}

/// The names a run draws events from: the catalog, the internal events and
/// a name no row takes.
fn event_names(ir: &ResolvedChart) -> Vec<String> {
    ir.events
        .iter()
        .chain(&ir.internal_events)
        .map(|e| e.to_string())
        .chain(["unknown".to_string()])
        .collect()
}

// ── The configuration graph ────────────────────────────────────────────────

/// A node of the graph as ids, as a configuration names them.
type Key = (Vec<String>, BTreeMap<String, Vec<String>>);

fn keys(ir: &ResolvedChart, graph: &ConfigurationGraph) -> HashMap<Key, usize> {
    let name = |s: &StateId| ir.states[s.index()].id.to_string();
    graph
        .nodes()
        .iter()
        .enumerate()
        .map(|(i, node)| {
            let active = node.active().iter().map(name).collect();
            let history = node
                .history()
                .iter()
                .map(|(h, record)| (name(h), record.iter().map(name).collect()))
                .collect();
            ((active, history), i)
        })
        .collect()
}

fn key(configuration: &Configuration) -> Key {
    (
        configuration.active.iter().map(|s| s.to_string()).collect(),
        configuration
            .history
            .iter()
            .map(|(h, record)| {
                (
                    h.to_string(),
                    record.iter().map(|s| s.to_string()).collect(),
                )
            })
            .collect(),
    )
}

thread_local! {
    /// The microsteps [`follow`] has followed that moved by more than one
    /// transition, on this thread.
    static MANY: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Follows the microsteps of `result` through the graph from `from`: each
/// transition is one edge. The targetless ones come first, each an edge
/// from the node before the microstep back to it; the others follow in the
/// order the microstep took them. Returns the node it ends at.
fn follow(
    ir: &ResolvedChart,
    graph: &ConfigurationGraph,
    from: usize,
    result: &StepResult,
    what: &str,
) -> usize {
    let mut at = from;
    for micro in &result.microsteps {
        let (targetless, moving): (Vec<TransitionId>, Vec<TransitionId>) = micro
            .transitions
            .iter()
            .copied()
            .partition(|t| ir.transitions[t.index()].targets.is_empty());
        if moving.len() > 1 {
            MANY.with(|m| m.set(m.get() + 1));
        }
        for &t in targetless.iter().chain(&moving) {
            let edge = graph
                .outgoing(at)
                .iter()
                .find(|e| e.transition() == t)
                .unwrap_or_else(|| panic!("{what}: no edge from node {at} by row {t}"));
            assert_eq!(edge.from(), at);
            at = edge.to();
        }
    }
    at
}

#[test]
fn the_graph_of_a_small_chart_has_its_configurations_and_moves() {
    let ir = resolve(&doc(
        r#"<state id="a"><transition event="go" target="b"/><transition event="stay"/></state>
           <state id="b">
               <transition event="back" target="a"/>
               <transition event="end" target="f"/>
               <transition event="again" target="b"/>
           </state>
           <final id="f"/>"#,
        "a",
    ))
    .expect("resolves");
    let machine = Machine::try_new(&ir).expect("admitted");
    let graph = configuration_graph(&machine, &ReachLimits::default());
    assert!(graph.is_complete());
    let active: Vec<Vec<StateId>> = graph.nodes().iter().map(|n| n.active().to_vec()).collect();
    let (a, b, f) = (StateId::new(0), StateId::new(1), StateId::new(2));
    assert_eq!(active, [vec![a], vec![b], vec![f]]);
    assert_eq!(
        graph
            .nodes()
            .iter()
            .map(|n| n.is_halted())
            .collect::<Vec<_>>(),
        [false, false, true]
    );
    // The targetless row moves nothing, so it is an edge from its node to
    // itself; the halted node has none out of it.
    let edges: Vec<(usize, usize, u32)> = graph
        .edges()
        .iter()
        .map(|e| (e.from(), e.to(), e.transition().index() as u32))
        .collect();
    assert_eq!(
        edges,
        [(0, 1, 0), (0, 0, 1), (1, 0, 2), (1, 2, 3), (1, 1, 4)]
    );
    assert_eq!(graph.outgoing(1).len(), 3);
    assert!(graph.outgoing(2).is_empty());
    assert!(graph.outgoing(9).is_empty());
}

/// A targetless row conflicts with no row, so one microstep can take it
/// with a row that exits its state. Its edge is at the node before the
/// microstep, where its state is active.
#[test]
fn a_targetless_row_taken_with_a_row_that_exits_its_state_is_an_edge_before_the_move() {
    let ir = resolve(&doc(
        r#"<parallel id="p">
               <state id="r1"><state id="a"><transition event="go" target="x"/></state></state>
               <state id="r2"><state id="b"><transition event="go"/></state></state>
           </parallel>
           <state id="x"><transition event="back" target="p"/></state>"#,
        "p",
    ))
    .expect("resolves");
    let machine = Machine::try_new(&ir).expect("admitted");
    let graph = configuration_graph(&machine, &ReachLimits::default());
    assert!(graph.is_complete());
    let nodes = keys(&ir, &graph);
    let start = machine
        .initial(&Env::new(&Seeded(0)))
        .expect("the run starts");
    let next = machine
        .step(
            &start.configuration,
            &Event::new("go"),
            &Env::new(&Seeded(0)),
        )
        .expect("the step runs");
    let rows: Vec<&str> = next.microsteps[0]
        .transitions
        .iter()
        .map(|t| {
            ir.states[ir.transitions[t.index()].source.index()]
                .id
                .as_str()
        })
        .collect();
    assert_eq!(rows, ["a", "b"], "one microstep takes both rows");
    let from = nodes[&key(&start.configuration)];
    let end = follow(&ir, &graph, from, &next, "exit and targetless");
    assert_eq!(nodes.get(&key(&next.configuration)), Some(&end));
}

#[test]
fn a_graph_past_its_bound_says_it_is_not_complete() {
    let ir = resolve(&example("parallel_checks.scxml")).expect("resolves");
    let machine = Machine::try_new(&ir).expect("admitted");
    let full = configuration_graph(&machine, &ReachLimits::default());
    assert!(full.is_complete());
    assert!(full.nodes().len() > 3, "{} nodes", full.nodes().len());
    let cut = configuration_graph(&machine, &ReachLimits::default().with_max_pairs(3));
    assert!(!cut.is_complete());
    assert_eq!(cut.nodes().len(), 3);
    assert!(cut.edges().iter().all(|e| e.from() < 3 && e.to() < 3));
    // The nodes found are the first of the full graph, in the same order.
    assert_eq!(&full.nodes()[..3], cut.nodes());
}

#[test]
fn the_graph_holds_the_states_reachable_lists() {
    let mut charts: Vec<Statechart> = EXAMPLES.iter().map(|f| example(f)).collect();
    charts.extend(generated(150));
    let mut compared = 0;
    for (case, chart) in charts.iter().enumerate() {
        let Ok(ir) = resolve(chart) else { continue };
        let Ok(machine) = Machine::try_new(&ir) else {
            continue;
        };
        let graph = configuration_graph(&machine, &ReachLimits::default());
        let found = reachable(&machine, &ReachLimits::default());
        assert_eq!(graph.is_complete(), found.complete, "chart {case}");
        let held: BTreeSet<StateId> = graph
            .nodes()
            .iter()
            .flat_map(|n| n.active().iter().copied())
            .collect();
        assert_eq!(
            held.into_iter().collect::<Vec<_>>(),
            found.states,
            "chart {case}"
        );
        compared += 1;
    }
    assert!(compared >= 100, "{compared} charts compared");
}

/// Two regions that one event moves at once, one with a deep history that
/// a row from outside restores.
fn lockstep() -> Statechart {
    doc(
        r#"<parallel id="p">
               <state id="r1" initial="a1">
                   <history id="h1" type="deep"><transition target="a1"/></history>
                   <state id="a1"><transition event="tick" target="b1"/></state>
                   <state id="b1">
                       <transition event="tick" target="a1"/>
                       <transition event="out" target="x"/>
                   </state>
               </state>
               <state id="r2" initial="a2">
                   <state id="a2"><transition event="tick" target="b2"/></state>
                   <state id="b2"><transition event="tick" target="a2"/></state>
               </state>
           </parallel>
           <state id="x"><transition event="in" target="h1"/></state>"#,
        "p",
    )
}

/// Every configuration a run reaches is a node, and each microstep is a path
/// of edges from the node of the configuration before it, one edge per
/// transition, its targetless ones first: the property a protocol checker's
/// trace inclusion rests on.
#[test]
fn every_run_of_the_interpreter_is_a_path_of_the_graph() {
    let mut charts: Vec<(String, Statechart)> = EXAMPLES
        .iter()
        .map(|f| (f.to_string(), example(f)))
        .collect();
    charts.push(("lockstep".to_string(), lockstep()));
    charts.extend(
        generated(150)
            .into_iter()
            .enumerate()
            .map(|(i, c)| (format!("generated {i}"), c)),
    );
    let (mut runs, mut steps, mut moves) = (0, 0, 0);
    for (name, chart) in &charts {
        let Ok(ir) = resolve(chart) else { continue };
        let Ok(machine) = Machine::try_new(&ir) else {
            continue;
        };
        let graph = configuration_graph(&machine, &ReachLimits::default());
        if !graph.is_complete() {
            continue;
        }
        let nodes = keys(&ir, &graph);
        let names = event_names(&ir);
        let mut draw = Draw(name.len() as u64);
        for run in 0..8u64 {
            let guards = Seeded(run);
            let Ok(start) = machine.initial(&Env::new(&guards)) else {
                continue;
            };
            runs += 1;
            let end = follow(&ir, &graph, 0, &start, name);
            assert_eq!(
                nodes.get(&key(&start.configuration)),
                Some(&end),
                "{name} run {run}"
            );
            moves += start
                .microsteps
                .iter()
                .map(|m| m.transitions.len())
                .sum::<usize>();
            let mut configuration = start.configuration;
            for at in 0..12u64 {
                let guards = Seeded(run << 8 | at);
                let event = Event::new(names[draw.below(names.len())].as_str());
                let Ok(next) = machine.step(&configuration, &event, &Env::new(&guards)) else {
                    break;
                };
                steps += 1;
                let from = nodes[&key(&configuration)];
                let end = follow(&ir, &graph, from, &next, name);
                assert_eq!(
                    nodes.get(&key(&next.configuration)),
                    Some(&end),
                    "{name} run {run} step {at}"
                );
                moves += next
                    .microsteps
                    .iter()
                    .map(|m| m.transitions.len())
                    .sum::<usize>();
                configuration = next.configuration;
            }
        }
    }
    let many = MANY.with(std::cell::Cell::get);
    eprintln!(
        "{runs} runs, {steps} steps, {moves} transitions followed, {many} microsteps of several"
    );
    assert!(runs >= 400, "{runs} runs");
    assert!(steps >= 1500, "{steps} steps");
    assert!(moves >= 600, "{moves} transitions");
    assert!(many >= 1, "no microstep took several transitions");
}

// ── Audit evidence through the evaluator ───────────────────────────────────

/// What the evaluator was asked and what it answered.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Asked {
    Guard(TransitionId, GuardId, bool),
    Quorum(TransitionId, bool),
}

/// An evaluator that records every verdict `answers` gives, as a host's
/// would.
struct Recording<A> {
    answers: A,
    asked: Mutex<Vec<Asked>>,
}

impl<A: GuardEvaluator> Recording<A> {
    fn new(answers: A) -> Self {
        Self {
            answers,
            asked: Mutex::new(Vec::new()),
        }
    }

    fn take(&self) -> Vec<Asked> {
        std::mem::take(&mut *self.asked.lock().expect("not poisoned"))
    }
}

impl<A: GuardEvaluator> GuardEvaluator for Recording<A> {
    fn holds(
        &self,
        guard: GuardId,
        text: &str,
        ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        let verdict = self.answers.holds(guard, text, ctx)?;
        self.asked
            .lock()
            .expect("not poisoned")
            .push(Asked::Guard(ctx.transition, guard, verdict));
        Ok(verdict)
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        required: u32,
        ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        let verdict = self.answers.quorum_met(transition, required, ctx)?;
        self.asked
            .lock()
            .expect("not poisoned")
            .push(Asked::Quorum(transition, verdict));
        Ok(verdict)
    }
}

/// The evidence a host keeps for a step: the verdicts that held or were
/// met that it gave for the transitions the step took, read from its record
/// and the microsteps.
fn evidence(
    result: &StepResult,
    asked: &[Asked],
) -> BTreeSet<(TransitionId, Option<GuardId>, bool)> {
    let taken: BTreeSet<TransitionId> = result
        .microsteps
        .iter()
        .flat_map(|m| m.transitions.iter().copied())
        .collect();
    asked
        .iter()
        .filter_map(|a| match *a {
            Asked::Guard(t, g, v) => (v && taken.contains(&t)).then_some((t, Some(g), v)),
            Asked::Quorum(t, v) => (v && taken.contains(&t)).then_some((t, None, v)),
        })
        .collect()
}

/// What the step relied on, read from the chart: the guard of each taken
/// transition that has one, and the quorum of each that has one, each held.
fn relied_on(
    ir: &ResolvedChart,
    result: &StepResult,
) -> BTreeSet<(TransitionId, Option<GuardId>, bool)> {
    let mut relied = BTreeSet::new();
    for t in result
        .microsteps
        .iter()
        .flat_map(|m| m.transitions.iter().copied())
    {
        let row = &ir.transitions[t.index()];
        if let Some(g) = row.guard_id {
            relied.insert((t, Some(g), true));
        }
        if row.quorum.is_some() {
            relied.insert((t, None, true));
        }
    }
    relied
}

#[test]
fn the_recorded_verdicts_of_taken_transitions_are_the_guards_the_step_relied_on() {
    let mut charts: Vec<(String, Statechart)> = EXAMPLES
        .iter()
        .map(|f| (f.to_string(), example(f)))
        .collect();
    charts.extend(
        generated(200)
            .into_iter()
            .enumerate()
            .map(|(i, c)| (format!("generated {i}"), c)),
    );
    let (mut steps, mut guarded) = (0, 0);
    for (name, chart) in &charts {
        let Ok(ir) = resolve(chart) else { continue };
        let Ok(machine) = Machine::try_new(&ir) else {
            continue;
        };
        let names = event_names(&ir);
        let mut draw = Draw(name.len() as u64 + 7);
        for run in 0..6u64 {
            let recording = Recording::new(Seeded(run));
            let Ok(start) = machine.initial(&Env::new(&recording)) else {
                continue;
            };
            let asked = recording.take();
            assert_eq!(
                evidence(&start, &asked),
                relied_on(&ir, &start),
                "{name} run {run}"
            );
            let mut configuration = start.configuration;
            for at in 0..10u64 {
                let recording = Recording::new(Seeded(run << 8 | at));
                let event = Event::new(names[draw.below(names.len())].as_str());
                let Ok(next) = machine.step(&configuration, &event, &Env::new(&recording)) else {
                    break;
                };
                let asked = recording.take();
                let relied = relied_on(&ir, &next);
                assert_eq!(
                    evidence(&next, &asked),
                    relied,
                    "{name} run {run} step {at}"
                );
                steps += 1;
                guarded += relied.len();
                configuration = next.configuration;
            }
        }
    }
    eprintln!("{steps} steps, {guarded} verdicts relied on");
    assert!(steps >= 500, "{steps} steps");
    assert!(guarded >= 40, "{guarded} verdicts");
}

/// Answers a guard `In(id)` by whether the state `id` is active in the
/// context, so that one guard is false in one microstep and holds in a
/// later one of the same step.
struct Within;

impl GuardEvaluator for Within {
    fn holds(&self, _: GuardId, text: &str, ctx: &GuardContext<'_>) -> Result<bool, GuardError> {
        let id = text
            .strip_prefix("In(")
            .and_then(|t| t.strip_suffix(')'))
            .ok_or_else(|| GuardError::new("not an In() guard"))?;
        Ok(ctx.is_active(id))
    }

    fn quorum_met(
        &self,
        _: TransitionId,
        _: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(true)
    }
}

#[test]
fn a_guard_false_before_the_microstep_that_takes_it_leaves_no_false_evidence() {
    // Each eventless row of `r1` waits for a state that an eventless row of
    // `r2` enters, so one microstep of the step asks it false and a later
    // one asks it again and takes it.
    let ir = resolve(&doc(
        r#"<parallel id="p">
               <state id="r1" initial="a1">
                   <state id="a1"><transition cond="In(b2)" target="c1"/></state>
                   <state id="c1"><transition cond="In(e2)" target="end1"/></state>
                   <state id="end1"/>
               </state>
               <state id="r2" initial="a2">
                   <state id="a2"><transition target="b2"/></state>
                   <state id="b2"><transition event="go" target="c2"/></state>
                   <state id="c2"><transition target="e2"/></state>
                   <state id="e2"/>
               </state>
           </parallel>"#,
        "p",
    ))
    .expect("resolves");
    let machine = Machine::try_new(&ir).expect("admitted");
    // The one row of a state, with its guard.
    let row = |id: &str| {
        let state = ir.state_id(id).expect("the state is in the chart");
        let row = ir.states[state.index()].transitions[0];
        let guard = ir.transitions[row.index()].guard_id.expect("guarded");
        (row, guard)
    };
    let (first, first_guard) = row("a1");
    let (second, second_guard) = row("c1");

    let recording = Recording::new(Within);
    let start = machine
        .initial(&Env::new(&recording))
        .expect("the chart starts");
    let asked = recording.take();
    assert!(asked.contains(&Asked::Guard(first, first_guard, false)));
    assert!(asked.contains(&Asked::Guard(first, first_guard, true)));
    assert_eq!(evidence(&start, &asked), relied_on(&ir, &start));
    assert!(start.configuration.is_active("c1"));

    let recording = Recording::new(Within);
    let next = machine
        .step(
            &start.configuration,
            &Event::new("go"),
            &Env::new(&recording),
        )
        .expect("the chart takes go");
    let asked = recording.take();
    assert!(asked.contains(&Asked::Guard(second, second_guard, false)));
    assert!(asked.contains(&Asked::Guard(second, second_guard, true)));
    assert_eq!(evidence(&next, &asked), relied_on(&ir, &next));
    assert!(next.configuration.is_active("end1"));
}
