//! The Lean model of the interpretation algorithm in `lean/` as an oracle of the interpreter.
//!
//! The test is ignored by default: it runs an executable built outside the crate's build. Build
//! it with `lake build` in `lean/` and run
//!
//! ```sh
//! SCXML_LEAN_ORACLE=lean/.lake/build/bin/scxml-oracle \
//!     cargo test --features interpret,json --test lean_oracle -- --ignored
//! ```
//!
//! `SCXML_LEAN_ORACLE_CASES` sets the number of generated cases (256 when unset) and
//! `SCXML_LEAN_ORACLE_SEED` the seed of the generator (0 when unset), so that a run is repeated
//! exactly.
//!
//! Each case is a generated chart, projected onto what the model holds, with a seed for the
//! guards and up to eight events. The projection keeps the states, the transitions with their
//! events, guards, targets and types, each placed among its state's children as drawn from its
//! state's id, and of the executable content only each top-level `<raise>`; it drops data, the
//! chart's script, invocations, done data, delays, quorums, extension attributes and every other
//! action. In half the cases it also drops one transition in four, so that some states lose
//! every way in, and in half it adds history states to target lists. A projected chart that
//! `resolve` refuses is not drawn; one that `validate` refuses, for an unreachable state or
//! another rule past the structure, is.
//!
//! The case runs on both sides: the interpreter from the start and after each event, each step
//! from the interpreter's own configuration; the oracle reads the resolved chart as the IR's JSON
//! envelope and a script of the same events and guards, and runs from its own. The guards that
//! hold in a step are drawn from the seed, the step's index and the guard's text, three in four.
//! After each step the configurations (as sorted ids), the history records, the microstep counts
//! and whether the run halted or hit the bound must agree. The states `validate_all` reports
//! Unreachable must be those the model's reachability closure leaves out, in document order. A
//! model that reports that its fuel ran short, for the chart or for a step, fails the case. So
//! does a chart whose entries by default are not `Chart.EntrySeparated`, which `resolve` is to
//! refuse, and a chart that meets `Chart.HistorySeparated` and has a step the model does not
//! accept, which `Chart.legalReaches_iff` excludes. The interpreter must refuse a step as
//! `StepError::IllegalEntry` exactly when the model does not accept it (`Chart.Accepts`): when a
//! microstep ends in a configuration that is not legal, or goes by a row whose targets, each
//! history state replaced by its record or its default, hold a state and a state below it. The
//! run ends there, and the sides agree. The test fails with the first difference, the chart, the
//! step and both answers, shrunk to a small chart.
//!
//! Every case that fails is kept: the smallest one found is written to
//! `tests/lean_oracle/regressions/` as a JSON object holding a `note`, the chart as the crate's
//! model writes it (`statechart`), the IR's JSON envelope the oracle reads (`chart`) and the
//! script (`script`), under a name drawn from its content. Each run first replays every case
//! stored there, in the order of their names, and fails with every one that no longer agrees,
//! before it draws a case. `SCXML_LEAN_ORACLE_REGRESSIONS` names another folder in place of
//! that one. The run fails when the folder is missing or holds no case, and when the folder in
//! the tree holds fewer than the cases it holds now, so that a lost or moved folder cannot pass
//! by replaying nothing.
//!
//! A stored case may instead be a control of a chart no side may run: its `refused` names the
//! `ScxmlError` variant `resolve` refuses the chart with. The replay then checks that `resolve`
//! refuses the chart so, that `ResolvedChart::from_json` refuses the stored envelope, and that
//! the oracle refuses that envelope as failing `Chart.wf` (exit status 3).
//!
//! A second test composes two or three generated charts with `compose::compose` and asks the
//! oracle whether the model's `Chart.composeNamed` gives the same chart, state by state and
//! transition by transition. It then runs the composed chart as a case of the first test, and
//! fails when every part is `Chart.HistorySeparated` and the composed chart is not.
//!
//! A third test asks the oracle for the model's `Chart.legalGraph` of a generated chart, and
//! compares it with `configuration_graph`: the nodes and the edges in order, and whether the
//! bound stopped the search. It compares the states `reachable` answers with the model's
//! `Chart.everActive`, and none of them may be one `validate_all` reports Unreachable. It then runs
//! the case as the first test does and looks up every configuration and record a step ends in
//! among the nodes of a complete graph. A chart that is `Chart.HistorySeparated` must lose no
//! move to a refusal, and a chart whose `Chart.graph` is complete, holds legal nodes only and
//! has no move the crate refuses must make no run that ends in an illegal entry. It does the same
//! first for the charts of the stored cases, whose graphs more often lose a move.
//!
//! A fourth test compares the lists `flatten` gives of a generated chart with the model's
//! `Chart.flatten`, and the chart it rebuilds from them with the model's `Flat.read`. It does so
//! for the chart as drawn, for the chart without what the lists drop but for the types of its
//! transitions, and for the chart without those either. The rebuilt chart of one that is
//! `Chart.Lossless` must make the interpreter's run of the chart.
//!
//! A fifth test reorders children of a generated chart and compares what `is_equivalent` answers
//! for the two charts with the model's `Chart.equivalent` and `Chart.alike`: charts the crate
//! calls equal must be alike, and the interpreter must run charts either side calls equal or
//! alike the same up to the same refusal, their actions in the same order, as
//! `Chart.alike_steps` says of the model. It also reorders a chart
//! dense with history states, the kind the sixth test draws, whose lists more often name states in
//! another order for it, and first the charts of the stored cases, whose runs more often end in a
//! refused step.
//!
//! A sixth test draws small charts dense with history states and asks the oracle, by
//! `Chart.runGraph`, for a run that takes a microstep the model does not accept. The interpreter
//! must refuse the last microstep of the run the oracle gives, as `StepError::IllegalEntry`, and
//! none before it; when no run has one, it must refuse no step of a drawn run. A chart that is
//! `Chart.HistorySeparated` must have no such run,
//! and the same is asked of each chart with one row back in that `resolve` refuses, which the
//! oracle alone reads. The stored cases are asked first, so that the charts whose runs go wrong
//! are read on every run.
#![cfg(all(feature = "interpret", feature = "json"))]

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "common/dense_gen.rs"]
mod dense_gen;
#[path = "common/reorder.rs"]
mod reorder;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use dense_gen::{Dense, arb_dense};
use proptest::prelude::*;
use proptest::sample::Index;
use proptest::test_runner::{Config, RngAlgorithm, TestCaseError, TestError, TestRng, TestRunner};
use reorder::reorder_children;
use scxml::compose::compose;
use scxml::diff::is_equivalent;
use scxml::interpret::{
    Configuration, Env, Event, GuardContext, GuardError, GuardEvaluator, Limits, Machine,
    ReachLimits, StepError, StepResult, configuration_graph, reachable,
};
use scxml::model::{
    Action, ActionKind, DataModel, DoneData, HistoryKind, State, StateKind, Statechart, Transition,
    TransitionType,
};
use scxml::{
    EventDescriptor, FlatState, FlatTransition, GuardId, ResolvedChart, ScxmlError, TransitionId,
    flatten, resolve, validate_all,
};
use serde::{Deserialize, Serialize};

/// The bound on the microsteps of one step, on both sides.
const BOUND: usize = 64;

// ── The modelled fragment ───────────────────────────────────────────────────

/// Each top-level `<raise>` of `actions`, in order.
fn raises_only(actions: &[Action]) -> Vec<Action> {
    actions
        .iter()
        .filter(|a| matches!(a.kind, ActionKind::Raise { .. }))
        .cloned()
        .collect()
}

fn project_state(state: &mut State) {
    state.on_entry = raises_only(&state.on_entry);
    state.on_exit = raises_only(&state.on_exit);
    state.initial_actions = raises_only(&state.initial_actions);
    state.invokes.clear();
    state.datamodel = DataModel::default();
    state.donedata = DoneData::default();
    state.extensions.clear();
    for t in &mut state.transitions {
        t.actions = raises_only(&t.actions);
        t.delay = None;
        t.quorum = None;
        t.extensions.clear();
    }
    state.children.iter_mut().for_each(project_state);
}

/// The chart with what the model leaves out removed.
fn project(mut chart: Statechart) -> Statechart {
    chart.datamodel = DataModel::default();
    chart.script = None;
    chart.extensions.clear();
    chart.states.iter_mut().for_each(project_state);
    chart
}

/// The chart with one transition in four dropped, as `seed` draws them by the state's id and the
/// transition's index, so that some states lose every way in.
fn thin(mut chart: Statechart, seed: u64) -> Statechart {
    fn walk(state: &mut State, seed: u64) {
        let id = state.id.to_string();
        let mut index = 0u64;
        state.transitions.retain(|_| {
            let keep = !fnv(seed, index, &id).is_multiple_of(4);
            index += 1;
            keep
        });
        state.children.iter_mut().for_each(|c| walk(c, seed));
    }
    chart.states.iter_mut().for_each(|s| walk(s, seed));
    chart
}

/// The chart with each transition of a state with children placed among them, as the state's id
/// and the transition's index draw its place, each no earlier than the one before it: so that a
/// state's transition taken with one of a state below it may be written before or after it, and
/// the two sides run their content in the table's order, which is then not the order of the
/// sources.
fn place(mut chart: Statechart) -> Statechart {
    fn walk(state: &mut State) {
        let id = state.id.to_string();
        let slots = u64::try_from(state.children.len())
            .unwrap_or(u64::MAX)
            .saturating_add(1);
        let mut reach = 0u32;
        for (index, t) in (0u64..).zip(state.transitions.iter_mut()) {
            let drawn = u32::try_from(fnv(0x91ace, index, &id) % slots).unwrap_or(u32::MAX);
            reach = reach.max(drawn);
            t.children_before = reach;
        }
        state.children.iter_mut().for_each(walk);
    }
    chart.states.iter_mut().for_each(walk);
    chart
}

/// The chart with history states added to its target lists, as `seed` draws them: a history state
/// or two to one transition in two, defaults included, each kept where `resolve` accepts the
/// chart with it. Lists that name a history state beside another target are what
/// `Chart.HistorySeparated` judges, and `chart_gen` draws few of them.
fn crowd(mut chart: Statechart, seed: u64) -> Statechart {
    fn rows(states: &mut [State], out: &mut Vec<(String, usize)>, histories: &mut Vec<String>) {
        for s in states {
            let id = s.id.to_string();
            out.extend((0..s.transitions.len()).map(|i| (id.clone(), i)));
            if matches!(s.kind, StateKind::History(_)) {
                histories.push(id);
            }
            rows(&mut s.children, out, histories);
        }
    }
    fn find<'a>(states: &'a mut [State], id: &str) -> Option<&'a mut State> {
        for s in states {
            if s.id.as_str() == id {
                return Some(s);
            }
            if let Some(found) = find(&mut s.children, id) {
                return Some(found);
            }
        }
        None
    }
    let (mut all, mut histories) = (Vec::new(), Vec::new());
    rows(&mut chart.states, &mut all, &mut histories);
    let count = u64::try_from(histories.len()).unwrap_or(u64::MAX);
    for (id, index) in all {
        let at = u64::try_from(index).unwrap_or(u64::MAX);
        for draw in 0..2 {
            let drawn = fnv(seed ^ draw, at, &id);
            if count == 0 || !drawn.is_multiple_of(2) {
                continue;
            }
            let pick = usize::try_from((drawn >> 1) % count).unwrap_or(0);
            let mut crowded = chart.clone();
            let Some(t) = find(&mut crowded.states, &id).and_then(|s| s.transitions.get_mut(index))
            else {
                continue;
            };
            if t.targets.is_empty() || t.targets.iter().any(|x| x.as_str() == histories[pick]) {
                continue;
            }
            t.targets.push(histories[pick].as_str().into());
            if resolve(&crowded).is_ok() {
                chart = crowded;
            }
        }
    }
    chart
}

/// A generated chart projected onto the model's fragment that `resolve` accepts, its transitions
/// placed among the children, thinned and crowded when a seed is drawn for each, a seed for the
/// guards, and the events of the run.
fn arb_case() -> impl Strategy<Value = (Statechart, u64, Vec<Index>)> {
    (
        (
            chart_gen::arb_chart_spec(),
            prop::option::of(any::<u64>()),
            prop::option::of(any::<u64>()),
        )
            .prop_map(|(spec, thinning, crowding)| {
                let chart = place(project(chart_gen::build(&spec)));
                let chart = match thinning {
                    Some(seed) => thin(chart, seed),
                    None => chart,
                };
                match crowding {
                    Some(seed) => crowd(chart, seed),
                    None => chart,
                }
            })
            .prop_filter("the projected chart passes resolve", |c| resolve(c).is_ok()),
        any::<u64>(),
        prop::collection::vec(any::<Index>(), 0..=8),
    )
}

/// The names a run sends: each name a row's descriptor holds, and the same lengthened by one
/// token, so that prefix matching is exercised; and one name nothing but `*` matches.
fn event_names(chart: &Statechart) -> Vec<String> {
    let mut names = BTreeSet::new();
    for state in chart.iter_all_states() {
        for t in &state.transitions {
            let Some(event) = &t.event else { continue };
            for d in event.split([' ', '\t', '\n', '\r']) {
                let name = d
                    .strip_suffix(".*")
                    .or_else(|| d.strip_suffix('.'))
                    .unwrap_or(d);
                if name.is_empty() || name == "*" {
                    continue;
                }
                names.insert(name.to_owned());
                names.insert(format!("{name}.more"));
            }
        }
    }
    names.insert("no.row.takes.this".to_owned());
    names.into_iter().collect()
}

// ── The guards both sides take ──────────────────────────────────────────────

/// FNV-1a over `seed`, `index` and `text`.
fn fnv(seed: u64, index: u64, text: &str) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    let bytes = seed
        .to_le_bytes()
        .into_iter()
        .chain(index.to_le_bytes())
        .chain(text.bytes());
    for byte in bytes {
        h ^= u64::from(byte);
        h = h.wrapping_mul(0x0100_0000_01b3);
    }
    h
}

/// Whether the guard `text` holds in the step `index` of the run of `seed`: three times in four.
fn holds(seed: u64, index: u64, text: &str) -> bool {
    !fnv(seed, index, text).is_multiple_of(4)
}

/// The interpreter's guard evaluator: the answer for each guard of the table, by position.
struct Guards(Vec<bool>);

impl GuardEvaluator for Guards {
    fn holds(&self, guard: GuardId, _: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
        self.0
            .get(guard.index())
            .copied()
            .ok_or_else(|| GuardError::new(format!("guard {guard} lies outside the table")))
    }

    fn quorum_met(
        &self,
        _: TransitionId,
        _: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Err(GuardError::new("the projected chart has no quorum"))
    }
}

// ── The two sides in one form ───────────────────────────────────────────────

/// What one side answered for the start or one event.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
struct Seen {
    configuration: Vec<String>,
    history: BTreeMap<String, Vec<String>>,
    microsteps: usize,
    halted: bool,
    livelock: bool,
}

impl Seen {
    /// The answer as compared: past the bound, only that the bound was hit, since the
    /// interpreter refuses the step and gives no configuration.
    fn compared(&self) -> Seen {
        if self.livelock {
            Seen {
                configuration: Vec::new(),
                history: BTreeMap::new(),
                microsteps: 0,
                halted: false,
                livelock: true,
            }
        } else {
            self.clone()
        }
    }
}

/// The interpreter's answer. The interpreter counts the chart's first entry as a microstep,
/// which the model does not.
fn interpreted(result: Result<StepResult, StepError>, start: bool) -> Result<Seen, String> {
    let r = match result {
        Ok(r) => r,
        Err(StepError::Livelock { .. }) => {
            return Ok(Seen {
                configuration: Vec::new(),
                history: BTreeMap::new(),
                microsteps: 0,
                halted: false,
                livelock: true,
            });
        }
        Err(e) => return Err(format!("the interpreter refused: {e}")),
    };
    let mut configuration: Vec<String> = r
        .configuration
        .active
        .iter()
        .map(|s| s.to_string())
        .collect();
    configuration.sort();
    Ok(Seen {
        configuration,
        history: r
            .configuration
            .history
            .iter()
            .map(|(h, s)| (h.to_string(), s.iter().map(|x| x.to_string()).collect()))
            .collect(),
        microsteps: r.microsteps.len() - usize::from(start && !r.microsteps.is_empty()),
        halted: r.halted.is_some(),
        livelock: false,
    })
}

/// The interpreter's configuration for the next step, from its answer.
fn configuration_of(result: &StepResult) -> Configuration {
    result.configuration.clone()
}

/// One step of a script, as the oracle reads it: the external event (none for the start) and
/// the guard texts that hold for its macrostep.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
struct Step {
    event: Option<String>,
    guards: Vec<String>,
}

/// The oracle's answer for one step.
#[derive(Debug, Deserialize)]
struct OracleStep {
    #[serde(flatten)]
    seen: Seen,
    out_of_fuel: bool,
    accepted: bool,
}

/// The oracle's answer for a chart and a script: the states its closure leaves out, in
/// document order, whether its fuel may run short on the chart, whether the chart is
/// `Chart.HistorySeparated`, whether its entries by default are `Chart.EntrySeparated`, and the
/// steps.
#[derive(Debug, Deserialize)]
struct Answer {
    unreachable: Vec<String>,
    out_of_fuel: bool,
    separated: bool,
    entries_separated: bool,
    steps: Vec<OracleStep>,
}

/// The states `validate_all` reports Unreachable, in document order.
fn reported_unreachable(chart: &Statechart) -> Vec<String> {
    validate_all(chart)
        .into_iter()
        .filter_map(|e| match e {
            ScxmlError::Unreachable(id) => Some(id),
            _ => None,
        })
        .collect()
}

/// The oracle run on the envelope `text` and the script, through files in `dir`.
fn oracle_output(
    oracle: &Path,
    dir: &Path,
    text: &str,
    script: &[Step],
) -> Result<std::process::Output, String> {
    let chart_path = dir.join("chart.json");
    let script_path = dir.join("script.json");
    let script = serde_json::to_string(script).map_err(|e| format!("the script: {e}"))?;
    std::fs::write(&chart_path, text).map_err(|e| format!("writing the chart: {e}"))?;
    std::fs::write(&script_path, script).map_err(|e| format!("writing the script: {e}"))?;
    Command::new(oracle)
        .arg("--bound")
        .arg(BOUND.to_string())
        .arg(&chart_path)
        .arg(&script_path)
        .output()
        .map_err(|e| format!("running {}: {e}", oracle.display()))
}

/// The oracle's answer for the chart's IR and the script, through files in `dir`.
fn oracle_run(
    oracle: &Path,
    dir: &Path,
    ir: &ResolvedChart,
    script: &[Step],
) -> Result<Answer, String> {
    let text = ir
        .to_json_string()
        .map_err(|e| format!("to_json_string: {e}"))?;
    let out = oracle_output(oracle, dir, &text, script)?;
    if !out.status.success() {
        return Err(format!(
            "the oracle refused ({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    serde_json::from_slice(&out.stdout).map_err(|e| format!("the oracle's answer: {e}"))
}

/// The oracle's answer for a composed chart and its parts: the first place where the chart
/// `compose` built and the one the model builds differ, and whether the composed chart, and
/// every part, is `Chart.HistorySeparated`.
#[derive(Debug, Deserialize)]
struct Composed {
    difference: Option<String>,
    separated: bool,
    parts_separated: bool,
}

/// The oracle's answer for `composed`, the chart `compose` made of `parts` under the id `id`.
fn oracle_compose(
    oracle: &Path,
    dir: &Path,
    id: &str,
    composed: &ResolvedChart,
    parts: &[(&str, &Statechart)],
) -> Result<Composed, String> {
    let mut command = Command::new(oracle);
    command
        .arg("--compose")
        .arg(id)
        .arg(write_ir(dir, "composed.json", composed)?);
    for (name, part) in parts {
        let ir = resolve(part).map_err(|e| format!("resolve refused the part {name}: {e}"))?;
        command
            .arg(name)
            .arg(write_ir(dir, &format!("part-{name}.json"), &ir)?);
    }
    answer_of(command)
}

/// The oracle's answer for a graph: whether the chart is `Chart.HistorySeparated`, whether the
/// condition holds only because a row exits the parent of a history state it names, whether the
/// search that also takes the moves the crate refuses is complete and finds none
/// (`proved_accepted`), and the model's `Chart.legalGraph`.
#[derive(Debug, Deserialize)]
struct Answered {
    separated: bool,
    separated_by_exits: bool,
    proved_accepted: bool,
    /// Whether the search that also takes the moves the crate refuses gives this graph.
    refuses_none: bool,
    #[serde(flatten)]
    graph: Graphed,
}

/// A graph of configurations, its states and transitions by position.
#[derive(Debug, PartialEq, Eq, Deserialize)]
struct Graphed {
    complete: bool,
    nodes: Vec<GraphedNode>,
    /// The node left, the node reached and the transition.
    edges: Vec<(usize, usize, usize)>,
    /// The states some node holds.
    ever_active: Vec<usize>,
}

#[derive(Debug, PartialEq, Eq, Deserialize)]
struct GraphedNode {
    active: Vec<usize>,
    history: Vec<(usize, Vec<usize>)>,
    halted: bool,
}

/// The graph `configuration_graph` builds with at most `bound` nodes and the states `reachable`
/// answers, in the oracle's form.
fn graph_of(ir: &ResolvedChart, bound: usize) -> Result<Graphed, String> {
    let machine = Machine::try_new(ir).map_err(|e| format!("the machine refused: {e}"))?;
    let limits = ReachLimits::default().with_max_pairs(bound);
    let graph = configuration_graph(&machine, &limits);
    let reached = reachable(&machine, &limits);
    if reached.complete != graph.is_complete() {
        return Err("reachable and configuration_graph end differently".to_owned());
    }
    Ok(Graphed {
        ever_active: reached.states.iter().map(|s| s.index()).collect(),
        complete: graph.is_complete(),
        nodes: graph
            .nodes()
            .iter()
            .map(|node| GraphedNode {
                active: node.active().iter().map(|s| s.index()).collect(),
                history: node
                    .history()
                    .iter()
                    .map(|(h, held)| (h.index(), held.iter().map(|s| s.index()).collect()))
                    .collect(),
                halted: node.is_halted(),
            })
            .collect(),
        edges: graph
            .edges()
            .iter()
            .map(|e| (e.from(), e.to(), e.transition().index()))
            .collect(),
    })
}

/// The first place where the two graphs differ, the model's first.
fn graph_difference(model: &Graphed, ours: &Graphed) -> Option<String> {
    for (at, (m, o)) in model.nodes.iter().zip(&ours.nodes).enumerate() {
        if m != o {
            return Some(format!("node {at}: {m:?} and {o:?}"));
        }
    }
    for (at, (m, o)) in model.edges.iter().zip(&ours.edges).enumerate() {
        if m != o {
            return Some(format!("edge {at}: {m:?} and {o:?}"));
        }
    }
    if model.ever_active != ours.ever_active {
        return Some(format!(
            "the states ever active: {:?} and {:?}",
            model.ever_active, ours.ever_active
        ));
    }
    (model != ours).then(|| {
        let size = |g: &Graphed| {
            format!(
                "{} nodes, {} edges, complete: {}",
                g.nodes.len(),
                g.edges.len(),
                g.complete
            )
        };
        format!("{} and {}", size(model), size(ours))
    })
}

/// Write the envelope of `ir` to the file `name` in `dir`.
fn write_ir(dir: &Path, name: &str, ir: &ResolvedChart) -> Result<PathBuf, String> {
    let path = dir.join(name);
    let text = ir
        .to_json_string()
        .map_err(|e| format!("to_json_string: {e}"))?;
    std::fs::write(&path, text).map_err(|e| format!("writing {name}: {e}"))?;
    Ok(path)
}

/// What the oracle, run as `command`, answers.
fn answer_of<T: serde::de::DeserializeOwned>(mut command: Command) -> Result<T, String> {
    let out = command
        .output()
        .map_err(|e| format!("running {:?}: {e}", command.get_program()))?;
    if !out.status.success() {
        return Err(format!(
            "the oracle refused ({}): {}",
            out.status,
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    serde_json::from_slice(&out.stdout).map_err(|e| format!("the oracle's answer: {e}"))
}

/// The chart in a short form for a failure message: each state indented under its parent, with
/// its kind, initial, transitions and raises.
fn outline(chart: &Statechart) -> String {
    fn state(s: &State, depth: usize, out: &mut String) {
        let raised = |actions: &[Action]| -> Vec<String> {
            actions
                .iter()
                .filter_map(|a| match &a.kind {
                    ActionKind::Raise { event } => Some(event.to_string()),
                    _ => None,
                })
                .collect()
        };
        let pad = "  ".repeat(depth);
        let _ = write!(out, "{pad}{:?} {:?}", s.kind, s.id.as_str());
        if !s.initial.is_empty() {
            let _ = write!(out, " initial={:?}", s.initial);
        }
        if !s.initial_actions.is_empty() {
            let _ = write!(out, " initial-raise={:?}", raised(&s.initial_actions));
        }
        if !s.on_entry.is_empty() {
            let _ = write!(out, " onentry-raise={:?}", raised(&s.on_entry));
        }
        if !s.on_exit.is_empty() {
            let _ = write!(out, " onexit-raise={:?}", raised(&s.on_exit));
        }
        out.push('\n');
        for t in &s.transitions {
            let _ = writeln!(
                out,
                "{pad}  -> event={:?} cond={:?} targets={:?} {:?} raise={:?}",
                t.event,
                t.guard,
                t.targets,
                t.transition_type,
                raised(&t.actions)
            );
        }
        for c in &s.children {
            state(c, depth + 1, out);
        }
    }
    let mut out = format!("initial={:?}\n", chart.initial);
    for s in &chart.states {
        state(s, 0, &mut out);
    }
    out
}

/// The script of a generated case: the start, then each event the picks draw, each with the
/// guards that hold in its step.
fn script_of(chart: &Statechart, ir: &ResolvedChart, seed: u64, picks: &[Index]) -> Vec<Step> {
    let names = event_names(chart);
    let events = picks.iter().map(|p| names[p.index(names.len())].clone());
    std::iter::once(None)
        .chain(events.map(Some))
        .enumerate()
        .map(|(step, event)| {
            let index = u64::try_from(step).unwrap_or(u64::MAX);
            let guards = ir
                .guards
                .iter()
                .filter(|g| holds(seed, index, g))
                .map(|g| g.to_string())
                .collect();
            Step { event, guards }
        })
        .collect()
}

/// Why a chart whose entries by default are not apart fails a case: `Chart.accepts_iff_rowsApart`
/// and `Chart.alike_steps` ask that they are, and `resolve` is to accept no other chart.
const NOT_SEPARATED: &str = "resolve accepts the chart, and it is not Chart.EntrySeparated";

/// What both sides agreed on for one case.
struct Agreed {
    run: Vec<Seen>,
    unreachable: Vec<String>,
    separated: bool,
    /// Whether the run ended in a microstep both sides refuse: the interpreter as
    /// `StepError::IllegalEntry`, and the model as one it does not accept.
    refused: bool,
}

/// One case on both sides: the chart, its IR and the script. `Err` names the first difference.
fn compare(
    oracle: &Path,
    dir: &Path,
    chart: &Statechart,
    ir: &ResolvedChart,
    script: &[Step],
) -> Result<Agreed, String> {
    let machine = Machine::try_new(ir).map_err(|e| format!("the machine refused: {e}"))?;
    let theirs = oracle_run(oracle, dir, ir, script)?;
    if theirs.out_of_fuel {
        return Err("the model's fuel may run short on this chart".to_owned());
    }

    if !theirs.entries_separated {
        return Err(NOT_SEPARATED.to_owned());
    }
    let reported = reported_unreachable(chart);
    if reported != theirs.unreachable {
        return Err(format!(
            "validate_all reports {reported:?} unreachable, the model's closure leaves out {:?}",
            theirs.unreachable
        ));
    }

    let events: Vec<Option<&str>> = script.iter().map(|s| s.event.as_deref()).collect();
    let mut at: Option<Configuration> = None;
    let mut run = Vec::new();
    let mut refused = false;
    for (step, line) in script.iter().enumerate() {
        let evaluator = Guards(
            ir.guards
                .iter()
                .map(|g| line.guards.iter().any(|h| h == g.as_str()))
                .collect(),
        );
        let env = Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
        let what = match (&line.event, step) {
            (None, 0) => "the start".to_owned(),
            (Some(e), s) if s > 0 => format!("event {step} `{e}`"),
            _ => {
                return Err(format!(
                    "step {step} of the script: the first step takes no event and every later one takes one"
                ));
            }
        };
        let result = match (&at, &line.event) {
            (Some(cfg), Some(e)) => machine.step(cfg, &Event::new(e.as_str()), &env),
            _ => machine.initial(&env),
        };
        let Some(answer) = theirs.steps.get(step) else {
            return Err(format!(
                "after {what}: the oracle stopped, the interpreter answered {result:#?}"
            ));
        };
        if answer.out_of_fuel {
            return Err(format!("after {what}: the model ran out of fuel"));
        }
        if theirs.separated && !answer.accepted {
            return Err(format!(
                "after {what}, events {events:?}: the chart is Chart.HistorySeparated, and the \
                 model does not accept the step: {:#?}",
                answer.seen
            ));
        }
        refused = matches!(result, Err(StepError::IllegalEntry { .. }));
        if refused == answer.accepted {
            return Err(format!(
                "after {what}, events {events:?}: the interpreter answered {result:#?}, and the \
                 model {} the step: {:#?}",
                if answer.accepted {
                    "accepts"
                } else {
                    "does not accept"
                },
                answer.seen
            ));
        }
        if refused {
            break;
        }
        let next = result.as_ref().ok().map(configuration_of);
        let mine = interpreted(result, at.is_none())?;
        let model = answer.seen.compared();
        if mine != model {
            return Err(format!(
                "after {what}, events {events:?}:\n the interpreter: {mine:#?}\n the model: {model:#?}"
            ));
        }
        let stop = mine.livelock;
        run.push(mine);
        match next {
            Some(cfg) if !stop => at = Some(cfg),
            _ => break,
        }
    }
    Ok(Agreed {
        run,
        unreachable: theirs.unreachable,
        separated: theirs.separated,
        refused,
    })
}

/// What the agreed runs covered, so that a run shows what its cases reached.
#[derive(Debug, Default)]
struct Tally {
    cases: usize,
    steps: usize,
    microsteps: usize,
    halted: usize,
    livelocks: usize,
    recorded: usize,
    with_parallel: usize,
    with_history: usize,
    with_deep_history: usize,
    with_internal: usize,
    with_raise: usize,
    with_guard: usize,
    with_unreachable: usize,
    unreachable: usize,
    with_crowded_list: usize,
    separated: usize,
    separated_with_crowded_list: usize,
    refused: usize,
}

impl Tally {
    fn add(&mut self, chart: &Statechart, agreed: &Agreed) {
        let run = &agreed.run;
        let states: Vec<&State> = chart.iter_all_states().collect();
        let count = |yes: bool| usize::from(yes);
        self.cases += 1;
        self.with_unreachable += count(!agreed.unreachable.is_empty());
        self.unreachable += agreed.unreachable.len();
        let is_history = |id: &str| {
            states
                .iter()
                .any(|s| s.id.as_str() == id && matches!(s.kind, StateKind::History(_)))
        };
        let crowded = states.iter().any(|s| {
            s.transitions
                .iter()
                .any(|t| t.targets.len() > 1 && t.targets.iter().any(|x| is_history(x.as_str())))
        });
        self.with_crowded_list += count(crowded);
        self.separated += count(agreed.separated);
        self.separated_with_crowded_list += count(agreed.separated && crowded);
        self.refused += count(agreed.refused);
        self.steps += run.len();
        self.microsteps += run.iter().map(|s| s.microsteps).sum::<usize>();
        self.halted += count(run.iter().any(|s| s.halted));
        self.livelocks += count(run.iter().any(|s| s.livelock));
        self.recorded += count(run.iter().any(|s| !s.history.is_empty()));
        self.with_parallel += count(states.iter().any(|s| s.kind == StateKind::Parallel));
        self.with_history += count(
            states
                .iter()
                .any(|s| matches!(s.kind, StateKind::History(_))),
        );
        self.with_deep_history += count(
            states
                .iter()
                .any(|s| s.kind == StateKind::History(HistoryKind::Deep)),
        );
        self.with_internal += count(states.iter().any(|s| {
            s.transitions
                .iter()
                .any(|t| t.transition_type == TransitionType::Internal)
        }));
        self.with_raise += count(states.iter().any(|s| {
            !s.on_entry.is_empty()
                || !s.on_exit.is_empty()
                || !s.initial_actions.is_empty()
                || s.transitions.iter().any(|t| !t.actions.is_empty())
        }));
        self.with_guard += count(
            states
                .iter()
                .any(|s| s.transitions.iter().any(|t| t.guard.is_some())),
        );
    }
}

/// The scratch folder of the test `name` in this process.
fn scratch_dir(name: &str) -> PathBuf {
    std::env::temp_dir().join(format!("lean_oracle-{name}-{}", std::process::id()))
}

/// The oracle's executable, the number of cases and the generator's seed the environment names.
fn setup() -> (PathBuf, u32, u64) {
    let Ok(oracle) = std::env::var("SCXML_LEAN_ORACLE") else {
        panic!("SCXML_LEAN_ORACLE names no executable: build lean/ with `lake build` first");
    };
    let cases = u32::try_from(env_u64("SCXML_LEAN_ORACLE_CASES", 256)).unwrap_or(u32::MAX);
    (oracle.into(), cases, env_u64("SCXML_LEAN_ORACLE_SEED", 0))
}

/// The runner of `cases` cases drawn from `seed`.
fn runner_of(cases: u32, seed: u64) -> TestRunner {
    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    let config = Config {
        cases,
        max_global_rejects: 100_000,
        failure_persistence: None,
        ..Config::default()
    };
    TestRunner::new_with_rng(config, TestRng::from_seed(RngAlgorithm::ChaCha, &bytes))
}

fn env_u64(name: &str, default: u64) -> u64 {
    match std::env::var(name) {
        Ok(v) => v
            .parse()
            .unwrap_or_else(|_| panic!("{name} is not a whole number: {v:?}")),
        Err(_) => default,
    }
}

// ── The stored cases ────────────────────────────────────────────────────────

/// A case kept because the two sides once differed on it, or as a control.
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    /// Why the case is kept: the difference found, or what it pins.
    note: String,
    /// The chart, as the crate's model serializes it, for `validate_all`.
    statechart: Statechart,
    /// The chart's IR as its JSON envelope, which the oracle reads and the interpreter runs.
    chart: serde_json::Value,
    /// The script the oracle reads.
    script: Vec<Step>,
    /// For a control of a chart no side may run: the name of the `ScxmlError` variant `resolve`
    /// refuses `statechart` with. `chart` is then the envelope `resolve` once gave for it.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    refused: Option<String>,
}

/// The fewest cases the folder of the stored cases in the tree may hold: the controls the two sides
/// agree on, the charts whose runs end in an illegal entry, and the control of a refused chart.
const STORED_IN_TREE: usize = 15;

/// The folder of the stored cases and the fewest cases it must hold: one in a folder
/// `SCXML_LEAN_ORACLE_REGRESSIONS` names, [`STORED_IN_TREE`] in the tree's.
fn regressions_dir() -> (PathBuf, usize) {
    match std::env::var_os("SCXML_LEAN_ORACLE_REGRESSIONS") {
        Some(dir) => (PathBuf::from(dir), 1),
        None => (
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/lean_oracle/regressions"),
            STORED_IN_TREE,
        ),
    }
}

/// Whether the stored cases are the tree's, which hold charts whose steps are refused; another
/// folder may hold any one case.
fn in_tree() -> bool {
    std::env::var_os("SCXML_LEAN_ORACLE_REGRESSIONS").is_none()
}

/// The stored cases in `corpus`, in the order of their names. `Err` when the folder cannot be
/// read, a missing folder included, or holds fewer than `least` cases.
fn stored_cases(corpus: &Path, least: usize) -> Result<Vec<PathBuf>, String> {
    let reading = |e: std::io::Error| format!("reading {}: {e}", corpus.display());
    let mut names = Vec::new();
    for entry in std::fs::read_dir(corpus).map_err(reading)? {
        let path = entry.map_err(reading)?.path();
        if path.extension().is_some_and(|x| x == "json") {
            names.push(path);
        }
    }
    names.sort();
    if names.len() < least {
        return Err(format!(
            "{} holds {} stored cases, fewer than {least}",
            corpus.display(),
            names.len()
        ));
    }
    Ok(names)
}

/// Give each stored case to `check` but the control of a refused chart. `Err` names the first case
/// that fails.
fn each_stored(mut check: impl FnMut(&Case) -> Result<(), String>) -> Result<(), String> {
    let (corpus, least) = regressions_dir();
    for path in stored_cases(&corpus, least)? {
        let read = || -> Result<Case, String> {
            let text = std::fs::read_to_string(&path).map_err(|e| e.to_string())?;
            serde_json::from_str(&text).map_err(|e| e.to_string())
        };
        read()
            .and_then(|case| {
                if case.refused.is_some() {
                    Ok(())
                } else {
                    check(&case)
                }
            })
            .map_err(|e| format!("{}: {e}", path.display()))?;
    }
    Ok(())
}

/// The name of the variant of `error`, as its `Debug` form starts.
fn variant_name(error: &ScxmlError) -> String {
    let debug = format!("{error:?}");
    debug
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .next()
        .unwrap_or_default()
        .to_owned()
}

/// A stored control of a chart no side may run: `resolve` refuses the chart with the variant
/// `refused` names, `ResolvedChart::from_json` refuses the stored envelope, and the oracle
/// refuses that envelope as failing `Chart.wf`, with exit status 3.
fn replay_refused(oracle: &Path, dir: &Path, case: &Case, refused: &str) -> Result<(), String> {
    match resolve(&case.statechart) {
        Ok(_) => {
            return Err(format!(
                "resolve accepts the chart, kept as refused with {refused}"
            ));
        }
        Err(e) if variant_name(&e) == refused => {}
        Err(e) => {
            return Err(format!(
                "resolve refuses the chart with {e:?}, not {refused}"
            ));
        }
    }
    let text = serde_json::to_string(&case.chart).map_err(|e| format!("the envelope: {e}"))?;
    if ResolvedChart::from_json(&text).is_ok() {
        return Err(
            "ResolvedChart::from_json accepts the envelope of the refused chart".to_owned(),
        );
    }
    let out = oracle_output(oracle, dir, &text, &case.script)?;
    if out.status.code() == Some(3) {
        Ok(())
    } else {
        Err(format!(
            "the oracle answered the refused chart with {}, not exit status 3 for a chart that \
             fails Chart.wf; stdout {:?}, stderr {:?}",
            out.status,
            String::from_utf8_lossy(&out.stdout).trim(),
            String::from_utf8_lossy(&out.stderr).trim()
        ))
    }
}

/// One stored case on both sides, `None` for a control of a refused chart, which
/// [`replay_refused`] checks. The IR is read from the envelope and must be the one `resolve`
/// gives for the stored chart, so that the two forms are of one chart.
fn replay(oracle: &Path, dir: &Path, case: &Case) -> Result<Option<Agreed>, String> {
    if let Some(refused) = &case.refused {
        return replay_refused(oracle, dir, case, refused).map(|()| None);
    }
    let text = serde_json::to_string(&case.chart).map_err(|e| format!("the envelope: {e}"))?;
    let ir = ResolvedChart::from_json(&text).map_err(|e| format!("the envelope: {e}"))?;
    match resolve(&case.statechart) {
        Ok(fresh) if fresh == ir => {}
        Ok(_) => return Err("the envelope is not the IR resolve gives for the chart".to_owned()),
        Err(e) => return Err(format!("resolve refused the chart: {e}")),
    }
    compare(oracle, dir, &case.statechart, &ir, &case.script).map(Some)
}

/// Replay every stored case of `names`, in order: how many were controls of refused charts, and
/// a message for each that failed.
fn replay_all(oracle: &Path, dir: &Path, names: &[PathBuf]) -> (usize, Vec<String>) {
    let mut refused = 0;
    let mut failed = Vec::new();
    for path in names {
        let name = path.display();
        let outcome = std::fs::read_to_string(path)
            .map_err(|e| format!("reading it: {e}"))
            .and_then(|text| {
                serde_json::from_str::<Case>(&text).map_err(|e| format!("reading it: {e}"))
            })
            .and_then(|case| {
                replay(oracle, dir, &case)
                    .map_err(|e| format!("{e}\nthe chart:\n{}", outline(&case.statechart)))
            });
        match outcome {
            Ok(None) => refused += 1,
            Ok(Some(_)) => {}
            Err(e) => failed.push(format!("{name}: {e}")),
        }
    }
    (refused, failed)
}

/// The stored form of the generated case `chart`, `seed`, `picks`, with `note`.
fn case_of(chart: &Statechart, seed: u64, picks: &[Index], note: String) -> Result<Case, String> {
    let ir = resolve(chart).map_err(|e| format!("resolve refused the chart: {e}"))?;
    Ok(Case {
        note,
        statechart: chart.clone(),
        chart: ir.to_json().map_err(|e| format!("the envelope: {e}"))?,
        script: script_of(chart, &ir, seed, picks),
        refused: None,
    })
}

/// Write `case` into `corpus` under a name drawn from its chart and script, unless a case of
/// that name is there. Returns the path.
fn keep(corpus: &Path, case: &Case) -> Result<PathBuf, String> {
    let key = serde_json::to_string(&(&case.chart, &case.script))
        .map_err(|e| format!("the case: {e}"))?;
    let path = corpus.join(format!("{:016x}.json", fnv(0, 0, &key)));
    if path.exists() {
        return Ok(path);
    }
    let mut text = serde_json::to_string_pretty(case).map_err(|e| format!("the case: {e}"))?;
    text.push('\n');
    std::fs::create_dir_all(corpus).map_err(|e| format!("creating {}: {e}", corpus.display()))?;
    std::fs::write(&path, text).map_err(|e| format!("writing {}: {e}", path.display()))?;
    Ok(path)
}

#[test]
#[ignore = "runs the Lean model, built outside the crate: set SCXML_LEAN_ORACLE to its executable"]
fn the_interpreter_and_the_validator_agree_with_the_lean_model() {
    let (oracle, cases, seed) = setup();
    let (corpus, least) = regressions_dir();
    let names = stored_cases(&corpus, least).unwrap_or_else(|e| panic!("the stored cases: {e}"));
    let dir = scratch_dir("runs");
    std::fs::create_dir_all(&dir).expect("the scratch folder");
    let clean = || {
        for name in ["chart.json", "script.json"] {
            let _ = std::fs::remove_file(dir.join(name));
        }
        let _ = std::fs::remove_dir(&dir);
    };

    let stored = names.len();
    let (refused, failed) = replay_all(&oracle, &dir, &names);
    if !failed.is_empty() {
        clean();
        panic!(
            "{} of the {stored} stored cases in {} no longer agree:\n\n{}",
            failed.len(),
            corpus.display(),
            failed.join("\n\n")
        );
    }
    eprintln!(
        "the {stored} stored cases in {} pass: {} agree, {refused} refused charts are refused",
        corpus.display(),
        stored - refused
    );

    let mut runner = runner_of(cases, seed);
    let tally = RefCell::new(Tally::default());
    let run_case = |chart: &Statechart, s: u64, picks: &[Index]| -> Result<Agreed, String> {
        let ir = resolve(chart).map_err(|e| format!("resolve refused the chart: {e}"))?;
        compare(&oracle, &dir, chart, &ir, &script_of(chart, &ir, s, picks))
    };
    let result = runner.run(&arb_case(), |(chart, s, picks)| {
        match run_case(&chart, s, &picks) {
            Ok(agreed) => {
                tally.borrow_mut().add(&chart, &agreed);
                Ok(())
            }
            Err(e) => Err(TestCaseError::fail(format!(
                "{e}\nthe chart:\n{}",
                outline(&chart)
            ))),
        }
    });

    match result {
        Ok(()) => {
            clean();
            eprintln!(
                "the Lean model agreed with the interpreter and the validator on {cases} cases \
                 from seed {seed}: {:#?}",
                tally.borrow()
            );
        }
        Err(TestError::Fail(why, (chart, s, picks))) => {
            let kept = match run_case(&chart, s, &picks) {
                Err(found) => {
                    let note = format!("found from generator seed {seed}: {found}");
                    match case_of(&chart, s, &picks, note).and_then(|case| keep(&corpus, &case)) {
                        Ok(path) => format!("kept as {}", path.display()),
                        Err(e) => format!("not kept: {e}"),
                    }
                }
                Ok(_) => "not kept: it agreed when run once more".to_owned(),
            };
            clean();
            panic!(
                "the Lean model differs from the interpreter or the validator (generator seed \
                 {seed}), on the smallest case found (guard seed {s}, picks {picks:?}), {kept}:\n{why}"
            )
        }
        Err(TestError::Abort(why)) => {
            clean();
            panic!("the run gave up: {why}")
        }
    }
}

#[test]
#[ignore = "runs the Lean model, built outside the crate: set SCXML_LEAN_ORACLE to its executable"]
fn compose_builds_the_chart_the_lean_model_composes() {
    let (oracle, cases, seed) = setup();
    let dir = scratch_dir("compose");
    std::fs::create_dir_all(&dir).expect("the scratch folder");
    let tally = RefCell::new(Tally::default());
    // The parts' charts, with the guard seed and the events of the first one's case. `compose`
    // asks for one binding and one data model language; the model has neither.
    let parts =
        (arb_case(), prop::collection::vec(arb_case(), 1..=2)).prop_map(|(first, mut rest)| {
            for (chart, _, _) in &mut rest {
                chart.binding = first.0.binding;
                chart.datamodel_language = first.0.datamodel_language.clone();
            }
            (first, rest)
        });
    let result = runner_of(cases, seed).run(&parts, |((first, s, picks), rest)| {
        let names = ["a", "b", "c"];
        let charts = std::iter::once(&first).chain(rest.iter().map(|(chart, _, _)| chart));
        let parts: Vec<(&str, &Statechart)> = names.into_iter().zip(charts).collect();
        let check = || -> Result<(), String> {
            let both = compose("both", &parts).map_err(|e| format!("compose refused: {e}"))?;
            let ir = resolve(&both).map_err(|e| format!("resolve refused the result: {e}"))?;
            let answer = oracle_compose(&oracle, &dir, "both", &ir, &parts)?;
            if let Some(difference) = answer.difference {
                return Err(format!(
                    "the model and compose build different charts, the model's first: {difference}"
                ));
            }
            if answer.parts_separated && !answer.separated {
                return Err(
                    "every part is Chart.HistorySeparated, and the composed chart is not".into(),
                );
            }
            let agreed = compare(&oracle, &dir, &both, &ir, &script_of(&both, &ir, s, &picks))?;
            tally.borrow_mut().add(&both, &agreed);
            Ok(())
        };
        check().map_err(|e| {
            let charts: Vec<String> = parts
                .iter()
                .map(|(name, part)| format!("{name}:\n{}", outline(part)))
                .collect();
            TestCaseError::fail(format!("{e}\nthe parts:\n{}", charts.join("\n")))
        })
    });
    let _ = std::fs::remove_dir_all(&dir);
    match result {
        Ok(()) => eprintln!(
            "the Lean model composed as compose does, and ran the result as the interpreter does, \
             on {cases} cases from seed {seed}: {:#?}",
            tally.borrow()
        ),
        Err(TestError::Fail(why, _)) => {
            panic!("generator seed {seed}, on the smallest case found:\n{why}")
        }
        Err(TestError::Abort(why)) => panic!("the run gave up: {why}"),
    }
}

/// The most nodes the graph test asks for: past it, both sides stop at the same edge.
const NODES: usize = 200;

/// What the graph test covered.
#[derive(Debug, Default)]
struct GraphTally {
    cases: usize,
    complete: usize,
    nodes: usize,
    edges: usize,
    separated: usize,
    /// Those of them with a row whose targets only `Chart.exitPair` admits.
    separated_by_exits: usize,
    /// Charts that are not `Chart.HistorySeparated` and that the graph proves legal.
    proved_by_graph_alone: usize,
    /// Charts that lose a move, or their first entry, to a refusal.
    with_refused_move: usize,
    steps_found_among_nodes: usize,
    states_never_active: usize,
    of_them_reported_by_the_validator: usize,
}

/// A configuration and the history record it is reached with, by state id.
type NodeById = (Vec<String>, BTreeMap<String, Vec<String>>);

/// The first configuration and record of `run` that is no node of `graph`.
fn step_outside(ir: &ResolvedChart, graph: &Graphed, run: &[Seen]) -> Option<String> {
    let id = |s: &usize| ir.states[*s].id.to_string();
    let nodes: BTreeSet<NodeById> = graph
        .nodes
        .iter()
        .map(|node| {
            let mut active: Vec<String> = node.active.iter().map(id).collect();
            active.sort();
            let history = node
                .history
                .iter()
                .map(|(h, held)| (id(h), held.iter().map(id).collect()))
                .collect();
            (active, history)
        })
        .collect();
    run.iter().filter(|seen| !seen.livelock).find_map(|seen| {
        (!nodes.contains(&(seen.configuration.clone(), seen.history.clone())))
            .then(|| format!("a step ends in {seen:?}, which is no node of the complete graph"))
    })
}

#[test]
#[ignore = "runs the Lean model, built outside the crate: set SCXML_LEAN_ORACLE to its executable"]
fn configuration_graph_builds_the_graph_of_the_lean_model() {
    let (oracle, cases, seed) = setup();
    let dir = scratch_dir("graph");
    std::fs::create_dir_all(&dir).expect("the scratch folder");
    let tally = RefCell::new(GraphTally::default());
    let check = |chart: &Statechart, script: &[Step]| -> Result<(), String> {
        let ir = resolve(chart).map_err(|e| format!("resolve refused: {e}"))?;
        let mut command = Command::new(&oracle);
        command
            .arg("--graph")
            .arg(NODES.to_string())
            .arg(write_ir(&dir, "graph.json", &ir)?);
        let answer: Answered = answer_of(command)?;
        let model = &answer.graph;
        let ours = graph_of(&ir, NODES)?;
        if let Some(difference) = graph_difference(model, &ours) {
            return Err(format!(
                "the model and configuration_graph build different graphs, the model's \
                 first: {difference}"
            ));
        }
        if answer.separated && !answer.refuses_none {
            return Err(
                "the chart is Chart.HistorySeparated, and the model refuses a move of it"
                    .to_owned(),
            );
        }
        let never: Vec<&str> = (0..ir.states.len())
            .filter(|s| !ours.ever_active.contains(s))
            .filter(|&s| !matches!(ir.states[s].kind, StateKind::History(_)))
            .map(|s| ir.states[s].id.as_str())
            .collect();
        let reported = reported_unreachable(chart);
        if let Some(id) = reported.iter().find(|id| !never.contains(&id.as_str())) {
            return Err(format!(
                "validate_all reports {id} unreachable, and a node of the graph holds it"
            ));
        }
        let agreed = compare(&oracle, &dir, chart, &ir, script)?;
        if answer.proved_accepted && agreed.refused {
            return Err(
                "the model accepts every move of its complete graph, and a run ends in an \
                 illegal entry"
                    .to_owned(),
            );
        }
        if model.complete
            && let Some(outside) = step_outside(&ir, model, &agreed.run)
        {
            return Err(outside);
        }
        let mut tally = tally.borrow_mut();
        tally.cases += 1;
        tally.complete += usize::from(model.complete);
        tally.nodes += model.nodes.len();
        tally.edges += model.edges.len();
        tally.separated += usize::from(answer.separated);
        tally.separated_by_exits += usize::from(answer.separated_by_exits);
        tally.proved_by_graph_alone += usize::from(answer.proved_accepted && !answer.separated);
        tally.with_refused_move += usize::from(!answer.refuses_none);
        if model.complete {
            tally.steps_found_among_nodes += agreed.run.len();
            tally.states_never_active += never.len();
            tally.of_them_reported_by_the_validator += reported.len();
        }
        Ok(())
    };
    // The stored cases first, whose graphs lose a move to a refusal more often than those drawn.
    let stored = each_stored(|case| check(&case.statechart, &case.script)).map(|()| tally.take());
    let stored = stored.unwrap_or_else(|e| {
        let _ = std::fs::remove_dir_all(&dir);
        panic!("the stored cases: {e}")
    });
    assert!(
        !in_tree() || stored.with_refused_move > 0,
        "no graph of a stored case loses a move"
    );
    let result = runner_of(cases, seed).run(&arb_case(), |(chart, s, picks)| {
        let ir =
            resolve(&chart).map_err(|e| TestCaseError::fail(format!("resolve refused: {e}")))?;
        check(&chart, &script_of(&chart, &ir, s, &picks))
            .map_err(|e| TestCaseError::fail(format!("{e}\nthe chart:\n{}", outline(&chart))))
    });
    let _ = std::fs::remove_dir_all(&dir);
    match result {
        Ok(()) => {
            let tally = tally.into_inner();
            assert!(tally.complete > 0, "no complete graph was compared");
            eprintln!(
                "the Lean model built the graph configuration_graph builds on the stored cases: \
                 {stored:#?}\nand on {cases} cases from seed {seed}: {tally:#?}"
            );
        }
        Err(TestError::Fail(why, _)) => {
            panic!("generator seed {seed}, on the smallest case found:\n{why}")
        }
        Err(TestError::Abort(why)) => panic!("the run gave up: {why}"),
    }
}

// ── The flat lists ──────────────────────────────────────────────────────────

/// The oracle's answer for a chart and the lists `flatten` gives of it: the first place where
/// they and the model's `Chart.flatten` differ, whether the lists drop nothing
/// (`Chart.Lossless`), and the first place where the chart this test rebuilds from them and the
/// model's `Flat.read` differ.
#[derive(Debug, Deserialize)]
struct Flattened {
    difference: Option<String>,
    lossless: bool,
    rebuilt_difference: Option<String>,
}

/// A row of `flatten` with its event and its guard as `resolve` reads them: the event as the
/// IR's canonical descriptors, and the guard trimmed, an empty one being none.
#[derive(Serialize)]
struct ReadRow<'a> {
    source: &'a str,
    target: &'a str,
    descriptors: Vec<EventDescriptor>,
    guard: Option<&'a str>,
}

impl<'a> ReadRow<'a> {
    fn of(row: &'a FlatTransition) -> Self {
        Self {
            source: &row.source,
            target: &row.target,
            descriptors: row
                .event
                .as_deref()
                .and_then(EventDescriptor::parse_list)
                .unwrap_or_default(),
            guard: row
                .guard
                .as_deref()
                .map(str::trim)
                .filter(|g| !g.is_empty()),
        }
    }
}

/// The chart with each target list in document order and without repeats, as `resolve` reads it:
/// the order `Chart.flatten` lists the targets in.
fn ordered_targets(mut chart: Statechart) -> Statechart {
    let order: BTreeMap<String, usize> = chart
        .iter_all_states()
        .enumerate()
        .map(|(at, s)| (s.id.to_string(), at))
        .collect();
    fn walk(state: &mut State, order: &BTreeMap<String, usize>) {
        for t in &mut state.transitions {
            t.targets.sort_by_key(|x| order.get(x.as_str()));
            t.targets.dedup();
        }
        state.children.iter_mut().for_each(|c| walk(c, order));
    }
    chart.states.iter_mut().for_each(|s| walk(s, &order));
    chart
}

/// The chart with what `flatten` drops removed: no raise, no transition without a target, only
/// the first target of a transition that is no default, no `initial` on a compound state and,
/// unless `keep_types`, external transitions only.
fn plain(mut chart: Statechart, keep_types: bool) -> Statechart {
    fn walk(state: &mut State, keep_types: bool) {
        state.on_entry.clear();
        state.on_exit.clear();
        state.initial_actions.clear();
        state.initial.clear();
        let is_history = matches!(state.kind, StateKind::History(_));
        state.transitions.retain(|t| !t.targets.is_empty());
        for t in &mut state.transitions {
            t.actions.clear();
            if !keep_types {
                t.transition_type = TransitionType::External;
            }
            if !is_history {
                t.targets.truncate(1);
            }
        }
        state.children.iter_mut().for_each(|c| walk(c, keep_types));
    }
    chart.states.iter_mut().for_each(|s| walk(s, keep_types));
    chart
}

/// The chart the lists describe when they drop nothing, as `Flat.read` reads them: one external
/// transition for each row, and one default for all the rows of a history state.
fn rebuilt(like: &Statechart, states: &[FlatState], rows: &[FlatTransition]) -> Statechart {
    fn below(parent: Option<&str>, states: &[FlatState], rows: &[FlatTransition]) -> Vec<State> {
        states
            .iter()
            .filter(|s| s.parent.as_deref() == parent)
            .map(|s| {
                let mut state = State::atomic(s.id.clone());
                state.kind = s.kind;
                state.children = below(Some(s.id.as_str()), states, rows);
                for row in rows.iter().filter(|r| r.source == s.id) {
                    match state.transitions.first_mut() {
                        Some(default) if matches!(s.kind, StateKind::History(_)) => {
                            default.targets.push(row.target.clone());
                        }
                        _ => {
                            let mut t = Transition::eventless(row.target.clone());
                            t.event = row.event.clone();
                            t.guard = row.guard.clone();
                            state.transitions.push(t);
                        }
                    }
                }
                state
            })
            .collect()
    }
    let mut chart = like.clone();
    chart.states = below(None, states, rows);
    chart.initial = states
        .iter()
        .filter(|s| s.initial)
        .map(|s| s.id.clone())
        .collect();
    chart
}

/// The interpreter's answers to the steps of a script.
type Run = Vec<Option<Seen>>;

/// The interpreter's run of `script` on the chart `ir`: its answer to each step up to one that
/// hits the bound, and `None` for a microstep it refuses as `StepError::IllegalEntry`, which ends
/// the run.
fn run_of(ir: &ResolvedChart, script: &[Step]) -> Result<Run, String> {
    Ok(run_in_full(ir, script)?.run)
}

/// A run with what the comparison with the model leaves out.
struct Ran {
    run: Run,
    /// The actions of its steps in the order they ran, each with the state that owns it.
    actions: Vec<String>,
    /// Why the last microstep was refused as `StepError::IllegalEntry`.
    refusal: Option<&'static str>,
}

/// [`run_of`], with the actions and the reason of a refusal.
fn run_in_full(ir: &ResolvedChart, script: &[Step]) -> Result<Ran, String> {
    let mut actions = Vec::new();
    let mut refusal = None;
    let machine = Machine::try_new(ir).map_err(|e| format!("the machine refused: {e}"))?;
    let mut at: Option<Configuration> = None;
    let mut run = Vec::new();
    for line in script {
        let evaluator = Guards(
            ir.guards
                .iter()
                .map(|g| line.guards.iter().any(|h| h == g.as_str()))
                .collect(),
        );
        let env = Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
        let result = match (&at, &line.event) {
            (Some(cfg), Some(e)) => machine.step(cfg, &Event::new(e.as_str()), &env),
            _ => machine.initial(&env),
        };
        if let Err(StepError::IllegalEntry { reason, .. }) = &result {
            refusal = Some(*reason);
            run.push(None);
            break;
        }
        if let Ok(r) = &result {
            actions.extend(
                r.actions
                    .iter()
                    .map(|a| format!("{}: {:?}", a.state, ir.actions[a.id.index()])),
            );
        }
        let next = result.as_ref().ok().map(configuration_of);
        let seen = interpreted(result, at.is_none())?;
        let stop = seen.livelock;
        run.push(Some(seen));
        match next {
            Some(cfg) if !stop => at = Some(cfg),
            _ => break,
        }
    }
    Ok(Ran {
        run,
        actions,
        refusal,
    })
}

/// What the test of the flat lists covered.
#[derive(Debug, Default)]
struct FlatTally {
    charts: usize,
    states: usize,
    rows: usize,
    lossless: usize,
    lossless_steps: usize,
    lossless_microsteps: usize,
    lossless_with_history: usize,
    lossless_with_parallel: usize,
    /// Charts whose lists drop something, and of them those whose rebuilt chart `resolve` refuses
    /// or that makes another run.
    lossy: usize,
    lossy_rebuilt_refused: usize,
    lossy_run_differs: usize,
}

#[test]
#[ignore = "runs the Lean model, built outside the crate: set SCXML_LEAN_ORACLE to its executable"]
fn flatten_lists_what_the_lean_model_lists_and_keeps_the_runs_it_says() {
    let (oracle, cases, seed) = setup();
    let dir = scratch_dir("flatten");
    std::fs::create_dir_all(&dir).expect("the scratch folder");
    let tally = RefCell::new(FlatTally::default());
    let check = |chart: &Statechart, s: u64, picks: &[Index], drops_nothing: bool| {
        let ir = resolve(chart).map_err(|e| format!("resolve refused: {e}"))?;
        let (states, rows) = flatten(chart);
        let read = rebuilt(chart, &states, &rows);
        let read_ir = resolve(&read);
        let lists = dir.join("lists.json");
        let read_rows: Vec<ReadRow<'_>> = rows.iter().map(ReadRow::of).collect();
        let text =
            serde_json::to_string(&(&states, &read_rows)).map_err(|e| format!("lists: {e}"))?;
        std::fs::write(&lists, text).map_err(|e| format!("writing the lists: {e}"))?;
        let mut command = Command::new(&oracle);
        command
            .arg("--flatten")
            .arg(write_ir(&dir, "chart.json", &ir)?)
            .arg(&lists);
        if let Ok(read_ir) = &read_ir {
            command.arg(write_ir(&dir, "rebuilt.json", read_ir)?);
        }
        let answer: Flattened = answer_of(command)?;
        if let Some(difference) = answer.difference {
            return Err(format!(
                "the model and flatten list the chart differently, the model's first: {difference}"
            ));
        }
        if let Some(difference) = answer.rebuilt_difference {
            return Err(format!(
                "the model and this test read the lists differently, the model's first: \
                 {difference}"
            ));
        }
        if drops_nothing && !answer.lossless {
            return Err("the lists drop nothing of the chart, and it is not lossless".to_owned());
        }
        let script = script_of(chart, &ir, s, picks);
        let mine = run_of(&ir, &script)?;
        let mut tally = tally.borrow_mut();
        tally.charts += 1;
        tally.states += states.len();
        tally.rows += rows.len();
        if !answer.lossless {
            tally.lossy += 1;
            match read_ir {
                Ok(read_ir) => {
                    tally.lossy_run_differs += usize::from(run_of(&read_ir, &script)? != mine);
                }
                Err(_) => tally.lossy_rebuilt_refused += 1,
            }
            return Ok(());
        }
        let read_ir = read_ir.map_err(|e| {
            format!("the chart is lossless, and resolve refused the one read back: {e}")
        })?;
        let theirs = run_of(&read_ir, &script)?;
        if mine != theirs {
            return Err(format!(
                "the chart is lossless, and the one read back from its lists makes another run:\n \
                 the chart: {mine:#?}\n read back: {theirs:#?}"
            ));
        }
        tally.lossless += 1;
        tally.lossless_steps += mine.len();
        tally.lossless_microsteps += mine.iter().flatten().map(|s| s.microsteps).sum::<usize>();
        let has = |is: fn(&StateKind) -> bool| usize::from(states.iter().any(|s| is(&s.kind)));
        tally.lossless_with_history += has(|k| matches!(k, StateKind::History(_)));
        tally.lossless_with_parallel += has(|k| *k == StateKind::Parallel);
        Ok(())
    };
    let result = runner_of(cases, seed).run(&arb_case(), |(chart, s, picks)| {
        // The chart as generated, whose lists nearly always drop something; the chart with what
        // they would drop removed but for the types, so that a type alone decides; and the chart
        // with that removed too.
        let chart = ordered_targets(chart);
        let typed = plain(chart.clone(), true);
        let stripped = plain(chart.clone(), false);
        for (chart, drops_nothing) in [(&chart, false), (&typed, false), (&stripped, true)] {
            if resolve(chart).is_err() {
                continue;
            }
            check(chart, s, &picks, drops_nothing).map_err(|e: String| {
                TestCaseError::fail(format!("{e}\nthe chart:\n{}", outline(chart)))
            })?;
        }
        Ok(())
    });
    let _ = std::fs::remove_dir_all(&dir);
    match result {
        Ok(()) => eprintln!(
            "flatten listed what the Lean model lists, and every lossless chart ran as the one \
             read back from its lists, on {cases} cases from seed {seed}: {:#?}",
            tally.borrow()
        ),
        Err(TestError::Fail(why, _)) => {
            panic!("generator seed {seed}, on the smallest case found:\n{why}")
        }
        Err(TestError::Abort(why)) => panic!("the run gave up: {why}"),
    }
}

// ── Two charts compared ─────────────────────────────────────────────────────

/// The oracle's answer for two charts: whether they are `Chart.equivalent`, whether they are
/// `Chart.alike`, which leaves out the order of the lists that name states, whether both are
/// `Chart.HistorySeparated`, and whether the entries by default of both are
/// `Chart.EntrySeparated`, under which `Chart.alike_steps` says that alike charts take and refuse
/// the same steps.
#[derive(Debug, Deserialize)]
struct Compared {
    equivalent: bool,
    alike: bool,
    separated: bool,
    entries_separated: bool,
}

/// What the test of the comparison covered.
#[derive(Debug, Default)]
struct DiffTally {
    pairs: usize,
    /// Pairs `is_equivalent` calls equal; those of the pairs run whose lists name states in
    /// another order; those of these whose charts are not both `Chart.HistorySeparated`; and the
    /// pairs run that end in a refused step.
    equal: usize,
    lists_reordered: usize,
    lists_reordered_not_separated: usize,
    refused: usize,
    /// Pairs the model calls equal and `is_equivalent` does not.
    equal_in_the_model_alone: usize,
    steps: usize,
    microsteps: usize,
    /// Pairs neither calls equal or alike, and those of them that run apart.
    different: usize,
    different_run_apart: usize,
}

/// The chart with a transition without a target on one event, `both`, added to one state in two, as
/// `seed` draws them, so that one microstep takes a transition of a state and one of a state in a
/// region below it; and each transition, history defaults included, raising one of the events
/// `names` holds, so that a run shows the order of their content.
fn with_content(mut chart: Statechart, seed: u64, names: &[String]) -> Statechart {
    fn walk(state: &mut State, seed: u64, names: &[String]) {
        let id = state.id.to_string();
        let mut drawn = (0u64..).map(|index| fnv(seed, index, &id));
        let below = u64::try_from(state.children.len()).unwrap_or(0) + 1;
        let place = drawn.next().unwrap_or(0) % below;
        let hears = !id.starts_with("deck")
            && drawn.next().is_some_and(|n| n.is_multiple_of(2))
            && matches!(
                state.kind,
                StateKind::Compound | StateKind::Parallel | StateKind::Atomic
            );
        if hears {
            let mut both = Transition::new("both", "");
            both.targets.clear();
            both.children_before = u32::try_from(place).unwrap_or(0);
            let at = state
                .transitions
                .partition_point(|t| t.children_before <= both.children_before);
            state.transitions.insert(at, both);
        }
        for (t, n) in state.transitions.iter_mut().zip(drawn) {
            let name = n
                .checked_rem(u64::try_from(names.len()).unwrap_or(0))
                .and_then(|n| names.get(usize::try_from(n).ok()?));
            t.actions = name
                .map(|name| Action::raise(name.as_str()))
                .into_iter()
                .collect();
        }
        state.children.iter_mut().for_each(|c| walk(c, seed, names));
    }
    chart.states.iter_mut().for_each(|s| walk(s, seed, names));
    chart
}

/// The chart without the content of its transitions, each of which stands before the children.
fn without_content(mut chart: Statechart) -> Statechart {
    fn walk(state: &mut State) {
        for t in &mut state.transitions {
            t.actions.clear();
            t.children_before = 0;
        }
        state.children.iter_mut().for_each(walk);
    }
    chart.states.iter_mut().for_each(walk);
    chart
}

/// The chart as a region beside an idle one, below a compound state `deck` that has another child
/// and hears the event of [`with_content`] through the idle region: so a microstep may take a
/// transition of `deck` with those of the chart. Few generated charts hold a parallel state beside
/// another child of a compound state.
fn below_a_deck(mut chart: Statechart) -> Statechart {
    let mut region = State::compound("deck_chart", "", std::mem::take(&mut chart.states));
    region.initial = std::mem::take(&mut chart.initial);
    let pair = State::parallel("deck_pair", vec![region, State::atomic("deck_idle")]);
    let children = vec![pair, State::atomic("deck_other")];
    let mut deck = State::compound("deck", "deck_pair", children);
    let mut both = Transition::new("both", "");
    both.targets.clear();
    both.children_before = 1;
    deck.transitions.push(both);
    chart.initial = vec!["deck".into()];
    chart.states = vec![deck];
    chart
}

/// The chart [`below_a_deck`] and [`with_content`], and that chart with children moved where the order of content alone
/// decides: [`without_content`], `is_equivalent` calls the two equal.
fn by_content(chart: &Statechart, seed: u64) -> (Statechart, Statechart, usize) {
    let names = event_names(chart);
    let loud = with_content(below_a_deck(chart.clone()), seed, &names);
    let silent = without_content(loud.clone());
    let (moved, count) = reorder_children(&loud, seed, |c| {
        is_equivalent(&silent, &without_content(c.clone()))
    });
    (loud, moved, count)
}

#[test]
#[ignore = "runs the Lean model, built outside the crate: set SCXML_LEAN_ORACLE to its executable"]
fn charts_the_crate_calls_equivalent_are_equivalent_in_the_lean_model() {
    let (oracle, cases, seed) = setup();
    let dir = scratch_dir("equivalent");
    std::fs::create_dir_all(&dir).expect("the scratch folder");
    let tally = RefCell::new(DiffTally::default());
    let check = |chart: &Statechart, other: &Statechart, script: &[Step]| {
        let ir = resolve(chart).map_err(|e| format!("resolve refused: {e}"))?;
        let other_ir = resolve(other).map_err(|e| format!("resolve refused the other: {e}"))?;
        let mut command = Command::new(&oracle);
        command
            .arg("--equivalent")
            .arg(write_ir(&dir, "chart.json", &ir)?)
            .arg(write_ir(&dir, "other.json", &other_ir)?);
        let model: Compared = answer_of(command)?;
        let ours = is_equivalent(chart, other);
        if !model.entries_separated {
            return Err(NOT_SEPARATED.to_owned());
        }
        if ours && !model.alike {
            return Err("is_equivalent calls the charts equal, the model does not".to_owned());
        }
        // The reason of a refusal is the first found, which follows the order of the states.
        let steps_and_actions = |ir| run_in_full(ir, script).map(|r| (r.run, r.actions));
        let mine = steps_and_actions(&ir)?;
        let theirs = steps_and_actions(&other_ir)?;
        let equal = ours || model.equivalent || model.alike;
        if equal && mine != theirs {
            return Err(format!(
                "the charts are equal (is_equivalent: {ours}, the model: {model:?}), and their \
                 runs are not:\n one: {mine:#?}\n other: {theirs:#?}"
            ));
        }
        let mut tally = tally.borrow_mut();
        tally.pairs += 1;
        if equal {
            tally.equal += usize::from(ours);
            tally.lists_reordered += usize::from(!model.equivalent);
            tally.lists_reordered_not_separated +=
                usize::from(!model.equivalent && !model.separated);
            tally.refused += usize::from(mine.0.iter().any(Option::is_none));
            tally.equal_in_the_model_alone += usize::from(!ours);
            tally.steps += mine.0.len();
            tally.microsteps += mine.0.iter().flatten().map(|s| s.microsteps).sum::<usize>();
        } else {
            tally.different += 1;
            tally.different_run_apart += usize::from(mine != theirs);
        }
        Ok(())
    };
    let show = |e: String, one: &Statechart, other: &Statechart| {
        format!(
            "{e}\nthe chart:\n{}\nthe other:\n{}",
            outline(one),
            outline(other)
        )
    };
    // The stored cases first, whose runs end in a refused step more often than those drawn.
    let stored = each_stored(|case| {
        let chart = &case.statechart;
        for s in 0..4 {
            let (other, moved) = reorder_children(chart, s, |c| is_equivalent(chart, c));
            if moved > 0 {
                check(chart, &other, &case.script).map_err(|e| show(e, chart, &other))?;
            }
        }
        Ok(())
    })
    .map(|()| tally.take());
    let stored = stored.unwrap_or_else(|e| {
        let _ = std::fs::remove_dir_all(&dir);
        panic!("the stored cases: {e}")
    });
    assert!(
        !in_tree() || stored.refused > 0,
        "no stored pair ends in a refused step"
    );
    let drawn = (arb_case(), arb_dense());
    let result = runner_of(cases, seed).run(&drawn, |((chart, s, picks), dense)| {
        let dense = dense.chart;
        let dense_kept = reorder_children(&dense, s, |c| is_equivalent(&dense, c));
        let kept = reorder_children(&chart, s, |c| is_equivalent(&chart, c));
        let any = reorder_children(&chart, s, |c| resolve(c).is_ok());
        let (loud, by_content, by_content_moved) = by_content(&chart, s);
        for (one, (other, moved)) in [
            (&chart, kept),
            (&chart, any),
            (&loud, (by_content, by_content_moved)),
            (&dense, dense_kept),
        ] {
            if moved == 0 {
                continue;
            }
            // The event `both` after each step, for the charts `with_content` gives.
            let script = resolve(one)
                .map(|ir| script_of(one, &ir, s, &picks))
                .map_err(|e| TestCaseError::fail(format!("resolve refused: {e}")))?;
            let script: Vec<Step> = script
                .into_iter()
                .flat_map(|step| {
                    let guards = step.guards.clone();
                    let both = Some("both".to_owned());
                    [
                        step,
                        Step {
                            event: both,
                            guards,
                        },
                    ]
                })
                .collect();
            check(one, &other, &script).map_err(|e| TestCaseError::fail(show(e, one, &other)))?;
        }
        Ok(())
    });
    let _ = std::fs::remove_dir_all(&dir);
    match result {
        Ok(()) => eprintln!(
            "the Lean model calls equal what is_equivalent does, and equal charts ran alike, on \
             the stored cases: {stored:#?}\nand on {cases} cases from seed {seed}: {:#?}",
            tally.borrow()
        ),
        Err(TestError::Fail(why, _)) => {
            panic!("generator seed {seed}, on the smallest case found:\n{why}")
        }
        Err(TestError::Abort(why)) => panic!("the run gave up: {why}"),
    }
}

// ── The exact condition ─────────────────────────────────────────────────────

/// The interpreter's reason for refusing a microstep by a target list that stands for a state and
/// one below it.
const TARGET_BELOW: &str = "a target with another target below it";

/// The sixth test must reach a refusal of each kind on one drawn case in this many. The generator
/// reaches the rarer kind on about one in 60.
const CASES_PER_REFUSAL: u32 = 200;

/// The most pairs of configuration and record a search of the sixth test holds.
const PAIRS: usize = 2000;

/// What the oracle's search `Chart.runGraph` finds of a chart: whether the chart is
/// `Chart.HistorySeparated`, whether its entries by default are `Chart.EntrySeparated`, whether
/// the search is complete, and the microsteps that lead to the first one found that the model does
/// not accept, that one included.
#[derive(Debug, Deserialize)]
struct Searched {
    separated: bool,
    entries_separated: bool,
    complete: bool,
    pairs: usize,
    refused: Option<Vec<Step>>,
}

impl Searched {
    /// `Err` when the chart is `Chart.HistorySeparated` and the model refuses a step of a run.
    fn check_separated(&self) -> Result<(), String> {
        match &self.refused {
            Some(run) if self.separated => Err(format!(
                "the chart is Chart.HistorySeparated, and the model does not accept the last \
                 microstep of this run: {run:?}"
            )),
            _ => Ok(()),
        }
    }
}

/// What the sixth test covered.
#[derive(Debug, Default)]
struct RunsTally {
    charts: usize,
    complete: usize,
    pairs: usize,
    separated: usize,
    never_refused_not_separated: usize,
    refused: usize,
    /// Of `refused`, the charts whose microstep is refused for a target with another below it.
    refused_target_below: usize,
    steps_of_charts_never_refused: usize,
    /// Charts with a row back in that `resolve` refuses, and that are `Chart.WF`.
    with_refused_row: usize,
    with_refused_row_separated: usize,
    with_refused_row_refused: usize,
}

impl RunsTally {
    /// Run the interpreter on what `found` says of the chart `ir`, and on `script` when the model
    /// accepts every run.
    fn check(
        &mut self,
        found: &Searched,
        ir: &ResolvedChart,
        script: &[Step],
    ) -> Result<(), String> {
        found.check_separated()?;
        if !found.entries_separated {
            return Err(NOT_SEPARATED.to_owned());
        }
        self.charts += 1;
        self.complete += usize::from(found.complete);
        self.pairs += found.pairs;
        self.separated += usize::from(found.separated);
        // Why the last microstep of `steps` is refused, when it is and none before it.
        let refused = |steps: &[Step]| -> Result<Option<&'static str>, String> {
            let start = Step {
                event: None,
                guards: Vec::new(),
            };
            let script: Vec<Step> = [start].into_iter().chain(steps.iter().cloned()).collect();
            let ran = run_in_full(ir, &script)?;
            match ran.run.iter().position(Option::is_none) {
                None => Ok(None),
                Some(at) if at == steps.len() => Ok(ran.refusal),
                Some(at) => Err(format!(
                    "the interpreter refuses step {at} of {steps:?}, which the model completes"
                )),
            }
        };
        if let Some(steps) = &found.refused {
            let Some(reason) = refused(steps)? else {
                return Err(format!(
                    "the model does not accept the last microstep of its run {steps:?}, and the \
                     interpreter completes it"
                ));
            };
            self.refused += 1;
            self.refused_target_below += usize::from(reason == TARGET_BELOW);
        }
        if found.complete && found.refused.is_none() {
            let run = run_of(ir, script)?;
            if run.iter().any(Option::is_none) {
                return Err(format!(
                    "the model accepts every microstep of every run, and the interpreter refuses \
                     one of {script:?}"
                ));
            }
            self.never_refused_not_separated += usize::from(!found.separated);
            self.steps_of_charts_never_refused += run.len();
        }
        Ok(())
    }
}

/// What the oracle finds of the runs of each of `charts`: `None` for one that fails `Chart.wf`.
fn searched(
    oracle: &Path,
    dir: &Path,
    charts: &[ResolvedChart],
) -> Result<Vec<Option<Searched>>, String> {
    let mut command = Command::new(oracle);
    command.arg("--runs").arg(PAIRS.to_string());
    for (k, ir) in charts.iter().enumerate() {
        command.arg(write_ir(dir, &format!("{k}.json"), ir)?);
    }
    answer_of(command)
}

/// The chart of `dense` with its refused row `k` back in, as an IR `resolve` does not give: the
/// chart is resolved with the state itself as the row's one target, and the targets written then.
fn with_refused_row(dense: &Dense, k: usize) -> Result<ResolvedChart, String> {
    let (path, row) = &dense.refused[k];
    let mut chart = dense.chart.clone();
    let state = dense_gen::at(&mut chart, path);
    let place = state.transitions.len();
    let source = state.id.to_string();
    let mut own = row.clone();
    own.targets = vec![state.id.clone()];
    state.transitions.push(own);
    let mut ir = resolve(&chart).map_err(|e| format!("resolve refused a self transition: {e}"))?;
    let targets = (0..ir.states.len())
        .filter(|&s| row.targets.contains(&ir.states[s].id))
        .filter_map(|s| ir.state_id(ir.states[s].id.as_str()))
        .collect();
    let at = (0..ir.transitions.len())
        .filter(|&t| ir.states[ir.transitions[t].source.index()].id == source.as_str())
        .nth(place)
        .ok_or("the row is not in the table")?;
    ir.transitions[at].targets = targets;
    Ok(ir)
}

/// Ask for the runs of each stored case but the control of a refused chart.
fn check_stored_runs(oracle: &Path, dir: &Path) -> Result<RunsTally, String> {
    let mut tally = RunsTally::default();
    each_stored(|case| {
        let ir = resolve(&case.statechart).map_err(|e| format!("resolve refused: {e}"))?;
        match searched(oracle, dir, std::slice::from_ref(&ir))?.first() {
            Some(Some(found)) => tally.check(found, &ir, &case.script),
            _ => Err("the chart fails Chart.wf".to_owned()),
        }
    })?;
    Ok(tally)
}

#[test]
#[ignore = "runs the Lean model, built by `lake build` in lean/, as an executable"]
fn the_interpreter_refuses_the_runs_the_lean_model_refuses_and_no_other() {
    let (oracle, cases, seed) = setup();
    let dir = scratch_dir("refused");
    std::fs::create_dir_all(&dir).expect("the scratch folder");
    let stored = check_stored_runs(&oracle, &dir).unwrap_or_else(|e| {
        let _ = std::fs::remove_dir_all(&dir);
        panic!("the stored cases: {e}")
    });
    let tally = RefCell::new(RunsTally::default());
    let drawn = (
        arb_dense(),
        any::<u64>(),
        proptest::collection::vec(any::<Index>(), 0..=8),
    );
    let result = runner_of(cases, seed).run(&drawn, |(dense, s, picks)| {
        let check = || -> Result<(), String> {
            let mut charts =
                vec![resolve(&dense.chart).map_err(|e| format!("resolve refused: {e}"))?];
            for k in 0..dense.refused.len() {
                let (path, row) = &dense.refused[k];
                let mut chart = dense.chart.clone();
                dense_gen::at(&mut chart, path)
                    .transitions
                    .push(row.clone());
                if resolve(&chart).is_ok() {
                    return Err(format!("resolve accepts the row {row:?} drawn as refused"));
                }
                charts.push(with_refused_row(&dense, k)?);
            }
            let found = searched(&oracle, &dir, &charts)?;
            let mut tally = tally.borrow_mut();
            for ((_, row), found) in dense.refused.iter().zip(found.iter().skip(1)) {
                let Some(found) = found else { continue };
                found
                    .check_separated()
                    .map_err(|e| format!("with the refused row {row:?}, {e}"))?;
                tally.with_refused_row += 1;
                tally.with_refused_row_separated += usize::from(found.separated);
                tally.with_refused_row_refused += usize::from(found.refused.is_some());
            }
            let Some(Some(found)) = found.first() else {
                return Err("the chart fails Chart.wf".to_owned());
            };
            let script = script_of(&dense.chart, &charts[0], s, &picks);
            tally.check(found, &charts[0], &script)
        };
        check()
            .map_err(|e| TestCaseError::fail(format!("{e}\nthe chart:\n{}", outline(&dense.chart))))
    });
    let _ = std::fs::remove_dir_all(&dir);
    match result {
        Ok(()) => {
            let tally = tally.into_inner();
            assert!(tally.separated > 0, "no chart was Chart.HistorySeparated");
            assert!(
                tally.never_refused_not_separated > 0,
                "every chart was Chart.HistorySeparated"
            );
            assert!(tally.with_refused_row > 0, "no refused row was read");
            let least = (cases / CASES_PER_REFUSAL) as usize;
            let below = tally.refused_target_below;
            let illegal = tally.refused - below;
            assert!(
                below >= least && illegal >= least,
                "of {cases} drawn charts, {below} reach a target below another one and {illegal} \
                 an illegal configuration, fewer than {least}: the generator misses a refusal"
            );
            eprintln!(
                "the interpreter refused the runs the Lean model refuses and no other, on \
                 the stored cases: {stored:#?}\nand on {cases} cases from seed {seed}: {tally:#?}"
            );
        }
        Err(TestError::Fail(why, _)) => {
            panic!("generator seed {seed}, on the smallest case found:\n{why}")
        }
        Err(TestError::Abort(why)) => panic!("the run gave up: {why}"),
    }
}
