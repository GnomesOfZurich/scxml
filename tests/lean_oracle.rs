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
//! every way in. A projected chart that `resolve` refuses is
//! not drawn; one that `validate` refuses, for an unreachable state or another rule past the
//! structure, is.
//!
//! The case runs on both sides: the interpreter from the start and after each event, each step
//! from the interpreter's own configuration; the oracle reads the resolved chart as the IR's JSON
//! envelope and a script of the same events and guards, and runs from its own. The guards that
//! hold in a step are drawn from the seed, the step's index and the guard's text, three in four.
//! After each step the configurations (as sorted ids), the history records, the microstep counts
//! and whether the run halted or hit the bound must agree. The states `validate_all` reports
//! Unreachable must be those the model's reachability closure leaves out, in document order. A
//! model that reports that its fuel ran short, for the chart or for a step, fails the case. The
//! test fails with the first difference, the chart, the step and both answers, shrunk to a small
//! chart.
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
#![cfg(all(feature = "interpret", feature = "json"))]

#[path = "common/chart_gen.rs"]
pub mod chart_gen;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

use proptest::prelude::*;
use proptest::sample::Index;
use proptest::test_runner::{Config, RngAlgorithm, TestCaseError, TestError, TestRng, TestRunner};
use scxml::interpret::{
    Configuration, Env, Event, GuardContext, GuardError, GuardEvaluator, Limits, Machine,
    StepError, StepResult,
};
use scxml::model::{
    Action, ActionKind, DataModel, DoneData, HistoryKind, State, StateKind, Statechart,
    TransitionType,
};
use scxml::{GuardId, ResolvedChart, ScxmlError, TransitionId, resolve, validate_all};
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

/// A generated chart projected onto the model's fragment that `resolve` accepts, its transitions
/// placed among the children, thinned when a seed is drawn for it, a seed for the guards, and the
/// events of the run.
fn arb_case() -> impl Strategy<Value = (Statechart, u64, Vec<Index>)> {
    (
        (chart_gen::arb_chart_spec(), prop::option::of(any::<u64>()))
            .prop_map(|(spec, thinning)| {
                let chart = place(project(chart_gen::build(&spec)));
                match thinning {
                    Some(seed) => thin(chart, seed),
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
}

/// The oracle's answer for a chart and a script: the states its closure leaves out, in
/// document order, whether its fuel may run short on the chart, and the steps.
#[derive(Debug, Deserialize)]
struct Answer {
    unreachable: Vec<String>,
    out_of_fuel: bool,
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

/// What both sides agreed on for one case.
struct Agreed {
    run: Vec<Seen>,
    unreachable: Vec<String>,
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
        let next = result.as_ref().ok().map(configuration_of);
        let mine = interpreted(result, at.is_none())?;
        let Some(answer) = theirs.steps.get(step) else {
            return Err(format!(
                "after {what}: the oracle stopped, the interpreter answered {mine:#?}"
            ));
        };
        if answer.out_of_fuel {
            return Err(format!("after {what}: the model ran out of fuel"));
        }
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
}

impl Tally {
    fn add(&mut self, chart: &Statechart, agreed: &Agreed) {
        let run = &agreed.run;
        let states: Vec<&State> = chart.iter_all_states().collect();
        let count = |yes: bool| usize::from(yes);
        self.cases += 1;
        self.with_unreachable += count(!agreed.unreachable.is_empty());
        self.unreachable += agreed.unreachable.len();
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

/// The scratch folder of this process.
fn scratch_dir() -> PathBuf {
    std::env::temp_dir().join(format!("lean_oracle-{}", std::process::id()))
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

/// The fewest cases the folder of the stored cases in the tree may hold: the five controls the
/// two sides agree on and the control of a refused chart.
const STORED_IN_TREE: usize = 6;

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
    let Ok(oracle) = std::env::var("SCXML_LEAN_ORACLE") else {
        panic!("SCXML_LEAN_ORACLE names no executable: build lean/ with `lake build` first");
    };
    let oracle = PathBuf::from(oracle);
    let cases = u32::try_from(env_u64("SCXML_LEAN_ORACLE_CASES", 256)).unwrap_or(u32::MAX);
    let seed = env_u64("SCXML_LEAN_ORACLE_SEED", 0);
    let (corpus, least) = regressions_dir();
    let names = stored_cases(&corpus, least).unwrap_or_else(|e| panic!("the stored cases: {e}"));
    let dir = scratch_dir();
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

    let mut bytes = [0u8; 32];
    bytes[..8].copy_from_slice(&seed.to_le_bytes());
    let config = Config {
        cases,
        max_global_rejects: 100_000,
        failure_persistence: None,
        ..Config::default()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::from_seed(RngAlgorithm::ChaCha, &bytes));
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
