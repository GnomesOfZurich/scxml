//! Properties of the interpreter over generated charts and event sequences, against the
//! transcription of the algorithm of Appendix D of the W3C Recommendation in
//! `common/oracle.rs`:
//!
//! - every configuration of a run is a legal configuration of section 3.11;
//! - from the start and after every event, the interpreter's configuration, history record,
//!   ordered actions, microstep count and halt equal the transcription's, and both refuse alike
//!   at the bound on microsteps;
//! - a step is deterministic;
//! - a halted machine answers every further event as halted, with no action;
//! - a step equals the loop over `begin` and `resume` with no event raised by the caller;
//! - a list of targets `validate` refuses is no legal state specification in some run, a history
//!   state read as every value it can take; a list it admits enters one set in any written
//!   order, and the step that takes it reaches a configuration the machine's check accepts.
//!
//! Each comparison has a negative control: the same comparison, against a transcription built
//! with a wrong reading or a host or loop that is wrong, finds a difference on a fixed seed.
//!
//! What the comparison leaves to the caller, as the crate does: the data model, the chart's
//! script, invocations, finalize and autoforward, every send but one to `#_internal`, cancel,
//! and error events. Guards, `<if>` and `<elseif>` conditions, quorums and the items a
//! `<foreach>` visits are answered by a script, which both sides ask alike: it answers from a
//! seed, the index of the step and the text it is asked about (FNV-1a), three times in four
//! for a guard, a condition or a quorum, and 0 to 2 items for a `<foreach>`.
//!
//! The compared charts are the generated charts that `validate` accepts, with nothing left out.
//! Legality is not a comparison: it is asked of every configuration a run of the whole generated
//! chart reaches, whether `validate` accepts it or not. The case count comes from
//! `PROPTEST_CASES` (256 when unset).

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "common/oracle.rs"]
pub mod oracle;

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicUsize, Ordering};

use oracle::{Answer, Fault, Host, Oracle};
use proptest::prelude::*;
use proptest::sample::Index;
use proptest::strategy::ValueTree;
use proptest::test_runner::{RngAlgorithm, TestRng, TestRunner};
use scxml::interpret::{
    Configuration, Env, Event, GuardContext, GuardError, GuardEvaluator, Limits, Machine, Micro,
    Outcome, Phase, Raised, StepError, StepResult,
};
use scxml::model::{
    Action, ActionKind, HistoryKind, SendMessage, State, StateKind, Statechart, Transition,
    ValueOrExpr,
};
use scxml::{GuardId, ResolvedChart, ScxmlError, TransitionId, resolve, validate};

/// The bound on the microsteps of one step, on both sides.
const BOUND: usize = 64;

/// A generated chart that `validate` accepts, a seed for the script, and the events of the run.
fn arb_run() -> impl Strategy<Value = (Statechart, u64, Vec<Index>)> {
    (
        chart_gen::arb_chart().prop_filter("the chart passes validate", |c| validate(c).is_ok()),
        any::<u64>(),
        prop::collection::vec(any::<Index>(), 0..=8),
    )
}

/// A generated chart as it is, with nothing left out, a seed for the script, and the events of
/// the run: the runs the legality property checks.
fn arb_whole_run() -> impl Strategy<Value = (Statechart, u64, Vec<Index>)> {
    (
        chart_gen::arb_chart(),
        any::<u64>(),
        prop::collection::vec(any::<Index>(), 0..=8),
    )
}

fn config() -> ProptestConfig {
    ProptestConfig {
        max_global_rejects: 100_000,
        ..ProptestConfig::default()
    }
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

// ── The script both sides ask ───────────────────────────────────────────────

/// The answers of one step: a hash of the seed, the step's index and the text asked about.
#[derive(Debug, Clone, Copy)]
struct Script {
    seed: u64,
    index: u64,
}

impl Script {
    /// FNV-1a over the seed, the index and the parts, each part closed by a byte no UTF-8
    /// text holds.
    fn hash(&self, parts: &[&[u8]]) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut eat = |byte: u8| {
            h ^= u64::from(byte);
            h = h.wrapping_mul(0x0100_0000_01b3);
        };
        self.seed.to_le_bytes().into_iter().for_each(&mut eat);
        self.index.to_le_bytes().into_iter().for_each(&mut eat);
        for part in parts {
            part.iter().copied().for_each(&mut eat);
            eat(0xff);
        }
        h
    }

    /// Three times in four.
    fn holds(&self, text: &str) -> bool {
        !self.hash(&[b"holds", text.as_bytes()]).is_multiple_of(4)
    }
}

impl Host for Script {
    fn guard(&self, text: &str) -> bool {
        self.holds(text)
    }
    fn condition(&self, text: &str) -> bool {
        self.holds(text)
    }
    fn quorum(&self, source: &str, index: usize, required: u32) -> bool {
        let index = u64::try_from(index).unwrap_or(u64::MAX);
        !self
            .hash(&[
                b"quorum",
                source.as_bytes(),
                &index.to_le_bytes(),
                &required.to_le_bytes(),
            ])
            .is_multiple_of(4)
    }
    fn items(&self, array: &str) -> usize {
        usize::try_from(self.hash(&[b"items", array.as_bytes()]) % 3).unwrap_or(0)
    }
}

/// The script as the interpreter's guard evaluator: a quorum is asked of the row by its source
/// and its place among the source's rows, as the transcription asks it.
struct Evaluator<'a> {
    script: Script,
    ir: &'a ResolvedChart,
}

impl GuardEvaluator for Evaluator<'_> {
    fn holds(&self, _: GuardId, text: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
        Ok(self.script.holds(text))
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        required: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        let row = &self.ir.transitions[transition.index()];
        let source = &self.ir.states[row.source.index()];
        let index = source
            .transitions
            .iter()
            .position(|t| *t == transition)
            .unwrap_or(usize::MAX);
        Ok(Host::quorum(&self.script, &source.id, index, required))
    }
}

/// An evaluator that answers by how often it was asked, for the determinism control.
struct ByCallCount(AtomicUsize);

impl GuardEvaluator for ByCallCount {
    fn holds(&self, _: GuardId, _: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
        Ok(self.0.fetch_add(1, Ordering::Relaxed).is_multiple_of(2))
    }

    fn quorum_met(
        &self,
        _: TransitionId,
        _: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(self.0.fetch_add(1, Ordering::Relaxed).is_multiple_of(2))
    }
}

// ── The two sides in one form ───────────────────────────────────────────────

/// What one side answered for the start or one event.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Seen {
    configuration: Vec<String>,
    history: BTreeMap<String, Vec<String>>,
    /// The ordered actions: the phase, the owning state and the action as the resolved chart
    /// keeps it.
    actions: Vec<(oracle::Phase, String, Action)>,
    microsteps: usize,
    halted: bool,
    livelock: bool,
}

impl Seen {
    fn livelock() -> Self {
        Seen {
            configuration: Vec::new(),
            history: BTreeMap::new(),
            actions: Vec::new(),
            microsteps: 0,
            halted: false,
            livelock: true,
        }
    }
}

/// An action as `resolve` keeps it: the condition of every `<if>` and `<elseif>` trimmed.
fn as_resolved(action: &Action) -> Action {
    fn trim(action: &mut Action) {
        match &mut action.kind {
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            } => {
                *cond = cond.trim().into();
                actions.iter_mut().for_each(trim);
                for branch in else_ifs.iter_mut() {
                    branch.cond = branch.cond.trim().into();
                    branch.actions.iter_mut().for_each(trim);
                }
                else_actions.iter_mut().flatten().for_each(trim);
            }
            ActionKind::Foreach { actions, .. } => actions.iter_mut().for_each(trim),
            _ => {}
        }
    }
    let mut out = action.clone();
    trim(&mut out);
    out
}

fn phase(p: Phase) -> oracle::Phase {
    match p {
        Phase::Exit => oracle::Phase::Exit,
        Phase::Transition => oracle::Phase::Transition,
        Phase::Entry => oracle::Phase::Entry,
    }
}

// ── The caller's run of content ─────────────────────────────────────────────

/// The events the caller's run of the action at `id` puts on the internal queue: the `<raise>`s
/// and the sends to `#_internal` below its `<if>`s and `<foreach>`s, walked through the script's
/// answers as the transcription's executeContent walks them. The interpreter queues the event of
/// a top-level raise or internal send itself, and a top-level send whose event is an expression
/// is the caller's, who has none to evaluate here.
fn raised_by(action: &Action, script: &Script, out: &mut Vec<String>) {
    fn walk(action: &Action, script: &Script, out: &mut Vec<String>) {
        match &action.kind {
            ActionKind::Raise { event } => out.push(event.to_string()),
            ActionKind::Send {
                message:
                    SendMessage::Event {
                        event: ValueOrExpr::Value(name),
                        ..
                    },
                target: Some(ValueOrExpr::Value(target)),
                send_type,
                delay: None,
                ..
            } if target.as_str() == chart_gen::INTERNAL
                && match send_type {
                    None => true,
                    Some(ValueOrExpr::Value(t)) => t.as_str() == SCXML_EVENT_PROCESSOR,
                    Some(ValueOrExpr::Expr(_)) => false,
                } =>
            {
                out.push(name.to_string());
            }
            ActionKind::If { .. } | ActionKind::Foreach { .. } => children(action, script, out),
            _ => {}
        }
    }
    fn children(action: &Action, script: &Script, out: &mut Vec<String>) {
        match &action.kind {
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            } => {
                let chosen: Option<&[Action]> = if Host::condition(script, cond.trim()) {
                    Some(actions.as_slice())
                } else {
                    else_ifs
                        .iter()
                        .find(|b| Host::condition(script, b.cond.trim()))
                        .map(|b| b.actions.as_slice())
                        .or(else_actions.as_deref())
                };
                for inner in chosen.unwrap_or(&[]) {
                    walk(inner, script, out);
                }
            }
            ActionKind::Foreach { array, actions, .. } => {
                for _ in 0..Host::items(script, array) {
                    for inner in actions {
                        walk(inner, script, out);
                    }
                }
            }
            _ => {}
        }
    }
    children(action, script, out);
}

/// The type of the SCXML Event I/O Processor, the one type besides none whose internal send the
/// queue receives.
const SCXML_EVENT_PROCESSOR: &str = "http://www.w3.org/TR/scxml/#SCXMLEventProcessor";

/// The call a plain call refused as `NeedsContent`, run as a caller runs it: from `first`, the
/// first microstep of `begin_initial` or `begin`, each microstep's marked content run through the
/// script and what it raised reported to `resume`, until the macrostep ends. The result in the
/// form `step` gives.
fn with_content(
    machine: &Machine<&ResolvedChart>,
    first: Result<Micro, StepError>,
    env: &Env<'_>,
    script: &Script,
) -> Result<StepResult, StepError> {
    let ir = machine.ir();
    let mut micro = first?;
    let outcome = micro.outcome();
    let blocked = micro.blocked().to_vec();
    let mut actions = Vec::new();
    let mut microsteps = Vec::new();
    loop {
        let here = micro.configuration().clone();
        let mut raised = Vec::new();
        for (after, action) in micro.actions().iter().enumerate() {
            if !machine.needs_content(action.id) {
                continue;
            }
            let mut events = Vec::new();
            if let Some(a) = ir.action(action.id) {
                raised_by(a, script, &mut events);
            }
            raised.extend(events.into_iter().map(|name| Raised {
                after,
                event: Event::new(name.as_str()),
            }));
        }
        actions.extend(micro.actions().iter().cloned());
        microsteps.extend(micro.microstep().cloned());
        match machine.resume(micro, &raised, env)? {
            Some(next) => micro = next,
            None => {
                let halted = here.active.iter().find_map(|id| {
                    let s = ir.state_id(id)?;
                    let state = ir.state(s)?;
                    (state.parent.is_none() && state.kind == StateKind::Final).then_some(s)
                });
                return Ok(StepResult {
                    configuration: here,
                    actions,
                    outcome,
                    halted,
                    blocked,
                    microsteps,
                });
            }
        }
    }
}

/// The first entry of the chart, through `initial`, or through `begin_initial` and the caller's
/// run of content when `initial` refuses it.
fn first_entry(
    machine: &Machine<&ResolvedChart>,
    env: &Env<'_>,
    script: &Script,
) -> Result<StepResult, StepError> {
    match machine.initial(env) {
        Err(StepError::NeedsContent { .. }) => {
            with_content(machine, machine.begin_initial(env), env, script)
        }
        other => other,
    }
}

/// One step, through `step`, or through `begin`, `resume` and the caller's run of content when
/// `step` refuses it.
fn one_step(
    machine: &Machine<&ResolvedChart>,
    cfg: &Configuration,
    event: &Event,
    env: &Env<'_>,
    script: &Script,
) -> Result<StepResult, StepError> {
    match machine.step(cfg, event, env) {
        Err(StepError::NeedsContent { .. }) => {
            with_content(machine, machine.begin(cfg, event, env), env, script)
        }
        other => other,
    }
}

/// The interpreter's answer. `start` leaves the chart's first entry out of the microstep count,
/// which the interpreter records as a microstep and the text does not.
fn interpreted(
    ir: &ResolvedChart,
    result: Result<StepResult, StepError>,
    start: bool,
) -> Result<Seen, String> {
    let r = match result {
        Ok(r) => r,
        Err(StepError::Livelock { .. }) => return Ok(Seen::livelock()),
        Err(e) => return Err(format!("the interpreter refused: {e}")),
    };
    let mut actions = Vec::new();
    for a in &r.actions {
        let action = ir
            .action(a.id)
            .ok_or_else(|| format!("an action outside the table: {a:?}"))?;
        actions.push((phase(a.phase), a.state.to_string(), action.clone()));
    }
    Ok(Seen {
        configuration: r
            .configuration
            .active
            .iter()
            .map(|s| s.to_string())
            .collect(),
        history: r
            .configuration
            .history
            .iter()
            .map(|(h, s)| (h.to_string(), s.iter().map(|x| x.to_string()).collect()))
            .collect(),
        actions,
        microsteps: r.microsteps.len() - usize::from(start && !r.microsteps.is_empty()),
        halted: r.halted.is_some(),
        livelock: false,
    })
}

/// The transcription's answer, with exitInterpreter's actions after the run's, as the
/// interpreter appends them when it halts.
fn transcribed(answer: Answer) -> Seen {
    if answer.livelock {
        return Seen::livelock();
    }
    Seen {
        configuration: answer.configuration,
        history: answer.history,
        actions: answer
            .actions
            .into_iter()
            .chain(answer.exit_actions)
            .map(|item| (item.phase, item.state, as_resolved(&item.action)))
            .collect(),
        microsteps: answer.microsteps,
        halted: answer.halted,
        livelock: false,
    }
}

fn configuration_of(seen: &Seen) -> Configuration {
    Configuration {
        active: seen
            .configuration
            .iter()
            .map(|s| s.as_str().into())
            .collect(),
        history: seen
            .history
            .iter()
            .map(|(h, s)| {
                (
                    h.as_str().into(),
                    s.iter().map(|x| x.as_str().into()).collect(),
                )
            })
            .collect(),
    }
}

/// A run of the interpreter and of `oracle` side by side: the start, then each event, each
/// from the interpreter's configuration. `Err` names the first difference; `Ok` gives the
/// interpreter's answers.
fn compare_run(
    chart: &Statechart,
    seed: u64,
    picks: &[Index],
    oracle: &Oracle<'_>,
) -> Result<Vec<Seen>, String> {
    let ir = resolve(chart).map_err(|e| format!("resolve refused a valid chart: {e}"))?;
    let machine = Machine::try_new(&ir).map_err(|e| format!("the machine refused: {e}"))?;
    let names = event_names(chart);
    let mut seen = Vec::new();
    let mut at: Option<Seen> = None;
    for step in 0..=picks.len() {
        let script = Script {
            seed,
            index: u64::try_from(step).unwrap_or(u64::MAX),
        };
        let evaluator = Evaluator { script, ir: &ir };
        let env = Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
        let (event, mine, theirs) = match &at {
            None => (
                "the start".to_owned(),
                interpreted(&ir, first_entry(&machine, &env, &script), true)?,
                transcribed(oracle.initial(&script)),
            ),
            Some(before) => {
                let name = names[picks[step - 1].index(names.len())].clone();
                let cfg = configuration_of(before);
                let mine = interpreted(
                    &ir,
                    one_step(&machine, &cfg, &Event::new(name.as_str()), &env, &script),
                    false,
                )?;
                let theirs = transcribed(oracle.step(
                    &before.configuration,
                    &before.history,
                    &name,
                    &script,
                ));
                (format!("event {step} `{name}`"), mine, theirs)
            }
        };
        if mine != theirs {
            return Err(format!(
                "after {event} from {:?}, seed {seed}:\n the interpreter: {mine:#?}\n the transcription: {theirs:#?}",
                at.as_ref().map(|s| (&s.configuration, &s.history))
            ));
        }
        let stop = mine.livelock;
        seen.push(mine.clone());
        if stop {
            break;
        }
        at = Some(mine);
    }
    Ok(seen)
}

/// The interpreter's configurations of a run, the start first.
fn interpreter_run(chart: &Statechart, seed: u64, picks: &[Index]) -> Result<Vec<Seen>, String> {
    let ir = resolve(chart).map_err(|e| format!("resolve refused a valid chart: {e}"))?;
    let machine = Machine::try_new(&ir).map_err(|e| format!("the machine refused: {e}"))?;
    let names = event_names(chart);
    let mut out: Vec<Seen> = Vec::new();
    for step in 0..=picks.len() {
        let script = Script {
            seed,
            index: u64::try_from(step).unwrap_or(u64::MAX),
        };
        let evaluator = Evaluator { script, ir: &ir };
        let env = Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
        let next = match out.last() {
            None => interpreted(&ir, first_entry(&machine, &env, &script), true)?,
            Some(before) => {
                let name = &names[picks[step - 1].index(names.len())];
                let cfg = configuration_of(before);
                interpreted(
                    &ir,
                    one_step(&machine, &cfg, &Event::new(name.as_str()), &env, &script),
                    false,
                )?
            }
        };
        let stop = next.livelock;
        out.push(next);
        if stop {
            break;
        }
    }
    Ok(out)
}

/// From every configuration of the interpreter's run that is not halted, each row with a delay
/// of each active state fired by its id, beside the transcription's rule for such a row: one
/// microstep of that row alone, then the macrostep, or no answer when its source is not active
/// or its guard or quorum does not hold. `Err` names the first difference; `Ok` gives the number
/// of rows fired. A fire refused as `NeedsContent` has no counterpart and is not compared.
fn compare_fires(
    chart: &Statechart,
    seed: u64,
    picks: &[Index],
    oracle: &Oracle<'_>,
) -> Result<usize, String> {
    let ir = resolve(chart).map_err(|e| format!("resolve refused a valid chart: {e}"))?;
    let machine = Machine::try_new(&ir).map_err(|e| format!("the machine refused: {e}"))?;
    let run = interpreter_run(chart, seed, picks)?;
    let mut fired = 0;
    for (step, before) in run.iter().enumerate() {
        if before.livelock || before.halted {
            continue;
        }
        let script = Script {
            seed,
            index: u64::try_from(step).unwrap_or(u64::MAX),
        };
        let evaluator = Evaluator { script, ir: &ir };
        let env = Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
        let cfg = configuration_of(before);
        for id in &before.configuration {
            let Some(state) = ir.state_id(id).and_then(|s| ir.state(s)) else {
                continue;
            };
            for (index, &transition) in state.transitions.iter().enumerate() {
                if ir
                    .transition(transition)
                    .is_none_or(|row| row.delay.is_none())
                {
                    continue;
                }
                let mine = match machine.fire(&cfg, transition, &env) {
                    Err(StepError::NotActive { .. } | StepError::Blocked { .. }) => None,
                    Err(StepError::NeedsContent { .. }) => continue,
                    other => Some(interpreted(&ir, other, false)?),
                };
                let theirs = oracle
                    .fire(&before.configuration, &before.history, id, index, &script)
                    .map(transcribed);
                if mine != theirs {
                    return Err(format!(
                        "firing row {index} of `{id}` from {:?}, seed {seed}:\n the interpreter: {mine:#?}\n the transcription: {theirs:#?}",
                        (&before.configuration, &before.history)
                    ));
                }
                fired += 1;
            }
        }
    }
    Ok(fired)
}

/// Runs `strategy`'s first `cases` values on the fixed seed and gives the first case at which
/// `differs` answers true.
fn first_difference<S: Strategy>(
    strategy: S,
    cases: usize,
    mut differs: impl FnMut(&S::Value) -> bool,
) -> Option<usize> {
    let config = ProptestConfig {
        cases: u32::try_from(cases).unwrap_or(u32::MAX),
        ..config()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    for case in 0..cases {
        let value = strategy
            .new_tree(&mut runner)
            .unwrap_or_else(|e| panic!("case {case}: the generator gave up: {e:?}"))
            .current();
        if differs(&value) {
            return Some(case);
        }
    }
    None
}

/// How many cases a negative control runs.
const CONTROL_CASES: usize = 1000;

proptest! {
    #![proptest_config(config())]

    /// Every configuration the interpreter reaches from the start and after each event, on the
    /// whole generated chart, is a legal configuration of section 3.11.
    #[test]
    fn every_configuration_of_a_run_is_legal((chart, seed, picks) in arb_whole_run()) {
        let oracle = Oracle::new(&chart);
        let run = interpreter_run(&chart, seed, &picks).map_err(TestCaseError::fail)?;
        for (step, seen) in run.iter().enumerate().filter(|(_, s)| !s.livelock) {
            prop_assert!(
                oracle.is_legal(&seen.configuration),
                "step {} reached {:?}, which is not legal",
                step,
                seen.configuration
            );
        }
    }

    /// Every configuration the interpreter reaches from the start and after each event, on the
    /// whole generated chart, passes the machine's own check, and the transcription's legality
    /// agrees: the two readings of a legal configuration are held to each other.
    #[test]
    fn every_configuration_a_run_produces_passes_the_check((chart, seed, picks) in arb_whole_run()) {
        let ir = resolve(&chart).map_err(|e| TestCaseError::fail(e.to_string()))?;
        let machine = Machine::try_new(&ir).map_err(|e| TestCaseError::fail(e.to_string()))?;
        let oracle = Oracle::new(&chart);
        let run = interpreter_run(&chart, seed, &picks).map_err(TestCaseError::fail)?;
        for (step, seen) in run.iter().enumerate().filter(|(_, s)| !s.livelock) {
            prop_assert_eq!(
                machine.check(&configuration_of(seen)),
                Ok(()),
                "step {} reached {:?}",
                step,
                seen
            );
            prop_assert!(oracle.is_legal(&seen.configuration), "step {}", step);
        }
    }

    /// From the start and after each event, the interpreter answers as the transcription does.
    #[test]
    fn the_interpreter_runs_as_the_algorithm_does((chart, seed, picks) in arb_run()) {
        let oracle = Oracle::new(&chart).with_bound(BOUND);
        compare_run(&chart, seed, &picks, &oracle).map_err(TestCaseError::fail)?;
    }

    /// Firing a row with a delay by its id answers as the transcription's rule for such a row.
    #[test]
    fn firing_a_delayed_row_runs_as_the_algorithm_does((chart, seed, picks) in arb_run()) {
        let oracle = Oracle::new(&chart).with_bound(BOUND);
        compare_fires(&chart, seed, &picks, &oracle).map_err(TestCaseError::fail)?;
    }

    /// The same step twice gives the same result.
    #[test]
    fn a_step_is_deterministic((chart, seed, picks) in arb_run()) {
        let ir = resolve(&chart).map_err(|e| TestCaseError::fail(e.to_string()))?;
        let machine = Machine::try_new(&ir).map_err(|e| TestCaseError::fail(e.to_string()))?;
        let run = interpreter_run(&chart, seed, &picks).map_err(TestCaseError::fail)?;
        let names = event_names(&chart);
        for (step, before) in run.iter().enumerate().filter(|(_, s)| !s.livelock) {
            let script = Script { seed, index: u64::try_from(step).unwrap_or(u64::MAX) };
            let evaluator = Evaluator { script, ir: &ir };
            let env = Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
            let name = &names[picks.get(step).map_or(0, |p| p.index(names.len()))];
            let cfg = configuration_of(before);
            let event = Event::new(name.as_str());
            let once = machine.step(&cfg, &event, &env);
            let twice = machine.step(&cfg, &event, &env);
            prop_assert_eq!(once, twice, "step {} on `{}`", step, name);
        }
    }

    /// After a step that halts, every further event gives the outcome `Halted`, the same
    /// configuration and no action.
    #[test]
    fn a_halted_machine_answers_halted((chart, seed, picks) in arb_run()) {
        let ir = resolve(&chart).map_err(|e| TestCaseError::fail(e.to_string()))?;
        let machine = Machine::try_new(&ir).map_err(|e| TestCaseError::fail(e.to_string()))?;
        let run = interpreter_run(&chart, seed, &picks).map_err(TestCaseError::fail)?;
        let names = event_names(&chart);
        for halted in run.iter().filter(|s| s.halted) {
            let cfg = configuration_of(halted);
            for name in &names {
                let script = Script { seed, index: 0 };
                let evaluator = Evaluator { script, ir: &ir };
                let env = Env::new(&evaluator);
                let next = machine
                    .step(&cfg, &Event::new(name.as_str()), &env)
                    .map_err(|e| TestCaseError::fail(e.to_string()))?;
                prop_assert_eq!(next.outcome, Outcome::Halted, "`{}`", name);
                prop_assert_eq!(&next.configuration, &cfg, "`{}`", name);
                prop_assert!(next.actions.is_empty(), "`{}`: {:?}", name, next.actions);
            }
        }
    }

    /// With no event raised by the caller, the loop over `begin` and `resume` ends in the
    /// configuration `step` gives, with the actions of its microsteps one after the other.
    #[test]
    fn step_equals_the_begin_and_resume_loop((chart, seed, picks) in arb_run()) {
        let ir = resolve(&chart).map_err(|e| TestCaseError::fail(e.to_string()))?;
        let machine = Machine::try_new(&ir).map_err(|e| TestCaseError::fail(e.to_string()))?;
        let run = interpreter_run(&chart, seed, &picks).map_err(TestCaseError::fail)?;
        let names = event_names(&chart);
        for (step, before) in run.iter().enumerate().filter(|(_, s)| !s.livelock) {
            let script = Script { seed, index: u64::try_from(step).unwrap_or(u64::MAX) };
            let evaluator = Evaluator { script, ir: &ir };
            let env = Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
            let name = &names[picks.get(step).map_or(0, |p| p.index(names.len()))];
            let cfg = configuration_of(before);
            let event = Event::new(name.as_str());
            let stepped = machine.step(&cfg, &event, &env);
            let looped = begin_resume(&machine, &cfg, &event, &env, false);
            match (stepped, looped) {
                (Ok(s), Ok((configuration, actions))) => {
                    prop_assert_eq!(&s.configuration, &configuration, "step {} on `{}`", step, name);
                    prop_assert_eq!(&s.actions, &actions, "step {} on `{}`", step, name);
                }
                (Err(StepError::Livelock { .. }), Err(StepError::Livelock { .. })) => {}
                // The step refuses the first marked action the loop returns.
                (Err(StepError::NeedsContent { action }), Ok((_, actions))) => {
                    prop_assert!(
                        actions.iter().any(|a| a.id == action),
                        "step {} on `{}`: the loop never returned {:?}", step, name, action
                    );
                }
                (Err(StepError::NeedsContent { .. }), Err(StepError::Livelock { .. })) => {}
                (s, l) => prop_assert!(false, "step {} on `{}`: step {:?}, loop {:?}", step, name, s, l),
            }
        }
    }
}

/// The runs of the examples are fixed cases of the check property: every configuration a run of
/// 24 events drawn on a fixed seed reaches passes the machine's check and the transcription's
/// legality.
#[test]
fn every_configuration_of_an_example_run_passes_the_check() {
    let dir = format!("{}/examples", env!("CARGO_MANIFEST_DIR"));
    let mut paths: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .expect("examples folder readable")
        .map(|entry| entry.expect("examples entry").path())
        .filter(|path| path.extension().is_some_and(|e| e == "scxml"))
        .collect();
    paths.sort();
    let mut runner =
        TestRunner::new_with_rng(config(), TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let mut checked = 0;
    for path in paths {
        let text = std::fs::read_to_string(&path).expect("example readable");
        let chart = scxml::parse_xml(&text).expect("example parses");
        let picks = prop::collection::vec(any::<Index>(), 24)
            .new_tree(&mut runner)
            .expect("the picks")
            .current();
        let ir = resolve(&chart).expect("example resolves");
        let machine = Machine::try_new(&ir).expect("example admitted");
        let oracle = Oracle::new(&chart);
        let run = interpreter_run(&chart, 0, &picks).expect("the run");
        for seen in run.iter().filter(|s| !s.livelock) {
            assert_eq!(
                machine.check(&configuration_of(seen)),
                Ok(()),
                "{}: {seen:?}",
                path.display()
            );
            assert!(oracle.is_legal(&seen.configuration), "{}", path.display());
            checked += 1;
        }
    }
    assert!(checked >= 50, "{checked} configurations checked");
}

/// The loop over `begin` and `resume` with no event raised by the caller: the configuration it
/// ends in and the actions of its microsteps. With `drop_last`, a wrong loop for the control:
/// it ends in the configuration before the last microstep and leaves that one's actions out.
fn begin_resume(
    machine: &Machine<&ResolvedChart>,
    cfg: &Configuration,
    event: &Event,
    env: &Env<'_>,
    drop_last: bool,
) -> Result<(Configuration, Vec<scxml::interpret::ActionRef>), StepError> {
    let mut micro = machine.begin(cfg, event, env)?;
    let mut actions = Vec::new();
    let mut before = (cfg.clone(), 0);
    loop {
        let here = micro.configuration().clone();
        actions.extend(micro.actions().iter().cloned());
        match machine.resume(micro, &[], env)? {
            Some(next) => {
                before = (here, actions.len());
                micro = next;
            }
            None if drop_last => {
                let (configuration, count) = before;
                actions.truncate(count);
                return Ok((configuration, actions));
            }
            None => return Ok((here, actions)),
        }
    }
}

// ── Negative controls ───────────────────────────────────────────────────────

/// The run comparison against a transcription built with `fault` finds a difference within the
/// control's cases.
fn run_comparison_notices(fault: Fault) -> usize {
    first_difference(arb_run(), CONTROL_CASES, |(chart, seed, picks)| {
        let right = Oracle::new(chart).with_bound(BOUND);
        let wrong = Oracle::new(chart).with_bound(BOUND).with_fault(fault);
        // A case the interpreter and the text already disagree on tells nothing of the fault.
        compare_run(chart, *seed, picks, &right).is_ok()
            && compare_run(chart, *seed, picks, &wrong).is_err()
    })
    .unwrap_or_else(|| panic!("no case of {CONTROL_CASES} told {fault:?} from the interpreter"))
}

/// The fire comparison against a transcription built with a wrong reading finds a difference
/// within the control's cases, on a case whose rows fire, for at least one of four readings that
/// a fired row's microstep and macrostep go through.
#[test]
fn the_fire_comparison_notices_a_wrong_reading() {
    let faults = [
        Fault::IgnoreDeclaredInitial,
        Fault::SkipRegionCompletion,
        Fault::ExitInDocumentOrder,
        Fault::NoHalt,
    ];
    let found: Vec<(Fault, Option<usize>)> = faults
        .into_iter()
        .map(|fault| {
            let case = first_difference(arb_run(), CONTROL_CASES, |(chart, seed, picks)| {
                let right = Oracle::new(chart).with_bound(BOUND);
                let wrong = Oracle::new(chart).with_bound(BOUND).with_fault(fault);
                compare_fires(chart, *seed, picks, &right).is_ok_and(|fired| fired > 0)
                    && compare_fires(chart, *seed, picks, &wrong).is_err()
            });
            (fault, case)
        })
        .collect();
    eprintln!("found: {found:?}");
    assert!(
        found.iter().any(|(_, case)| case.is_some()),
        "no case of {CONTROL_CASES} told a wrong reading through a fired row: {found:?}"
    );
}

#[test]
fn the_run_comparison_notices_an_oracle_that_does_not_substitute_history() {
    let case = run_comparison_notices(Fault::EnterHistoryParentByDefault);
    eprintln!("found at case {case}");
}

#[test]
fn the_run_comparison_notices_an_oracle_that_exits_in_document_order() {
    let case = run_comparison_notices(Fault::ExitInDocumentOrder);
    eprintln!("found at case {case}");
}

#[test]
fn the_run_comparison_notices_an_oracle_that_keeps_both_conflicting_transitions() {
    let case = run_comparison_notices(Fault::KeepConflicting);
    eprintln!("found at case {case}");
}

#[test]
fn the_history_comparison_notices_an_oracle_that_records_deep_history_as_shallow() {
    let case = run_comparison_notices(Fault::RecordDeepAsShallow);
    eprintln!("found at case {case}");
}

/// A configuration the interpreter reached, with a second child of one of its compound states
/// added, is not legal, by the transcription's reading and by the machine's check.
#[test]
fn the_legality_check_refuses_a_configuration_with_a_second_child() {
    let case = first_difference(arb_run(), CONTROL_CASES, |(chart, seed, picks)| {
        let oracle = Oracle::new(chart);
        let Ok(ir) = resolve(chart) else { return false };
        let Ok(machine) = Machine::try_new(&ir) else {
            return false;
        };
        let Ok(run) = interpreter_run(chart, *seed, picks) else {
            return false;
        };
        run.iter().filter(|s| !s.livelock).any(|seen| {
            chart.iter_all_states().any(|state| {
                let compound = state.kind == StateKind::Compound
                    && seen.configuration.iter().any(|id| *id == state.id);
                let idle = state.children.iter().find(|c| {
                    !matches!(c.kind, StateKind::History(_))
                        && !seen.configuration.iter().any(|id| *id == c.id)
                });
                match idle {
                    Some(child) if compound => {
                        let mut more = seen.configuration.clone();
                        more.push(child.id.to_string());
                        let widened = Configuration {
                            active: more.iter().map(|s| s.as_str().into()).collect(),
                            history: BTreeMap::new(),
                        };
                        oracle.is_legal(&seen.configuration)
                            && !oracle.is_legal(&more)
                            && machine.check(&configuration_of(seen)).is_ok()
                            && machine.check(&widened).is_err()
                    }
                    _ => false,
                }
            })
        })
    })
    .unwrap_or_else(|| panic!("no case of {CONTROL_CASES} had a compound state to widen"));
    eprintln!("found at case {case}");
}

/// The determinism property tells an evaluator that answers by how often it was asked: the same
/// step twice differs.
#[test]
fn the_determinism_property_notices_a_host_that_answers_by_call_count() {
    let case = first_difference(arb_run(), CONTROL_CASES, |(chart, seed, picks)| {
        let Ok(ir) = resolve(chart) else { return false };
        let Ok(machine) = Machine::try_new(&ir) else {
            return false;
        };
        let Ok(run) = interpreter_run(chart, *seed, picks) else {
            return false;
        };
        let names = event_names(chart);
        let counting = ByCallCount(AtomicUsize::new(0));
        let env = Env::new(&counting).with_limits(Limits::default().with_max_microsteps(BOUND));
        run.iter()
            .filter(|s| !s.livelock)
            .enumerate()
            .any(|(step, before)| {
                let name = &names[picks.get(step).map_or(0, |p| p.index(names.len()))];
                let cfg = configuration_of(before);
                let event = Event::new(name.as_str());
                machine.step(&cfg, &event, &env) != machine.step(&cfg, &event, &env)
            })
    })
    .unwrap_or_else(|| panic!("no case of {CONTROL_CASES} told the counting evaluator"));
    eprintln!("found at case {case}");
}

/// The halted property's check tells a configuration that is not halted: an event no row takes
/// on such a configuration gives another outcome than `Halted`.
#[test]
fn the_halted_property_notices_a_step_that_is_not_halted() {
    let case = first_difference(arb_run(), CONTROL_CASES, |(chart, seed, picks)| {
        let Ok(ir) = resolve(chart) else { return false };
        let Ok(machine) = Machine::try_new(&ir) else {
            return false;
        };
        let Ok(run) = interpreter_run(chart, *seed, picks) else {
            return false;
        };
        let script = Script {
            seed: *seed,
            index: 0,
        };
        let evaluator = Evaluator { script, ir: &ir };
        let env = Env::new(&evaluator);
        run.iter().filter(|s| !s.livelock && !s.halted).any(|seen| {
            machine
                .step(
                    &configuration_of(seen),
                    &Event::new("no.row.takes.this"),
                    &env,
                )
                .is_ok_and(|r| r.outcome != Outcome::Halted)
        })
    })
    .unwrap_or_else(|| panic!("no case of {CONTROL_CASES} had a configuration that is not halted"));
    eprintln!("found at case {case}");
}

/// The loop property tells a loop that drops its last microstep.
#[test]
fn the_loop_property_notices_a_loop_that_drops_its_last_microstep() {
    let case = first_difference(arb_run(), CONTROL_CASES, |(chart, seed, picks)| {
        let Ok(ir) = resolve(chart) else { return false };
        let Ok(machine) = Machine::try_new(&ir) else {
            return false;
        };
        let Ok(run) = interpreter_run(chart, *seed, picks) else {
            return false;
        };
        let names = event_names(chart);
        run.iter()
            .filter(|s| !s.livelock)
            .enumerate()
            .any(|(step, before)| {
                let script = Script {
                    seed: *seed,
                    index: u64::try_from(step).unwrap_or(u64::MAX),
                };
                let evaluator = Evaluator { script, ir: &ir };
                let env =
                    Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
                let name = &names[picks.get(step).map_or(0, |p| p.index(names.len()))];
                let cfg = configuration_of(before);
                let event = Event::new(name.as_str());
                match (
                    machine.step(&cfg, &event, &env),
                    begin_resume(&machine, &cfg, &event, &env, true),
                ) {
                    (Ok(s), Ok((configuration, actions))) => {
                        s.configuration != configuration || s.actions != actions
                    }
                    _ => false,
                }
            })
    })
    .unwrap_or_else(|| panic!("no case of {CONTROL_CASES} told the loop that drops a microstep"));
    eprintln!("found at case {case}");
}

// ── A transition into a history state from inside its parent ────────────────

/// The transcription and the interpreter on fixed charts, each a row into a history state from
/// inside that state's parent whose domain the effective targets put below the parent: the
/// start and each event compared as `compare_run` compares them, from the interpreter's
/// configuration. Both read computeEntrySet's prose: a transition enters only proper
/// descendants of its domain.
#[test]
fn the_transcription_and_the_interpreter_agree_on_a_history_row_below_its_parent() {
    let charts: [(&str, &str, &[&str]); 3] = [
        (
            "a record below the source's parent",
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="C">
                 <state id="C" initial="m">
                   <onentry><log label="C in"/></onentry>
                   <history id="h" type="deep"/>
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
                 <state id="z"><transition event="back_x" target="x"/></state>
               </scxml>"#,
            &["to_y", "out", "back_x", "e"],
        ),
        (
            "a history row in one region and a row in another",
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="C">
                 <state id="C">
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
                 </state>
               </scxml>"#,
            &["e"],
        ),
        (
            "a default from inside a region",
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0">
                 <state id="s0"><transition event="go" target="a1"/></state>
                 <state id="P">
                   <transition event="quit" target="end"/>
                   <history id="h" type="deep"><transition target="b1"/></history>
                   <parallel id="Q">
                     <state id="R1" initial="a2">
                       <state id="a1"/>
                       <state id="a2"/>
                     </state>
                     <state id="R2">
                       <state id="b1">
                         <transition event="again" target="h"/>
                         <transition event="next" target="b2"/>
                       </state>
                       <state id="b2"/>
                     </state>
                   </parallel>
                 </state>
                 <final id="end"/>
               </scxml>"#,
            &["go", "again"],
        ),
    ];
    for (name, xml, events) in charts {
        compare_fixed(name, xml, events);
    }
}

/// The transcription and the interpreter on the fixed chart `xml`: the start and each of
/// `events` compared as `compare_run` compares them, from the interpreter's configuration, and
/// each configuration legal.
fn compare_fixed(name: &str, xml: &str, events: &[&str]) {
    let chart = scxml::parse_xml(xml).expect("the chart parses");
    let ir = resolve(&chart).expect("the chart resolves");
    let machine = Machine::try_new(&ir).expect("the machine admits the chart");
    let oracle = Oracle::new(&chart).with_bound(BOUND);
    let mut at: Option<Seen> = None;
    for step in 0..=events.len() {
        let script = Script {
            seed: 0,
            index: u64::try_from(step).unwrap_or(u64::MAX),
        };
        let evaluator = Evaluator { script, ir: &ir };
        let env = Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
        let (mine, theirs) = match &at {
            None => (
                interpreted(&ir, machine.initial(&env), true),
                transcribed(oracle.initial(&script)),
            ),
            Some(before) => {
                let event = events[step - 1];
                (
                    interpreted(
                        &ir,
                        machine.step(&configuration_of(before), &Event::new(event), &env),
                        false,
                    ),
                    transcribed(oracle.step(
                        &before.configuration,
                        &before.history,
                        event,
                        &script,
                    )),
                )
            }
        };
        let mine = mine.unwrap_or_else(|e| panic!("{name}, step {step}: {e}"));
        assert_eq!(mine, theirs, "{name}, step {step}");
        assert!(
            oracle.is_legal(&mine.configuration),
            "{name}, step {step}: {:?}",
            mine.configuration
        );
        at = Some(mine);
    }
}

/// The transcription and the interpreter on a row into a deep history state from inside its
/// parent, a parallel state of one region, whose default names that region. With nothing
/// recorded the domain lies above the parallel state, so the row exits it and records the
/// source. Both take the domain once, before the exits, as the exit set does: the parallel
/// state is entered again with the restored state. Appendix D's computeEntrySet calls
/// getTransitionDomain again after exitStates has recorded the source; the domain it then
/// gives lies below the parallel state, which would not be entered again.
#[test]
fn the_transcription_takes_the_domain_before_the_exits_as_the_interpreter_does() {
    compare_fixed(
        "a deep default naming the one region",
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
             <parallel id="p">
               <onentry><log label="p in"/></onentry>
               <onexit><log label="p out"/></onexit>
               <history id="h" type="deep"><transition target="a"/></history>
               <state id="a" initial="a1">
                 <onentry><log label="a in"/></onentry>
                 <onexit><log label="a out"/></onexit>
                 <state id="a1"><transition event="next" target="a2"/></state>
                 <state id="a2"><transition event="e" target="h"/></state>
               </state>
             </parallel>
           </scxml>"#,
        &["next", "e", "e"],
    );
}

// ── Lists of targets in any written order ──────────────────────────────────

/// The id of the state a target-list case adds. A generated id holds a number, so none equals
/// it.
const LIST_SOURCE: &str = "list-source";

/// `chart`, entered at a new top-level state [`LIST_SOURCE`] whose row on `list.go` names
/// `targets` as written, and whose row on `list.back` names the states the chart was entered at,
/// so that every state reachable before stays reachable.
fn with_target_list(chart: &Statechart, targets: &[String]) -> Statechart {
    let mut written = chart.clone();
    let entered = if written.initial.is_empty() {
        written
            .states
            .iter()
            .take(1)
            .map(|s| s.id.clone())
            .collect()
    } else {
        written.initial.clone()
    };
    let mut source = State::atomic(LIST_SOURCE);
    let mut go = Transition::new("list.go", LIST_SOURCE);
    go.targets = targets.iter().map(|t| t.as_str().into()).collect();
    let mut back = Transition::new("list.back", LIST_SOURCE);
    back.targets = entered;
    source.transitions.push(go);
    source.transitions.push(back);
    written.states.insert(0, source);
    written.initial = vec![LIST_SOURCE.into()];
    written
}

/// A list of two or three ids of the states of `chart`. Each pick after the first draws, when
/// its flag is set and some state would keep the list a legal state specification by the
/// transcription's reading, among those states, and otherwise among every state of the chart:
/// ancestors, siblings, history states and repeats.
fn target_list(chart: &Statechart, oracle: &Oracle<'_>, picks: &[(Index, bool)]) -> Vec<String> {
    let ids: Vec<String> = chart.iter_all_states().map(|s| s.id.to_string()).collect();
    let mut list: Vec<String> = Vec::new();
    for (k, (pick, legal)) in picks.iter().enumerate() {
        let keeps_legal = |id: &&String| {
            let mut longer = list.clone();
            longer.push((*id).clone());
            !list.contains(id) && oracle.is_legal_specification(&longer)
        };
        let mut pool: Vec<&String> = if k > 0 && *legal {
            ids.iter().filter(keeps_legal).collect()
        } else {
            Vec::new()
        };
        if pool.is_empty() {
            pool = ids.iter().collect();
        }
        list.push(pool[pick.index(pool.len())].clone());
    }
    list
}

/// What the reference makes of a list of targets: a legal state specification for every record
/// state, for some not, or too many record states to read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Reading {
    /// Legal whatever its history states hold.
    Legal,
    /// Not legal for some records of its history states, or not legal without any.
    Illegal,
    /// Its history parents have more record states than the reference reads.
    LeftOver,
}

/// The most record states the reference reads for one list.
const MOST_RECORD_STATES: usize = 4_096;

/// The states of the subtree of `top`, `top` included.
fn subtree_of(top: &State) -> Vec<&State> {
    let mut out = Vec::new();
    let mut open = vec![top];
    while let Some(s) = open.pop() {
        out.push(s);
        open.extend(s.children.iter());
    }
    out
}

/// Whether the state named `inner` lies strictly inside `outer`.
fn strictly_inside(outer: &State, inner: &str) -> bool {
    subtree_of(outer)
        .iter()
        .any(|s| s.id == inner && !std::ptr::eq(*s, outer))
}

/// Every legal configuration of the subtree of `state`, the state included: one child of a
/// compound state, every region of a parallel one; `None` past `most` configurations.
fn configurations(state: &State, most: usize) -> Option<Vec<Vec<String>>> {
    let kids: Vec<&State> = state
        .children
        .iter()
        .filter(|c| !matches!(c.kind, StateKind::History(_)))
        .collect();
    let mut out: Vec<Vec<String>> = Vec::new();
    match state.kind {
        StateKind::Compound => {
            for c in kids {
                for below in configurations(c, most)? {
                    let mut one = vec![state.id.to_string()];
                    one.extend(below);
                    out.push(one);
                }
            }
        }
        StateKind::Parallel => {
            out.push(vec![state.id.to_string()]);
            for c in kids {
                let below = configurations(c, most)?;
                let mut next = Vec::new();
                for done in &out {
                    for one in &below {
                        let mut both = done.clone();
                        both.extend(one.iter().cloned());
                        next.push(both);
                    }
                }
                out = next;
                if out.len() > most {
                    return None;
                }
            }
        }
        _ => out.push(vec![state.id.to_string()]),
    }
    (out.len() <= most).then_some(out)
}

/// The reference reading of `list`, a list of target ids of `chart`, as the targets of a row of
/// a new top-level state. Without a history state it is the transcription's reading of the
/// list. With one, it reads the list under every record state the tree allows, each history
/// state replaced by its record or its default, as the transcription's
/// `is_legal_specification_under` replaces it, since a transition into a history state "MUST
/// behave as if" it had taken the stored configuration, or the default, as its target (W3C
/// SCXML 3.10.2): the history parents of the list and of the defaults it reaches each hold no
/// record or the records of one configuration of their subtree, and none being active, a
/// parent inside another holds no record when the outer one holds none, and the part of the
/// outer configuration below it when that holds it. The list is illegal when some record state
/// makes it so. Past [`MOST_RECORD_STATES`] record states it is left over. A repeated id is one
/// entry.
fn reference_reading(chart: &Statechart, oracle: &Oracle<'_>, list: &[String]) -> Reading {
    let mut parent: BTreeMap<&str, Option<&State>> = BTreeMap::new();
    let mut by_id: BTreeMap<&str, &State> = BTreeMap::new();
    let mut order: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, s) in chart.iter_all_states().enumerate() {
        order.entry(s.id.as_str()).or_insert(i);
    }
    let mut stack: Vec<(&State, Option<&State>)> = chart.states.iter().map(|s| (s, None)).collect();
    while let Some((state, above)) = stack.pop() {
        by_id.entry(state.id.as_str()).or_insert(state);
        parent.entry(state.id.as_str()).or_insert(above);
        stack.extend(state.children.iter().map(|c| (c, Some(state))));
    }
    let history_of = |id: &str| match by_id.get(id).map(|s| s.kind) {
        Some(StateKind::History(kind)) => Some(kind),
        _ => None,
    };
    if list.iter().all(|id| history_of(id).is_none()) {
        return if oracle.is_legal_specification(list) {
            Reading::Legal
        } else {
            Reading::Illegal
        };
    }
    // The history parents of the list and of the defaults it reaches, outer ones first.
    let mut parents: Vec<&State> = Vec::new();
    let mut open: Vec<&str> = list.iter().map(String::as_str).collect();
    let mut seen: Vec<&str> = Vec::new();
    while let Some(id) = open.pop() {
        if history_of(id).is_none() || seen.contains(&id) {
            continue;
        }
        seen.push(id);
        let Some(Some(up)) = parent.get(id).copied() else {
            return Reading::Illegal;
        };
        if !parents.iter().any(|p| std::ptr::eq(*p, up)) {
            parents.push(up);
        }
        if let Some(t) = by_id.get(id).and_then(|s| s.transitions.first()) {
            open.extend(t.targets.iter().map(|t| t.as_str()));
        }
    }
    parents.sort_by_key(|p| order.get(p.id.as_str()).copied().unwrap_or(0));
    let mut options: Vec<Vec<Option<Vec<String>>>> = Vec::new();
    let mut count = 1_usize;
    for p in &parents {
        let Some(found) = configurations(p, MOST_RECORD_STATES) else {
            return Reading::LeftOver;
        };
        let mut one: Vec<Option<Vec<String>>> = vec![None];
        one.extend(found.into_iter().map(Some));
        count = count.saturating_mul(one.len());
        if count > MOST_RECORD_STATES {
            return Reading::LeftOver;
        }
        options.push(one);
    }
    let mut pick = vec![0_usize; parents.len()];
    loop {
        let chosen: Vec<&Option<Vec<String>>> =
            pick.iter().zip(&options).map(|(&k, o)| &o[k]).collect();
        // Below an inactive parent, an inner one follows its record.
        let follows = (0..parents.len()).all(|j| {
            (0..j).all(|i| {
                if !strictly_inside(parents[i], parents[j].id.as_str()) {
                    return true;
                }
                match chosen[i] {
                    None => chosen[j].is_none(),
                    Some(c) if c.iter().any(|s| s == parents[j].id.as_str()) => {
                        let part: Vec<String> = c
                            .iter()
                            .filter(|s| {
                                s.as_str() == parents[j].id.as_str()
                                    || strictly_inside(parents[j], s)
                            })
                            .cloned()
                            .collect();
                        chosen[j].as_ref() == Some(&part)
                    }
                    Some(_) => true,
                }
            })
        });
        if follows {
            let mut records: BTreeMap<String, Vec<String>> = BTreeMap::new();
            for (p, c) in parents.iter().zip(&chosen) {
                let Some(c) = c else {
                    continue;
                };
                for h in &p.children {
                    let StateKind::History(kind) = h.kind else {
                        continue;
                    };
                    let record = c
                        .iter()
                        .filter(|id| id.as_str() != p.id.as_str())
                        .filter(|id| {
                            let state = by_id.get(id.as_str());
                            match kind {
                                HistoryKind::Shallow => {
                                    p.children.iter().any(|k| k.id == id.as_str())
                                }
                                HistoryKind::Deep => state.is_some_and(|s| {
                                    s.children
                                        .iter()
                                        .all(|k| matches!(k.kind, StateKind::History(_)))
                                }),
                            }
                        })
                        .cloned()
                        .collect();
                    records.insert(h.id.to_string(), record);
                }
            }
            if !oracle.is_legal_specification_under(list, &records) {
                return Reading::Illegal;
            }
        }
        let mut k = 0;
        loop {
            if k == pick.len() {
                return Reading::Legal;
            }
            pick[k] += 1;
            if pick[k] < options[k].len() {
                break;
            }
            pick[k] = 0;
            k += 1;
        }
    }
}

/// What `validate` made of a drawn list of targets.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ListCase {
    /// Refused as `IllegalTargetSet`, without a history state.
    Refused,
    /// Refused as `IllegalTargetSet`, with a history state.
    RefusedWithHistory,
    /// Admitted, without a history state, and the configuration the step settles in checked;
    /// the number of states it names.
    Admitted(usize),
    /// Admitted, without a history state, where the bounded run livelocked in the eventless
    /// transitions after the list's microstep: the entry sets, the legality and the
    /// configuration of the microstep were checked; the run settled in no configuration.
    Livelocked,
    /// Admitted, with a history state the reference reads, and checked as a list without one
    /// is: legal by the reference, one entry set in either written order, and the microstep and
    /// the step held to the machine's check.
    WithHistory,
    /// Admitted, with history states the reference leaves over.
    LeftOver,
}

/// A generated chart, the picks of a list of targets and a seed for the script.
fn arb_target_list() -> impl Strategy<Value = (Statechart, Vec<(Index, bool)>, u64)> {
    (
        chart_gen::arb_chart(),
        prop::collection::vec((any::<Index>(), any::<bool>()), 2..=3),
        any::<u64>(),
    )
}

/// The target-list property on one case. A refusal must be of a list the reference
/// ([`reference_reading`]) finds illegal in some run (soundness), naming two of its states that
/// the reference, reading the two alone, finds illegal: a list legal in every run, or one only
/// left over, is never refused, nor is a list refused for a pair the reference does not relate.
/// The transcription's own `is_legal_specification` reads a history state as its
/// default only, nothing being recorded; the reference holds the crate to every value a history
/// state can take. An admitted list that the reference does not leave over gives the
/// transcription's entry set for the list as written, for its reverse and, when the row
/// restores no history, the set `resolve` stores, all equal; the configuration the interpreter
/// reaches by the list's microstep, and the one the step settles in unless the bounded run
/// livelocks after it ([`ListCase::Livelocked`], which the population test counts), pass the
/// machine's check and are legal; and the reference finds the list legal (exactness, history
/// states included, outside what it leaves over).
fn check_target_list(
    chart: &Statechart,
    picks: &[(Index, bool)],
    seed: u64,
) -> Result<ListCase, String> {
    let oracle = Oracle::new(chart);
    let list = target_list(chart, &oracle, picks);
    let reading = reference_reading(chart, &oracle, &list);
    let legal = reading == Reading::Legal;
    let history = chart.iter_all_states().any(|s| {
        matches!(s.kind, StateKind::History(_)) && list.iter().any(|id| s.id == id.as_str())
    });
    let written = with_target_list(chart, &list);
    match validate(&written) {
        Err(ScxmlError::IllegalTargetSet {
            state,
            transition: 0,
            first,
            second,
        }) if state == LIST_SOURCE => {
            if reading != Reading::Illegal {
                return Err(format!(
                    "{list:?} refused for {first} and {second}, read as {reading:?} by the text"
                ));
            }
            if !list.contains(&first) || !list.contains(&second) {
                return Err(format!("{list:?} refused for {first} and {second}"));
            }
            let pair = [first.to_string(), second.to_string()];
            let named = reference_reading(chart, &oracle, &pair);
            if named != Reading::Illegal {
                return Err(format!(
                    "{list:?} refused for {first} and {second}, a pair read as {named:?} by the text"
                ));
            }
            Ok(if history {
                ListCase::RefusedWithHistory
            } else {
                ListCase::Refused
            })
        }
        Err(e) => Err(format!("{list:?}: refused for another rule: {e}")),
        Ok(()) if reading == Reading::LeftOver => Ok(ListCase::LeftOver),
        Ok(()) => {
            let reversed: Vec<String> = list.iter().rev().cloned().collect();
            let back = with_target_list(chart, &reversed);
            let text = Oracle::new(&written).with_bound(BOUND);
            let as_written = text
                .entry_of(LIST_SOURCE, 0)
                .ok_or("the transcription has no row of the list")?;
            let in_reverse = Oracle::new(&back)
                .entry_of(LIST_SOURCE, 0)
                .ok_or("the transcription has no row of the reversed list")?;
            if as_written != in_reverse {
                return Err(format!(
                    "{list:?} enters {as_written:?}, and reversed {in_reverse:?}"
                ));
            }
            let ir = resolve(&written).map_err(|e| format!("{list:?}: resolve refused: {e}"))?;
            let row = ir
                .state_named(LIST_SOURCE)
                .and_then(|s| s.transitions.first())
                .and_then(|&t| ir.transition(t))
                .ok_or("the resolved chart has no row of the list")?;
            if row.exit_entry.history.is_empty() {
                let stored: Vec<String> = row
                    .exit_entry
                    .entry
                    .iter()
                    .map(|s| ir.states[s.index()].id.to_string())
                    .collect();
                if stored != as_written.states {
                    return Err(format!(
                        "{list:?}: resolve stores {stored:?}, the text enters {:?}",
                        as_written.states
                    ));
                }
            }
            let machine = Machine::try_new(&ir).map_err(|e| format!("the machine refused: {e}"))?;
            let mut at: Option<Seen> = None;
            let mut livelocked = false;
            for step in 0..2_u64 {
                let script = Script { seed, index: step };
                let evaluator = Evaluator { script, ir: &ir };
                let env =
                    Env::new(&evaluator).with_limits(Limits::default().with_max_microsteps(BOUND));
                if let Some(before) = &at {
                    let micro = machine
                        .begin(&configuration_of(before), &Event::new("list.go"), &env)
                        .map_err(|e| format!("{list:?}: the list's microstep refused: {e}"))?;
                    if micro.outcome() != Outcome::Taken {
                        return Err(format!(
                            "{list:?}: the list's row was not taken: {:?}",
                            micro.outcome()
                        ));
                    }
                    let entered = micro.configuration();
                    if let Err(e) = machine.check(entered) {
                        return Err(format!(
                            "{list:?}: the list's microstep reached {entered:?}: {e}"
                        ));
                    }
                    if !text.is_legal(&entered.active) {
                        return Err(format!(
                            "{list:?}: the list's microstep reached {:?}, which is not legal",
                            entered.active
                        ));
                    }
                }
                let seen = match &at {
                    None => interpreted(&ir, first_entry(&machine, &env, &script), true)?,
                    Some(before) => interpreted(
                        &ir,
                        one_step(
                            &machine,
                            &configuration_of(before),
                            &Event::new("list.go"),
                            &env,
                            &script,
                        ),
                        false,
                    )?,
                };
                if seen.livelock {
                    livelocked = true;
                    break;
                }
                if let Err(e) = machine.check(&configuration_of(&seen)) {
                    return Err(format!("{list:?}: step {step} reached {seen:?}: {e}"));
                }
                if !text.is_legal(&seen.configuration) {
                    return Err(format!(
                        "{list:?}: step {step} reached {:?}, which is not legal",
                        seen.configuration
                    ));
                }
                at = Some(seen);
            }
            if !legal {
                return Err(format!(
                    "{list:?} admitted, no legal specification by the text in some run"
                ));
            }
            if history {
                return Ok(ListCase::WithHistory);
            }
            if livelocked {
                return Ok(ListCase::Livelocked);
            }
            let mut states = list.clone();
            states.sort();
            states.dedup();
            Ok(ListCase::Admitted(states.len()))
        }
    }
}

proptest! {
    #![proptest_config(config())]

    /// A list of targets drawn among every state of a generated chart, written as the targets
    /// of a new row: `validate` refuses it only when the reference finds it no legal state
    /// specification in some run; when it admits a list the reference does not leave over, the
    /// list enters one set in either written order, the set `resolve` stores, and its microstep,
    /// and the step unless it livelocks after it, reach a configuration the machine's check
    /// accepts.
    #[test]
    fn an_admitted_target_list_enters_one_set_in_any_written_order(
        (chart, picks, seed) in arb_target_list()
    ) {
        check_target_list(&chart, &picks, seed).map_err(TestCaseError::fail)?;
    }
}

/// The target-list property meets each class on a fixed seed: lists `validate` refuses, without
/// a history state and with one, admitted lists of two states or more without a history state,
/// and admitted lists with one that the reference reads. Admitted lists whose run livelocked in
/// the eventless transitions after the list's microstep are counted apart: the configuration of
/// that microstep is checked on every admitted list, the settled configuration only on the
/// others, which must be met too. Admitted lists the reference leaves over are counted.
#[test]
fn the_target_list_property_meets_refused_and_admitted_lists() {
    let config = ProptestConfig {
        cases: u32::try_from(CONTROL_CASES).unwrap_or(u32::MAX),
        ..config()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let strategy = arb_target_list();
    let (mut refused, mut refused_with_history, mut several, mut single) = (0, 0, 0, 0);
    let (mut with_history, mut left_over, mut livelocked) = (0, 0, 0);
    for case in 0..CONTROL_CASES {
        let (chart, picks, seed) = strategy
            .new_tree(&mut runner)
            .unwrap_or_else(|e| panic!("case {case}: the generator gave up: {e:?}"))
            .current();
        match check_target_list(&chart, &picks, seed) {
            Ok(ListCase::Refused) => refused += 1,
            Ok(ListCase::RefusedWithHistory) => refused_with_history += 1,
            Ok(ListCase::Admitted(n)) if n > 1 => several += 1,
            Ok(ListCase::Admitted(_)) => single += 1,
            Ok(ListCase::WithHistory) => with_history += 1,
            Ok(ListCase::LeftOver) => left_over += 1,
            Ok(ListCase::Livelocked) => livelocked += 1,
            Err(e) => panic!("case {case}: {e}"),
        }
    }
    println!(
        "{CONTROL_CASES} lists: {refused} refused without a history state, \
         {refused_with_history} refused with one, {several} admitted of several states, \
         {single} of one, {with_history} admitted with a history state and checked, \
         {left_over} admitted and left over, {livelocked} admitted whose run livelocked after \
         the list's microstep"
    );
    assert!(refused > 0 && refused_with_history > 0 && several > 0);
    assert!(with_history > 0 && livelocked > 0);
}

/// A chart for the reference's fixed lists: `s`; the compound `c`, holding its deep history
/// `hc` (default `a`) and the parallel `P`, whose children are its shallow history `hs` (no
/// default), its deep history `hd` (no default), its shallow history `hx` (default `hd`), the
/// regions `r1` (`a`, `b`) and `r2` (its shallow history `hr`, default `x`, then `x`, `y`), and
/// the atomic region `u`; and the compound `k`, holding its shallow history `hk` (no default)
/// and its one other child `kk`.
fn reference_chart() -> Statechart {
    let mut hc = State::history("hc", HistoryKind::Deep);
    hc.transitions.push(Transition::eventless("a"));
    let mut hx = State::history("hx", HistoryKind::Shallow);
    hx.transitions.push(Transition::eventless("hd"));
    let mut hr = State::history("hr", HistoryKind::Shallow);
    hr.transitions.push(Transition::eventless("x"));
    let r1 = State::compound("r1", "a", vec![State::atomic("a"), State::atomic("b")]);
    let r2 = State::compound("r2", "x", vec![hr, State::atomic("x"), State::atomic("y")]);
    let p = State::parallel(
        "P",
        vec![
            State::history("hs", HistoryKind::Shallow),
            State::history("hd", HistoryKind::Deep),
            hx,
            r1,
            r2,
            State::atomic("u"),
        ],
    );
    let c = State::compound("c", "P", vec![hc, p]);
    let k = State::compound(
        "k",
        "kk",
        vec![
            State::history("hk", HistoryKind::Shallow),
            State::atomic("kk"),
        ],
    );
    Statechart::new("s", vec![State::atomic("s"), c, k])
}

#[test]
fn the_reference_reads_a_history_state_under_every_record_state() {
    let chart = reference_chart();
    let oracle = Oracle::new(&chart);
    for (list, expected) in [
        // Without a history state, the transcription's reading.
        (&["a", "x"][..], Reading::Legal),
        (&["a", "b"], Reading::Illegal),
        // A history state beside a state outside its parent, standing as its parent.
        (&["hr", "a"], Reading::Legal),
        (&["hr", "s"], Reading::Illegal),
        // A shallow history of a compound state of two children beside one of them.
        (&["hr", "y"], Reading::Illegal),
        // A shallow history beside its parent's one other child.
        (&["hk", "kk"], Reading::Legal),
        // A shallow history of a parallel state beside a region, and beside a state below one.
        (&["hs", "r1"], Reading::Legal),
        (&["hs", "a"], Reading::Illegal),
        // A deep history beside a state that is not atomic, beside an atomic state a record may
        // miss, and beside an atomic state every record holds.
        (&["hd", "r2"], Reading::Illegal),
        (&["hd", "y"], Reading::Illegal),
        (&["hd", "u"], Reading::Legal),
        // Two history states of nested parents, whose records follow one another, and a
        // default that names a history state, alone or beside a state legal beside each.
        (&["hc", "hr"], Reading::Legal),
        (&["hc", "hr", "u"], Reading::Legal),
        (&["hx", "r1"], Reading::Legal),
        // Beside a pair the reference reads and finds illegal: `s`, which `c` and so every
        // value of `hc` and `hr` cannot stand beside; and `a`, below the region `r1` that
        // every record of `hx` holds.
        (&["hc", "hr", "s"], Reading::Illegal),
        (&["hx", "a"], Reading::Illegal),
    ] {
        let list: Vec<String> = list.iter().map(|id| (*id).to_owned()).collect();
        assert_eq!(
            reference_reading(&chart, &oracle, &list),
            expected,
            "{list:?}"
        );
        let reversed: Vec<String> = list.iter().rev().cloned().collect();
        assert_eq!(
            reference_reading(&chart, &oracle, &reversed),
            expected,
            "{reversed:?}"
        );
    }
}
