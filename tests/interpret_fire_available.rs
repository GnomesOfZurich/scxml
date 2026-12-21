//! `Machine::fire` against `Machine::available`: from every configuration a
//! bounded run reaches, every transition id of the chart is fired, and the
//! answer must agree with the rows `available` lists for that configuration
//! under the same guard answers.
//!
//! A row whose source state is active is listed; a listed row that was asked
//! holds exactly when its guard and its quorum answer true, and `fire` takes
//! it exactly then. A row whose every listing is shadowed was not asked, and
//! `fire` asks the evaluator itself. An id outside the table is refused as
//! `UnknownTransition`, a row whose source is not active as `NotActive`, and
//! a row whose guard or quorum answers false as `Blocked`. A row that holds
//! is refused as `IllegalEntry` when its entry would be illegal. A taken row
//! ends where a step ends whose first microstep takes that row alone: a step
//! of the chart on an event of the row, when that step selects the row
//! alone, and a step on the probe event of the chart with a probe row added,
//! a copy of the row that only that event selects. With the feature
//! `codegen`, the generated module must print what the interpreter prints
//! for `available` and for `fire` from the same configurations.
#![cfg(feature = "interpret")]

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
// Public, so that the items a test here does not use are not dead code.
#[path = "common/examples.rs"]
pub mod examples;
#[cfg(feature = "codegen")]
#[path = "common/codegen_harness.rs"]
pub mod harness;

use proptest::strategy::{Strategy, ValueTree};
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use scxml::interpret::{
    Available, Blocked, Configuration, Env, Event, GuardContext, GuardError, GuardEvaluator,
    Machine, Micro, Outcome, StepError, StepResult, Verdict,
};
use scxml::{EventDescriptor, GuardId, ResolvedChart, StateKind, TransitionId, resolve};

/// The steps of each bounded run.
const STEPS: usize = 24;
/// The configurations each run keeps, the first it reaches.
const KEPT: usize = 16;
/// The guard answers each chart is run under.
const CASES: u64 = 3;

/// The first `n` charts of the generator on a fixed seed.
fn generated(n: usize) -> Vec<ResolvedChart> {
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let strategy = chart_gen::arb_chart();
    (0..n)
        .filter_map(|_| {
            let chart = strategy
                .new_tree(&mut runner)
                .expect("the generator draws a chart")
                .current();
            resolve(&chart).ok()
        })
        .collect()
}

/// The parallel state `P` holds the deep history state `h1`, whose default
/// names `hq`, the shallow history state of the region `Q`. The row of `w`
/// names `h1` and `q1`. With no record, `h1` stands for `q2`, so `Q` would
/// hold `q1` and `q2`.
pub const PINNED_DEFAULT: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="o">
  <state id="o"><transition event="go" target="P"/></state>
  <parallel id="P">
    <history id="h1" type="deep"><transition target="hq"/></history>
    <state id="Q" initial="q1">
      <history id="hq"><transition target="q2"/></history>
      <state id="q1"><transition event="w" target="h1 q1"/></state>
      <state id="q2"/>
    </state>
    <state id="b"/>
  </parallel>
</scxml>"#;

/// `P` holds the deep history states `h1`, whose default names `hq`, and
/// `h2`, whose default names `q2`. After `re`, `hq` records `q1`, so the row
/// of `w` from `q2` would enter `q1` and `q2`.
pub const KEPT_DEFAULT: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="o">
  <state id="o"><transition event="go" target="P"/></state>
  <state id="P" initial="Q">
    <history id="h1" type="deep"><transition target="hq"/></history>
    <history id="h2" type="deep"><transition target="q2"/></history>
    <state id="Q" initial="q1">
      <history id="hq"><transition target="q2"/></history>
      <state id="q1"><transition event="re" target="Q"/><transition event="n" target="q2"/></state>
      <state id="q2"><transition event="w" target="h1 h2"/></state>
    </state>
  </state>
</scxml>"#;

/// The charts whose row of `w` `resolve` admits and whose entry is illegal
/// from the configuration the events reach, each with those events.
fn illegal_entries() -> [(&'static str, &'static str, &'static [&'static str]); 2] {
    [
        ("pinned default", PINNED_DEFAULT, &["go"]),
        ("kept default", KEPT_DEFAULT, &["go", "re", "n"]),
    ]
}

/// The chart of `xml`, resolved.
fn resolved(xml: &str) -> ResolvedChart {
    resolve(&scxml::parse_xml(xml).expect("the chart parses")).expect("the chart resolves")
}

/// Every example, the charts of [`illegal_entries`], then the generated
/// charts.
fn charts() -> Vec<(String, ResolvedChart)> {
    let mut out = examples::all_resolved();
    out.extend(
        illegal_entries()
            .into_iter()
            .map(|(name, xml, _)| (name.to_string(), resolved(xml))),
    );
    out.extend(
        generated(120)
            .into_iter()
            .enumerate()
            .map(|(n, ir)| (format!("generated {n}"), ir)),
    );
    out
}

/// A small generator of numbers, so that every run of the suite draws the
/// same events and moves.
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

/// Answers each guard by its id and each quorum by its transition, as a
/// fixed function of the case's seed, so that one case answers every ask
/// the same.
struct Seeded(u64);

impl Seeded {
    fn answer(&self, key: u64) -> bool {
        (key.wrapping_add(1).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ self.0) >> 63 != 0
    }

    fn guard(&self, guard: GuardId) -> bool {
        self.answer(guard.index() as u64)
    }

    fn quorum(&self, transition: TransitionId) -> bool {
        self.answer(1 << 32 | transition.index() as u64)
    }

    /// What the row `transition` answers: its guard, then its quorum, as
    /// the interpreter asks them.
    fn verdict(&self, ir: &ResolvedChart, transition: TransitionId) -> Verdict {
        let row = &ir.transitions[transition.index()];
        if let Some(guard) = row.guard_id
            && !self.guard(guard)
        {
            return Verdict::Blocked(Blocked::Guard { transition, guard });
        }
        if let Some(required) = row.quorum
            && !self.quorum(transition)
        {
            return Verdict::Blocked(Blocked::Quorum {
                transition,
                required,
            });
        }
        Verdict::Holds
    }
}

impl GuardEvaluator for Seeded {
    fn holds(&self, guard: GuardId, _: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
        Ok(self.guard(guard))
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        _: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(self.quorum(transition))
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

/// An event name a descriptor matches.
fn name_of(descriptor: &EventDescriptor) -> String {
    match descriptor {
        EventDescriptor::Any => "unknown".to_string(),
        EventDescriptor::Prefix(name) => name.to_string(),
    }
}

/// Whether `cfg` holds an active top-level final state.
fn halted(ir: &ResolvedChart, cfg: &Configuration) -> bool {
    ir.states
        .iter()
        .any(|s| s.parent.is_none() && s.kind == StateKind::Final && cfg.is_active(&s.id))
}

/// The configuration a macrostep ends in, its microsteps taken one at a
/// time from `first` and resumed with no event raised by content the caller
/// runs, so that a chart whose content only the caller sees is run as well.
fn settled(
    machine: &Machine<&ResolvedChart>,
    env: &Env<'_>,
    first: Result<Micro, StepError>,
) -> Result<Configuration, StepError> {
    let mut micro = first?;
    loop {
        let here = micro.configuration().clone();
        match machine.resume(micro, &[], env)? {
            Some(next) => micro = next,
            None => return Ok(here),
        }
    }
}

/// The configurations a bounded run reaches, each with whether it is
/// halted: the first, then each step's end, each step an event drawn from
/// the chart's names or, one time in four, a row `available` says holds,
/// fired. A refused step leaves the run where it was; an initial entry that
/// is refused gives no configuration.
fn reached(
    machine: &Machine<&ResolvedChart>,
    env: &Env<'_>,
    draw: &mut Draw,
) -> Vec<(Configuration, bool)> {
    let ir = machine.ir();
    let names = event_names(ir);
    let mut out: Vec<(Configuration, bool)> = Vec::new();
    let keep = |c: &Configuration, out: &mut Vec<(Configuration, bool)>| {
        if out.len() < KEPT && !out.iter().any(|(k, _)| k == c) {
            out.push((c.clone(), halted(ir, c)));
        }
    };
    let Ok(mut at) = settled(machine, env, machine.begin_initial(env)) else {
        return out;
    };
    keep(&at, &mut out);
    for _ in 0..STEPS {
        if halted(ir, &at) {
            break;
        }
        let holding: Vec<TransitionId> = machine
            .available(&at, env)
            .expect("a reached configuration lists its rows")
            .iter()
            .filter(|a| a.verdict == Verdict::Holds)
            .map(|a| a.candidate.transition)
            .collect();
        let next = if !holding.is_empty() && draw.below(4) == 0 {
            machine
                .fire(&at, holding[draw.below(holding.len())], env)
                .map(|r| r.configuration)
        } else {
            let name = &names[draw.below(names.len())];
            let event = Event::new(name.as_str());
            settled(machine, env, machine.begin(&at, &event, env))
        };
        let Ok(next) = next else { continue };
        keep(&next, &mut out);
        at = next;
    }
    out
}

/// The chart with one row added after the others: a copy of the row `id`
/// whose only descriptor is `event`, with no delay, listed last among the
/// rows of its source. The rows of the chart are kept as they are, so a step
/// on `event` that selects the copy alone takes the exit set, the actions and
/// the entry set of `id`, then settles on the rows of the chart.
fn with_probe(ir: &ResolvedChart, id: TransitionId, event: &str) -> ResolvedChart {
    let mut out = ir.clone();
    let mut row = ir.transitions[id.index()].clone();
    row.descriptors = vec![EventDescriptor::Prefix(event.into())];
    row.delay = None;
    let copy = TransitionId::new(ir.transitions.len() as u32);
    out.states[row.source.index()].transitions.push(copy);
    out.transitions.push(row);
    out.events.push(event.into());
    out.events.sort();
    out.events.dedup();
    out
}

/// An event name that no row of `ir` takes and that its probe row's
/// descriptor does not match in any event the chart raises, so that only the
/// external probe event selects the probe row.
fn probe_event(ir: &ResolvedChart) -> String {
    let mut name = "probe".to_string();
    loop {
        let taken = ir
            .transitions
            .iter()
            .flat_map(|t| &t.descriptors)
            .any(|d| d.name().is_some_and(|_| d.matches(&name)));
        let own = EventDescriptor::Prefix(name.as_str().into());
        let raised = ir.internal_events.iter().any(|e| own.matches(e));
        if !taken && !raised {
            return name;
        }
        name.push('x');
    }
}

/// The chart's probe rows, one machine for each row of the chart, and the
/// event that selects them.
struct Probes<'c> {
    event: String,
    machines: Vec<Machine<&'c ResolvedChart>>,
}

/// The answers of `Seeded` in a chart with a probe row: the probe row's
/// quorum answers as the quorum of the row it copies.
struct Aliased<'a> {
    answers: &'a Seeded,
    copy: TransitionId,
    row: TransitionId,
}

impl GuardEvaluator for Aliased<'_> {
    fn holds(&self, guard: GuardId, _: &str, _: &GuardContext<'_>) -> Result<bool, GuardError> {
        Ok(self.answers.guard(guard))
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        _: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        let asked = if transition == self.copy {
            self.row
        } else {
            transition
        };
        Ok(self.answers.quorum(asked))
    }
}

/// Whether a row of `*` has an active source in `cfg`: such a row may be
/// selected beside the probe row, or before it, so the probe step does not
/// take the probe row alone.
fn any_active(ir: &ResolvedChart, cfg: &Configuration) -> bool {
    ir.transitions.iter().any(|r| {
        r.descriptors.contains(&EventDescriptor::Any)
            && cfg.is_active(&ir.states[r.source.index()].id)
    })
}

/// What the checks of one chart counted.
#[derive(Debug, Default)]
struct Counts {
    configurations: usize,
    halted: usize,
    unknown: usize,
    not_active: usize,
    blocked: usize,
    taken: usize,
    refused_after_taking: usize,
    shadowed_only: usize,
    compared_with_step: usize,
    compared_with_probe: usize,
    beside_any: usize,
}

impl Counts {
    fn add(&mut self, other: &Counts) {
        self.configurations += other.configurations;
        self.halted += other.halted;
        self.unknown += other.unknown;
        self.not_active += other.not_active;
        self.blocked += other.blocked;
        self.taken += other.taken;
        self.refused_after_taking += other.refused_after_taking;
        self.shadowed_only += other.shadowed_only;
        self.compared_with_step += other.compared_with_step;
        self.compared_with_probe += other.compared_with_probe;
        self.beside_any += other.beside_any;
    }
}

/// Whether `error` refuses the row before taking it: one of the three
/// refusals the docs of `fire` name.
fn refused_before_taking(error: &StepError) -> bool {
    matches!(
        error,
        StepError::UnknownTransition { .. }
            | StepError::NotActive { .. }
            | StepError::Blocked { .. }
    )
}

/// Whether `error` refuses the step after the row was selected: an entry
/// that would be illegal, or content only the caller sees or a bound, met in
/// the microsteps that follow.
fn refused_after_taking(error: &StepError) -> bool {
    matches!(
        error,
        StepError::IllegalEntry { .. }
            | StepError::NeedsContent { .. }
            | StepError::Livelock { .. }
            | StepError::TooManyActions { .. }
            | StepError::TooManyQueuedEvents { .. }
    )
}

/// `error` with the probe row `copy` named as the row it copies: a livelock
/// lists the rows taken last, and an illegal entry the rows of its microstep.
fn unaliased(error: StepError, copy: TransitionId, row: TransitionId) -> StepError {
    let named = |transitions: Vec<TransitionId>| -> Vec<TransitionId> {
        transitions
            .into_iter()
            .map(|t| if t == copy { row } else { t })
            .collect()
    };
    match error {
        StepError::Livelock {
            bound,
            configuration,
            transitions,
        } => StepError::Livelock {
            bound,
            configuration,
            transitions: named(transitions),
        },
        StepError::IllegalEntry {
            transitions,
            reason,
            state,
        } => StepError::IllegalEntry {
            transitions: named(transitions),
            reason,
            state,
        },
        other => other,
    }
}

/// Every check of `fire` against `available` from the reached
/// configuration `cfg`, which is halted when `halted` is, for every id of
/// the table and two past its end.
fn check_configuration(
    what: &str,
    machine: &Machine<&ResolvedChart>,
    probes: &Probes<'_>,
    env: &Env<'_>,
    answers: &Seeded,
    (cfg, halted): (&Configuration, bool),
    counts: &mut Counts,
) {
    let ir = machine.ir();
    let rows = machine
        .available(cfg, env)
        .unwrap_or_else(|e| panic!("{what}: available refused {cfg:?}: {e}"));
    counts.configurations += 1;
    if halted {
        // A halted configuration lists nothing, and fire answers Halted for
        // every id and leaves the configuration as it was.
        counts.halted += 1;
        assert!(rows.is_empty(), "{what}: a halted configuration lists rows");
        for t in 0..ir.transitions.len() + 2 {
            let id = TransitionId::new(t as u32);
            let fired = machine
                .fire(cfg, id, env)
                .unwrap_or_else(|e| panic!("{what}: row {t} from a halted {cfg:?}: {e}"));
            assert_eq!(fired.outcome, Outcome::Halted, "{what}: row {t}");
            assert_eq!(&fired.configuration, cfg, "{what}: row {t}");
        }
        return;
    }
    for t in 0..ir.transitions.len() + 2 {
        let id = TransitionId::new(t as u32);
        let listed: Vec<(usize, &Available<'_>)> = rows
            .iter()
            .enumerate()
            .filter(|(_, a)| a.candidate.transition == id)
            .collect();
        let fired = machine.fire(cfg, id, env);
        let Some(row) = ir.transition(id) else {
            counts.unknown += 1;
            assert!(listed.is_empty(), "{what}: row {t} past the table listed");
            assert!(
                matches!(&fired, Err(StepError::UnknownTransition { transition }) if *transition == id),
                "{what}: row {t} past the table: {fired:?}"
            );
            continue;
        };
        let source = &ir.states[row.source.index()].id;
        if !cfg.is_active(source) {
            counts.not_active += 1;
            assert!(
                listed.is_empty(),
                "{what}: row {t} of the inactive {source} listed from {cfg:?}"
            );
            assert!(
                matches!(&fired, Err(StepError::NotActive { transition, state })
                    if *transition == id && state == source),
                "{what}: row {t} of the inactive {source}: {fired:?}"
            );
            continue;
        }
        // The source is active, so the row is listed for each active leaf
        // below it, every listing that was asked with the same verdict.
        assert!(
            !listed.is_empty(),
            "{what}: row {t} of the active {source} not listed from {cfg:?}"
        );
        let expected = answers.verdict(ir, id);
        let asked: Vec<&Verdict> = listed
            .iter()
            .map(|(_, a)| &a.verdict)
            .filter(|v| **v != Verdict::Shadowed)
            .collect();
        for verdict in &asked {
            assert_eq!(**verdict, expected, "{what}: row {t} from {cfg:?}");
        }
        if asked.is_empty() {
            counts.shadowed_only += 1;
        }
        // A shadowed listing has an earlier row of the same leaf that holds.
        for (at, a) in listed
            .iter()
            .filter(|(_, a)| a.verdict == Verdict::Shadowed)
        {
            assert!(
                rows[..*at]
                    .iter()
                    .any(|b| b.candidate.state == a.candidate.state && b.verdict == Verdict::Holds),
                "{what}: row {t} shadowed with no earlier row that holds"
            );
        }
        // Fire takes the row exactly when available says it holds, or, when
        // every listing is shadowed, when the evaluator says it does.
        let enabled = asked
            .first()
            .map_or(expected == Verdict::Holds, |v| **v == Verdict::Holds);
        match &fired {
            Err(StepError::Blocked { transition }) => {
                assert_eq!(*transition, id, "{what}: row {t}");
                assert!(!enabled, "{what}: row {t} holds but fire refused it");
                counts.blocked += 1;
            }
            Err(e) if refused_before_taking(e) => {
                panic!("{what}: row {t} of the active {source}: {e}")
            }
            Err(e) => {
                assert!(
                    refused_after_taking(e),
                    "{what}: row {t} of the active {source}: {e}"
                );
                assert!(enabled, "{what}: row {t} is blocked but fire took it");
                counts.refused_after_taking += 1;
                if any_active(ir, cfg) {
                    counts.beside_any += 1;
                } else {
                    compare_with_probe(what, probes, answers, cfg, id, &fired);
                    counts.compared_with_probe += 1;
                }
            }
            Ok(taken) => {
                assert!(enabled, "{what}: row {t} is blocked but fire took it");
                assert_eq!(taken.outcome, Outcome::Taken, "{what}: row {t}");
                let first = taken.microsteps.first().expect("a taken row's microstep");
                assert_eq!(first.transitions, [id], "{what}: row {t}");
                assert_eq!(first.event, None, "{what}: row {t}");
                counts.taken += 1;
                counts.compared_with_step +=
                    compare_with_step(what, machine, env, cfg, id, &row.descriptors, taken);
                if any_active(ir, cfg) {
                    counts.beside_any += 1;
                } else {
                    compare_with_probe(what, probes, answers, cfg, id, &fired);
                    counts.compared_with_probe += 1;
                }
            }
        }
    }
}

/// The step on the probe event from `cfg` in the chart with the probe row of
/// `id`, against what `fire` answered for `id`: with no row of `*` active,
/// that step selects the probe row alone, so it must answer as `fire` did,
/// the probe row and the probe event in its first microstep where `fire` has
/// `id` and no event.
fn compare_with_probe(
    what: &str,
    probes: &Probes<'_>,
    answers: &Seeded,
    cfg: &Configuration,
    id: TransitionId,
    fired: &Result<StepResult, StepError>,
) {
    let probe = &probes.machines[id.index()];
    let copy = TransitionId::new(probe.ir().transitions.len() as u32 - 1);
    let aliased = Aliased {
        answers,
        copy,
        row: id,
    };
    let env = Env::new(&aliased);
    let stepped = probe.step(cfg, &Event::new(probes.event.as_str()), &env);
    let t = id.index();
    match (fired, &stepped) {
        (Ok(fired), Ok(stepped)) => {
            let first = stepped.microsteps.first().expect("a taken row's microstep");
            assert_eq!(first.transitions, [copy], "{what}: row {t}, probe step");
            assert_eq!(
                first.event.as_ref().map(|e| e.name.as_str()),
                Some(probes.event.as_str()),
                "{what}: row {t}, probe step"
            );
            assert_eq!(
                stepped.configuration, fired.configuration,
                "{what}: row {t} fired and stepped as its probe from {cfg:?}"
            );
            assert_eq!(stepped.outcome, fired.outcome, "{what}: row {t}");
            assert_eq!(stepped.halted, fired.halted, "{what}: row {t}");
            assert_eq!(stepped.blocked, fired.blocked, "{what}: row {t}");
            assert_eq!(stepped.actions, fired.actions, "{what}: row {t}");
            assert_eq!(first.exited, fired.microsteps[0].exited, "{what}: row {t}");
            assert_eq!(
                first.entered, fired.microsteps[0].entered,
                "{what}: row {t}"
            );
            assert_eq!(
                stepped.microsteps[1..],
                fired.microsteps[1..],
                "{what}: row {t}, the microsteps after the first"
            );
        }
        (Err(fired), Err(stepped)) => assert_eq!(
            &unaliased(stepped.clone(), copy, id),
            fired,
            "{what}: row {t} refused after it was taken from {cfg:?}"
        ),
        _ => panic!("{what}: row {t} fired {fired:?}, its probe stepped {stepped:?}"),
    }
}

/// For each descriptor of the fired row, the step on an event it matches,
/// when that step's first microstep takes the row alone: the step must end
/// where fire ended, by the same microsteps after the first, and the first
/// must exit and enter the same states. Returns how many steps it compared.
fn compare_with_step(
    what: &str,
    machine: &Machine<&ResolvedChart>,
    env: &Env<'_>,
    cfg: &Configuration,
    id: TransitionId,
    descriptors: &[EventDescriptor],
    fired: &StepResult,
) -> usize {
    let mut compared = 0;
    for descriptor in descriptors {
        let event = Event::new(name_of(descriptor).as_str());
        let Ok(stepped) = machine.step(cfg, &event, env) else {
            continue;
        };
        let Some(first) = stepped.microsteps.first() else {
            continue;
        };
        if first.transitions != [id] {
            continue;
        }
        compared += 1;
        assert_eq!(
            stepped.configuration,
            fired.configuration,
            "{what}: row {} fired and stepped on {}",
            id.index(),
            event.name
        );
        assert_eq!(stepped.outcome, Outcome::Taken);
        assert_eq!(stepped.halted, fired.halted);
        assert_eq!(first.exited, fired.microsteps[0].exited);
        assert_eq!(first.entered, fired.microsteps[0].entered);
        assert_eq!(stepped.microsteps[1..], fired.microsteps[1..]);
        assert_eq!(stepped.actions, fired.actions);
    }
    compared
}

#[test]
fn fire_takes_exactly_the_rows_available_says_hold() {
    let mut total = Counts::default();
    let mut charts_checked = 0;
    for (name, ir) in charts() {
        let Ok(machine) = Machine::try_new(&ir) else {
            continue;
        };
        let event = probe_event(&ir);
        let probed: Vec<ResolvedChart> = (0..ir.transitions.len())
            .map(|t| with_probe(&ir, TransitionId::new(t as u32), &event))
            .collect();
        let probes = Probes {
            machines: probed
                .iter()
                .map(|p| {
                    Machine::try_new(p)
                        .unwrap_or_else(|e| panic!("{name}: the chart with a probe row: {e}"))
                })
                .collect(),
            event,
        };
        charts_checked += 1;
        for case in 0..CASES {
            let what = format!("{name}, case {case}");
            let answers = Seeded(case.wrapping_mul(0xA076_1D64_78BD_642F) ^ 0x5bd1);
            let env = Env::new(&answers);
            let mut draw = Draw(case + 1);
            let mut counts = Counts::default();
            for (cfg, halted) in reached(&machine, &env, &mut draw) {
                check_configuration(
                    &what,
                    &machine,
                    &probes,
                    &env,
                    &answers,
                    (&cfg, halted),
                    &mut counts,
                );
            }
            total.add(&counts);
        }
    }
    println!("{charts_checked} charts: {total:?}");
    assert!(charts_checked > 60, "{charts_checked} charts");
    assert!(total.configurations > 200, "{total:?}");
    assert!(total.halted > 0 && total.shadowed_only > 0, "{total:?}");
    assert!(total.unknown > 0 && total.not_active > 500, "{total:?}");
    assert!(total.blocked > 50 && total.taken > 200, "{total:?}");
    assert!(total.compared_with_step > 100, "{total:?}");
    assert_eq!(
        total.compared_with_probe + total.beside_any,
        total.taken + total.refused_after_taking,
        "{total:?}"
    );
    assert!(total.compared_with_probe > 200, "{total:?}");
}

/// A row `available` says holds and whose entry would be illegal is refused
/// by `fire` as `IllegalEntry`, the refusal a step on the row's event gives.
#[test]
fn fire_refuses_a_row_that_holds_when_its_entry_is_illegal() {
    for (name, xml, events) in illegal_entries() {
        let ir = resolved(xml);
        let machine = Machine::try_new(&ir).expect("admitted");
        let event = probe_event(&ir);
        let probed: Vec<ResolvedChart> = (0..ir.transitions.len())
            .map(|t| with_probe(&ir, TransitionId::new(t as u32), &event))
            .collect();
        let probes = Probes {
            machines: probed
                .iter()
                .map(|p| Machine::try_new(p).expect("admitted"))
                .collect(),
            event,
        };
        let answers = Seeded(0);
        let env = Env::new(&answers);
        let mut at = settled(&machine, &env, machine.begin_initial(&env)).expect("entered");
        for e in events {
            at = settled(&machine, &env, machine.begin(&at, &Event::new(*e), &env))
                .expect("stepped");
        }
        let w = ir
            .transitions
            .iter()
            .position(|t| t.descriptors.iter().any(|d| d.matches("w")))
            .map(|t| TransitionId::new(t as u32))
            .expect("the row of w");
        let listed = machine.available(&at, &env).expect("listed");
        assert!(
            listed
                .iter()
                .any(|a| a.candidate.transition == w && a.verdict == Verdict::Holds),
            "{name}: the row of w holds"
        );
        let fired = machine.fire(&at, w, &env);
        assert!(
            matches!(&fired, Err(StepError::IllegalEntry { transitions, .. }) if *transitions == [w]),
            "{name}: {fired:?}"
        );
        let mut counts = Counts::default();
        check_configuration(
            name,
            &machine,
            &probes,
            &env,
            &answers,
            (&at, false),
            &mut counts,
        );
        assert_eq!(counts.refused_after_taking, 1, "{name}: {counts:?}");
        assert_eq!(
            counts.compared_with_probe,
            counts.taken + 1,
            "{name}: {counts:?}"
        );
    }
}

/// A row shadowed in one leaf and asked in no other is still taken by
/// fire, which asks its guard itself; with its guard false it is blocked.
#[test]
fn fire_asks_the_guard_of_a_row_every_listing_shadows() {
    let ir = resolve(
        &scxml::parse_xml(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
                 <state id="a">
                   <transition event="go" target="b"/>
                   <transition event="go" cond="late" target="c"/>
                 </state>
                 <state id="b"/>
                 <state id="c"/>
               </scxml>"#,
        )
        .expect("the chart parses"),
    )
    .expect("the chart resolves");
    let machine = Machine::try_new(&ir).expect("admitted");
    for late in [true, false] {
        let guards = scxml::interpret::guards_by_text(|_| late, |_| true);
        let env = Env::new(&guards);
        let at = machine.initial(&env).expect("entered").configuration;
        let rows = machine.available(&at, &env).expect("listed");
        assert_eq!(rows[1].verdict, Verdict::Shadowed);
        let fired = machine.fire(&at, TransitionId::new(1), &env);
        if late {
            assert_eq!(fired.expect("taken").configuration.active, ["c"]);
        } else {
            assert!(matches!(fired, Err(StepError::Blocked { .. })), "{fired:?}");
        }
    }
}

/// The generated module against the interpreter: from the configurations
/// the interpreter's runs reach, the rows `available_with` lists and what
/// `fire_with` does with each row, under guards that all hold, all fail,
/// and are scripted.
#[cfg(feature = "codegen")]
mod generated_module {
    use super::harness::interpreter::lines;
    use super::harness::{charts, events_for, generated_chart, run_generated, seed_of};
    use scxml::ResolvedChart;

    const TEST: &str = "the_generated_fire_and_available_agree_with_the_interpreter";
    /// The configurations each chart is checked from.
    const KEPT: usize = 8;
    /// Charts of more rows are left out, so that each script stays small.
    const MOST_ROWS: usize = 64;

    /// The configurations the interpreter reaches on the chart's event
    /// scripts, as `SET` takes them: the active ids, then the records.
    fn configurations(ir: &ResolvedChart, seed: u64) -> Vec<String> {
        let script: String = events_for(ir, seed)
            .lines()
            .take(200)
            .map(|l| format!("{l}\n"))
            .collect();
        let mut out: Vec<String> = Vec::new();
        for line in lines(ir, &script).0 {
            let Some(rest) = line.strip_prefix("OK active=") else {
                continue;
            };
            let (active, rest) = rest.split_once(" history=").expect("a history");
            let (history, _) = rest.split_once(" actions=").expect("actions");
            let set = format!("{active} {history}");
            if out.len() < KEPT && !out.contains(&set) {
                out.push(set);
            }
        }
        out
    }

    /// What each `AVAIL` and `FIRE` line of a mode whose answers are fixed
    /// must say. The answer of each row is known from the chart
    /// ([`answer`]): a listing that was asked gives it, a row not listed is
    /// refused as not active, a listed row that holds is taken, or refused
    /// after it was taken, and a listed row that does not hold is refused as
    /// blocked, whether or not its listings were shadowed. The script of a mode is
    /// `GUARDS`, `QUORUM` and `RUN`, then for each of the `sets`
    /// configurations `SET` and `AVAIL`, then `SET` and `TRACE FIRE <row>` for
    /// each row, and each command prints one line, so each line is read at
    /// the place of its command.
    fn check_fixed(
        name: &str,
        mode: &str,
        ir: &ResolvedChart,
        sets: usize,
        printed: &[String],
    ) -> usize {
        let rows_n = ir.transitions.len();
        let per_set = 2 + 2 * rows_n;
        assert_eq!(
            printed.len(),
            3 + sets * per_set,
            "{name} {mode}: one line for each command"
        );
        let mut checked = 0;
        for s in 0..sets {
            let base = 3 + s * per_set;
            assert_eq!(printed[base], "SET", "{name} {mode}: configuration {s}");
            let avail = &printed[base + 1];
            let listed = avail
                .strip_prefix("AVAIL ")
                .unwrap_or_else(|| panic!("{name} {mode}: configuration {s}: {avail}"));
            let rows: Vec<(usize, &str)> = listed
                .split(';')
                .filter(|r| !r.is_empty())
                .map(|r| {
                    let mut parts = r.splitn(4, ':');
                    let t = parts.next().expect("a row").parse().expect("a position");
                    (t, parts.nth(2).expect("a verdict"))
                })
                .collect();
            for t in 0..rows_n {
                assert_eq!(printed[base + 2 + 2 * t], "SET", "{name} {mode}: row {t}");
                let fired = &printed[base + 3 + 2 * t];
                check_fire(name, mode, &rows, t, &answer(ir, mode, t), fired);
                checked += 1;
            }
        }
        checked
    }

    /// The refusals of a row that was selected: an entry that would be
    /// illegal, or content only the caller sees or a bound, met in the
    /// microsteps that follow.
    const AFTER_TAKING: [&str; 5] = [
        "ERR illegal-entry ",
        "ERR needs-content ",
        "ERR livelock ",
        "ERR actions ",
        "ERR queue ",
    ];

    /// The verdict `available_with` prints for row `t` when it asks it, in a
    /// mode whose answers are fixed: under `GUARDS hold` and `QUORUM met`
    /// every row holds; under `GUARDS fail` and `QUORUM unmet` a row with a
    /// guard is blocked by it, a row with a quorum and no guard by its quorum,
    /// and a row with neither holds.
    fn answer(ir: &ResolvedChart, mode: &str, t: usize) -> String {
        let row = &ir.transitions[t];
        match (mode, row.guard_id, row.quorum) {
            ("fail", Some(guard), _) => format!("guard:{}", guard.index()),
            ("fail", None, Some(required)) => format!("quorum:{required}"),
            _ => "holds".to_string(),
        }
    }

    /// What `fire` printed for row `t`, whose answer is `expected`, against
    /// the rows `available` listed.
    fn check_fire(
        name: &str,
        mode: &str,
        rows: &[(usize, &str)],
        t: usize,
        expected: &str,
        fired: &str,
    ) {
        let listed: Vec<&str> = rows
            .iter()
            .filter(|(r, _)| *r == t)
            .map(|(_, v)| *v)
            .collect();
        for verdict in &listed {
            assert!(
                *verdict == "shadowed" || *verdict == expected,
                "{name} {mode}: row {t} listed {verdict}, its answer is {expected}"
            );
        }
        if fired.starts_with("TRACE outcome=Halted ") {
            assert!(rows.is_empty(), "{name} {mode}: halted with rows listed");
        } else if listed.is_empty() {
            assert!(
                fired.starts_with(&format!("ERR not-active {t} ")),
                "{name} {mode}: row {t} not listed: {fired}"
            );
        } else if expected == "holds" {
            assert!(
                fired.starts_with("TRACE outcome=Taken ")
                    || AFTER_TAKING.iter().any(|p| fired.starts_with(p)),
                "{name} {mode}: row {t} holds: {fired}"
            );
        } else {
            assert_eq!(
                fired,
                format!("ERR blocked {t}"),
                "{name} {mode}: row {t} answers {expected}"
            );
        }
    }

    #[test]
    #[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
    fn the_generated_fire_and_available_agree_with_the_interpreter() {
        let mut list: Vec<(String, ResolvedChart)> = charts();
        list.extend((0..6u64).filter_map(|seed| {
            generated_chart(0xF1AE_0000 + seed).map(|ir| (format!("drawn_{seed}"), ir))
        }));
        list.extend(
            super::illegal_entries()
                .into_iter()
                .map(|(name, xml, _)| (name.replace(' ', "_"), super::resolved(xml))),
        );
        let mut illegal = 0;
        let mut checked = 0;
        let mut kept = 0;
        let mut built = 0;
        for (n, (name, ir)) in list.into_iter().enumerate() {
            if ir.transitions.len() > MOST_ROWS || ir.transitions.is_empty() {
                continue;
            }
            let sets = configurations(&ir, seed_of(n));
            if sets.is_empty() {
                continue;
            }
            kept += sets.len();
            let mut script = String::new();
            let modes = [("hold", "met"), ("fail", "unmet"), ("script", "script")];
            for (guards, quorum) in modes {
                script.push_str(&format!("GUARDS {guards}\nQUORUM {quorum}\nRUN 0\n"));
                for set in &sets {
                    script.push_str(&format!("SET {set}\nAVAIL\n"));
                    for t in 0..ir.transitions.len() {
                        script.push_str(&format!("SET {set}\nTRACE FIRE {t}\n"));
                    }
                }
            }
            let interpreted = lines(&ir, &script).0;
            let generated = run_generated(TEST, &name, &ir, &script);
            built += 1;
            assert_eq!(generated, interpreted, "{name}: the engines differ");
            // The printed lines of each mode, split at its `GUARDS` line.
            let starts: Vec<usize> = interpreted
                .iter()
                .enumerate()
                .filter(|(_, l)| *l == "GUARDS")
                .map(|(i, _)| i)
                .chain([interpreted.len()])
                .collect();
            assert!(
                interpreted.iter().all(|l| l != "SET refused"),
                "{name}: a reached configuration refused"
            );
            illegal += interpreted
                .iter()
                .filter(|l| l.starts_with("ERR illegal-entry "))
                .count();
            for (mode, range) in ["hold", "fail"].iter().zip(starts.windows(2)) {
                let printed = &interpreted[range[0]..range[1]];
                checked += check_fixed(&name, mode, &ir, sets.len(), printed);
            }
        }
        println!(
            "{built} modules, {kept} configurations, {checked} fires checked, {illegal} illegal entries"
        );
        assert!(built > 10, "{built} modules");
        assert!(illegal > 0, "no fire met an illegal entry");
        assert!(checked > 1_000, "{checked} fires checked");
    }
}
