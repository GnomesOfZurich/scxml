//! A stored run resumes exactly. Each chart is run on seeded events with
//! guard and quorum answers the caller's evaluator writes down; at every
//! step of the run its configuration is taken as a snapshot, written as
//! JSON, read back and restored on a fresh machine of the same chart, and
//! the rest of the run is replayed from the record alone. Each replayed
//! step must give the result of the uninterrupted run, its microsteps and
//! the transitions they took included, and ask the same questions in the
//! same order; the run must end in the same configuration.
#![cfg(all(feature = "interpret", feature = "xml", feature = "json"))]

#[path = "common/replay.rs"]
pub mod replay;

use replay::{Logged, Recorder, Run, record};
use scxml::interpret::{Env, Event, Machine, Snapshot, StepError, StepResult};
use scxml::{FINGERPRINT_VERSION, HistoryKind, ResolvedChart, StateKind, parse_xml, resolve};

/// Two regions, each with guarded rows and a final state, whose completion
/// leaves the parallel state through its done event.
const PARALLEL: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="both">
    <parallel id="both">
        <state id="left" initial="l1">
            <state id="l1">
                <transition event="a" cond="ready" target="l2"/>
                <transition event="b" target="l2"/>
            </state>
            <state id="l2">
                <transition event="a" target="l1"/>
                <transition event="c" cond="ready" target="l3"/>
            </state>
            <final id="l3"/>
        </state>
        <state id="right" initial="r1">
            <state id="r1"><transition event="a" target="r2"/></state>
            <state id="r2">
                <transition event="b" cond="late" target="r1"/>
                <transition event="c" target="r3"/>
            </state>
            <final id="r3"/>
        </state>
        <transition event="reset" target="both"/>
        <transition event="done.state.both" target="over"/>
    </parallel>
    <state id="over"><transition event="reset" target="both"/></state>
</scxml>
"#;

/// A shallow and a deep history state of one compound state, left and
/// re-entered through either.
const HISTORY: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="work">
    <state id="work" initial="a">
        <history id="shallow" type="shallow"><transition target="a"/></history>
        <history id="deep" type="deep"><transition target="b2"/></history>
        <state id="a"><transition event="next" target="b"/></state>
        <state id="b" initial="b1">
            <state id="b1"><transition event="next" cond="ok" target="b2"/></state>
            <state id="b2"><transition event="next" target="a"/></state>
        </state>
        <transition event="pause" target="away"/>
    </state>
    <state id="away">
        <transition event="back" cond="deep_ok" target="deep"/>
        <transition event="back" target="shallow"/>
    </state>
</scxml>
"#;

/// Guarded eventless rows, from the first configuration on, that a step
/// takes after its event.
const EVENTLESS: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="checking">
    <state id="idle"><transition event="go" target="checking"/></state>
    <state id="checking">
        <transition cond="ok" target="accepted"/>
        <transition cond="retry" target="waiting"/>
        <transition target="idle"/>
    </state>
    <state id="waiting">
        <transition event="tick" target="checking"/>
        <transition event="stop" target="idle"/>
    </state>
    <state id="accepted">
        <transition cond="again" target="idle"/>
        <transition event="done" target="end"/>
    </state>
    <final id="end"/>
</scxml>
"#;

const EXAMPLES: [&str; 6] = [
    "document_lifecycle",
    "history_modes",
    "new_product_approval",
    "onboarding_approval",
    "parallel_checks",
    "settlement",
];

/// A name no chart here knows.
const UNKNOWN: &str = "not_an_event";
const SEEDS: usize = 12;
const STEPS: usize = 24;

fn example(name: &str) -> String {
    let path = format!("{}/examples/{name}.scxml", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn resolved(name: &str, xml: &str) -> ResolvedChart {
    let chart = parse_xml(xml).unwrap_or_else(|e| panic!("{name} parses: {e}"));
    resolve(&chart).unwrap_or_else(|e| panic!("{name} resolves: {e}"))
}

/// What the replays of one chart covered.
#[derive(Debug, Default)]
struct Covered {
    cuts: usize,
    replayed: usize,
    moved: usize,
    asked: usize,
    answered_true: usize,
    answered_false: usize,
    eventless: usize,
    parallel_cuts: usize,
    /// Replayed transitions into a shallow history state whose record the
    /// restored snapshot held.
    shallow_entries: usize,
    /// The same, into a deep history state.
    deep_entries: usize,
    halted_cuts: usize,
}

/// The configuration a snapshot holds, through its JSON text.
fn through_json(snapshot: &Snapshot) -> Snapshot {
    let json = serde_json::to_string(snapshot).expect("a snapshot serializes");
    let read: Snapshot = serde_json::from_str(&json).expect("and reads back");
    assert_eq!(&read, snapshot, "{json}");
    read
}

/// Replay `run` of `xml` from each of its steps on a fresh machine, from the
/// stored snapshot and the stored record.
fn replay_every_cut(name: &str, xml: &str, run: &Run, covered: &mut Covered) {
    let machine_ir = resolved(name, xml);
    let machine = Machine::try_new(&machine_ir).expect("a machine");
    // The record is stored as JSON too, and read back for the replays.
    let json = serde_json::to_string(&run.log).expect("the record serializes");
    let log: Vec<Logged> = serde_json::from_str(&json).expect("and reads back");
    assert_eq!(log, run.log);
    let ir = machine.ir();
    for k in 0..=log.len() {
        let stored = run.configuration(k);
        let snapshot = through_json(&machine.snapshot(stored).expect("a snapshot"));
        let fresh_ir = resolved(name, xml);
        let fresh = Machine::try_new(&fresh_ir).expect("a fresh machine");
        let mut configuration = fresh.restore(&snapshot).expect("the snapshot restores");
        assert_eq!(&configuration, stored, "{name}: the restored configuration");
        let mut held = fresh
            .hold_snapshot(&snapshot)
            .expect("the snapshot is held");
        for (j, logged) in log.iter().enumerate().skip(k) {
            let event = Event::new(logged.event.as_str());
            let guards = Recorder::recorded(&logged.asked);
            let result = fresh
                .step(&configuration, &event, &Env::new(&guards))
                .unwrap_or_else(|e| panic!("{name}: step {j} after a cut at {k}: {e}"));
            assert_eq!(
                result, run.results[j],
                "{name}: step {j} after a cut at {k}"
            );
            assert_eq!(
                guards.asked(),
                logged.asked,
                "{name}: the questions of step {j} after a cut at {k}"
            );
            // The configuration held by position from the snapshot steps the
            // same: every field of the uninterrupted step's result, and the
            // same questions in the same order.
            let held_guards = Recorder::recorded(&logged.asked);
            let step = fresh
                .step_held(held, &event, &Env::new(&held_guards))
                .unwrap_or_else(|e| panic!("{name}: held step {j} after a cut at {k}: {e}"));
            let held_result = StepResult {
                configuration: fresh.configuration_of(&step.held).expect("held"),
                actions: step.actions,
                outcome: step.outcome,
                halted: step.halted,
                blocked: step.blocked,
                microsteps: step.microsteps,
            };
            assert_eq!(
                held_result, run.results[j],
                "{name}: held step {j} after a cut at {k}"
            );
            assert_eq!(
                held_guards.asked(),
                logged.asked,
                "{name}: the questions of held step {j} after a cut at {k}"
            );
            // A replayed transition into a history state the snapshot held a
            // record of comes back in through that stored record.
            for microstep in &result.microsteps {
                for transition in &microstep.transitions {
                    for target in &ir.transitions[transition.index()].targets {
                        let state = &ir.states[target.index()];
                        if !snapshot.history.contains_key(&state.id) {
                            continue;
                        }
                        match state.kind {
                            StateKind::History(HistoryKind::Shallow) => {
                                covered.shallow_entries += 1;
                            }
                            StateKind::History(HistoryKind::Deep) => covered.deep_entries += 1,
                            _ => {}
                        }
                    }
                }
            }
            held = step.held;
            configuration = result.configuration;
            covered.replayed += 1;
        }
        assert_eq!(
            &configuration,
            run.configuration(log.len()),
            "{name}: the last configuration after a cut at {k}"
        );
        covered.cuts += 1;
        let kinds = || {
            stored
                .active
                .iter()
                .filter_map(|id| ir.states.iter().find(|s| s.id == *id).map(|s| s.kind))
        };
        covered.parallel_cuts += usize::from(kinds().any(|k| k == StateKind::Parallel));
        covered.halted_cuts += usize::from(stored.is_halted(&machine));
    }
    for (logged, result) in log.iter().zip(&run.results) {
        covered.moved += usize::from(result.fired());
        covered.asked += logged.asked.len();
        covered.answered_true += logged.asked.iter().filter(|a| a.answer).count();
        covered.answered_false += logged.asked.iter().filter(|a| !a.answer).count();
        covered.eventless += result
            .microsteps
            .iter()
            .filter(|m| m.event.is_none() && !m.transitions.is_empty())
            .count();
    }
}

fn replay_chart(name: &str, xml: &str) -> Covered {
    let ir = resolved(name, xml);
    let machine = Machine::try_new(&ir).expect("a machine");
    let mut covered = Covered::default();
    for seed in 0..SEEDS {
        let seed = 0x0e91_a700 + u64::try_from(seed).expect("fits");
        let run = record(&ir, &machine, seed, STEPS, Some(UNKNOWN));
        replay_every_cut(name, xml, &run, &mut covered);
    }
    println!("{name}: {covered:?}");
    assert!(covered.moved > 0, "{name}: no step moved");
    assert!(
        covered.replayed >= covered.cuts,
        "{name}: {} replayed steps over {} cuts",
        covered.replayed,
        covered.cuts
    );
    if !ir.guards.is_empty() {
        assert!(covered.asked > 0, "{name}: no guard was asked: {covered:?}");
    }
    covered
}

/// Whether the record held answers of both kinds.
fn mixed(covered: &Covered) -> bool {
    covered.answered_true > 0 && covered.answered_false > 0
}

#[test]
fn a_run_restored_at_every_step_of_an_example_finishes_as_the_uninterrupted_run() {
    let (mut cuts, mut answered_true, mut answered_false) = (0, 0, 0);
    for name in EXAMPLES {
        let covered = replay_chart(name, &example(name));
        answered_true += covered.answered_true;
        answered_false += covered.answered_false;
        match name {
            "parallel_checks" => assert!(covered.parallel_cuts > 0, "{covered:?}"),
            "history_modes" => assert!(
                covered.shallow_entries > 0 && covered.deep_entries > 0,
                "{covered:?}"
            ),
            _ => {}
        }
        cuts += covered.cuts;
    }
    println!("{cuts} cuts over the examples, answers true/false {answered_true}/{answered_false}");
    assert!(cuts >= EXAMPLES.len() * 12, "{cuts}");
    assert!(answered_true > 0 && answered_false > 0);
}

#[test]
fn a_run_restored_at_every_step_inside_parallel_regions_finishes_as_the_uninterrupted_run() {
    let covered = replay_chart("parallel", PARALLEL);
    assert!(mixed(&covered), "{covered:?}");
    assert!(covered.parallel_cuts > covered.cuts / 2, "{covered:?}");
    assert!(covered.cuts > SEEDS * STEPS / 2, "{covered:?}");
}

#[test]
fn a_run_restored_at_every_step_with_history_records_finishes_as_the_uninterrupted_run() {
    let covered = replay_chart("history", HISTORY);
    assert!(mixed(&covered), "{covered:?}");
    assert!(
        covered.shallow_entries > 0 && covered.deep_entries > 0,
        "{covered:?}"
    );
}

#[test]
fn a_run_restored_at_every_step_between_eventless_transitions_finishes_as_the_uninterrupted_run() {
    let covered = replay_chart("eventless", EVENTLESS);
    assert!(mixed(&covered), "{covered:?}");
    assert!(covered.eventless > 0, "{covered:?}");
    assert!(covered.asked > 0, "{covered:?}");
}

#[test]
fn a_replay_refuses_a_question_its_record_does_not_hold() {
    let ir = resolved("eventless", EVENTLESS);
    let machine = Machine::try_new(&ir).expect("a machine");
    let start = machine
        .initial(&Env::new(&Recorder::scripted(1, 0)))
        .expect("the first entry")
        .configuration;
    let waiting = machine
        .restore(&Snapshot {
            active: vec!["waiting".into()],
            ..machine.snapshot(&start).expect("a snapshot")
        })
        .expect("waiting restores");
    // `tick` enters `checking`, whose eventless rows ask `ok`: an empty
    // record does not answer it.
    let empty = Recorder::recorded(&[]);
    let refused = machine.step(&waiting, &Event::new("tick"), &Env::new(&empty));
    assert!(
        matches!(refused, Err(StepError::Guard { .. })),
        "{refused:?}"
    );
}

#[test]
fn a_restore_refuses_a_snapshot_of_another_chart_or_of_another_fingerprint_version() {
    let history = resolved("history", HISTORY);
    let parallel = resolved("parallel", PARALLEL);
    let on_history = Machine::try_new(&history).expect("a machine");
    let on_parallel = Machine::try_new(&parallel).expect("a machine");
    let run = record(&parallel, &on_parallel, 7, 4, None);
    let theirs = through_json(
        &on_parallel
            .snapshot(run.configuration(run.log.len()))
            .expect("a snapshot"),
    );
    let mismatch = |found, version| StepError::SnapshotMismatch {
        expected: history.fingerprint(),
        found,
        version,
    };
    assert_eq!(
        on_history.restore(&theirs),
        Err(mismatch(parallel.fingerprint(), FINGERPRINT_VERSION))
    );
    assert_eq!(
        on_history.hold_snapshot(&theirs).map(drop),
        Err(mismatch(parallel.fingerprint(), FINGERPRINT_VERSION))
    );

    // This chart's own snapshot, written under another version of the
    // fingerprint's procedure, is refused too.
    let first = on_history
        .initial(&Env::new(&Recorder::scripted(7, 0)))
        .expect("the first entry")
        .configuration;
    let own = on_history.snapshot(&first).expect("a snapshot");
    assert_eq!(on_history.restore(&own), Ok(first));
    let mut versioned = through_json(&own);
    versioned.fingerprint_version = FINGERPRINT_VERSION.wrapping_add(1);
    let versioned = through_json(&versioned);
    let refused = mismatch(history.fingerprint(), versioned.fingerprint_version);
    assert_eq!(on_history.restore(&versioned), Err(refused.clone()));
    assert_eq!(on_history.hold_snapshot(&versioned).map(drop), Err(refused));
}
