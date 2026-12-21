//! A stored run resumes exactly across the engines. The interpreter runs an
//! example on seeded events with the guard answers its caller writes down;
//! the generated module of the example, compiled into this test from its
//! golden, replays the same record. At every step of the run each engine's
//! configuration is written as its snapshot in JSON and read by the other,
//! and each finishes the run from the record alone: every step gives the
//! microsteps, the transitions, the actions, the outcome and the
//! configuration of the uninterrupted interpreter run, and asks the same
//! questions in the same order.
#![cfg(all(
    feature = "codegen",
    feature = "interpret",
    feature = "xml",
    feature = "json"
))]

#[path = "common/replay.rs"]
pub mod replay;

use std::cell::RefCell;

use replay::{Asked, Kind, Recorder, Run, record};
use scxml::interpret::{Env, Event, Machine, Snapshot, StepResult};
use scxml::{ResolvedChart, parse_xml, resolve};

mod serde_parallel_checks {
    include!("golden/codegen/serde_parallel_checks.rs");
}

mod serde_history_modes {
    include!("golden/codegen/serde_history_modes.rs");
}

// A chart module of shared mode with its engine.
mod shared_serde {
    pub mod engine {
        include!("golden/codegen/shared/serde_engine.rs");
    }

    pub mod history_modes {
        include!("golden/codegen/shared/serde_history_modes.rs");
    }
}

/// A name the examples do not know.
const UNKNOWN: &str = "not_an_event";
const SEEDS: u64 = 12;
const STEPS: usize = 24;

fn example(name: &str) -> ResolvedChart {
    let path = format!("{}/examples/{name}.scxml", env!("CARGO_MANIFEST_DIR"));
    let xml = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    resolve(&parse_xml(&xml).expect("the example parses")).expect("the example resolves")
}

/// The answer the record holds for a question, written down in `asked`, or
/// the question refused.
fn recorded(
    log: &[Asked],
    asked: &RefCell<Vec<Asked>>,
    kind: Kind,
    transition: usize,
    event: Option<&str>,
    active: Vec<&str>,
) -> Result<bool, String> {
    let mut question = Asked {
        kind,
        transition,
        event: event.map(String::from),
        active: active.into_iter().map(String::from).collect(),
        answer: false,
    };
    question.answer = log
        .iter()
        .find(|a| a.same_question(&question))
        .map(|a| a.answer)
        .ok_or_else(|| format!("not in the record: {question:?}"))?;
    let answer = question.answer;
    asked.borrow_mut().push(question);
    Ok(answer)
}

/// One action as the module writes it: its position in the action table,
/// its phase and the id of the state that owns it.
type Act = (usize, String, String);

/// One microstep as the module writes it: the event, the transitions'
/// positions, and the ids of the states exited and entered.
type Move = (Option<String>, Vec<usize>, Vec<String>, Vec<String>);

/// What one step of the interpreter did, as the module writes it.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    outcome: String,
    halted: Option<String>,
    microsteps: Vec<Move>,
    actions: Vec<Act>,
    active: Vec<String>,
    history: Vec<(String, Vec<String>)>,
}

fn seen(ir: &ResolvedChart, result: &StepResult) -> Seen {
    let ids = |list: &[scxml::StateId]| -> Vec<String> {
        list.iter()
            .map(|s| ir.states[s.index()].id.to_string())
            .collect()
    };
    Seen {
        outcome: format!("{:?}", result.outcome),
        halted: result.halted.map(|s| ir.states[s.index()].id.to_string()),
        microsteps: result
            .microsteps
            .iter()
            .map(|m| {
                (
                    m.event.as_ref().map(|e| e.name.to_string()),
                    m.transitions.iter().map(|t| t.index()).collect(),
                    ids(&m.exited),
                    ids(&m.entered),
                )
            })
            .collect(),
        actions: result
            .actions
            .iter()
            .map(|a| (a.id.index(), format!("{:?}", a.phase), a.state.to_string()))
            .collect(),
        active: result
            .configuration
            .active
            .iter()
            .map(ToString::to_string)
            .collect(),
        history: result
            .configuration
            .history
            .iter()
            .map(|(h, r)| (h.to_string(), r.iter().map(ToString::to_string).collect()))
            .collect(),
    }
}

/// Replay the record of each seeded interpreter run of the example `$name`
/// on the module `$m`, whose evaluator trait is `$guards`, uninterrupted
/// and from a snapshot at each step taken by either engine. Returns the
/// number of cuts.
macro_rules! resumes {
    ($($m:ident)::+, ($guards:path), $name:expr) => {{
        use $($m)::+::{Config, Context, Guard, Guards, Transition};

        /// The module's evaluator: the answers of one recorded step, and the
        /// questions the module asked, in order.
        struct Answers<'a>(&'a [Asked], RefCell<Vec<Asked>>);

        impl<'a> Answers<'a> {
            fn of(log: &'a [Asked]) -> Self {
                Self(log, RefCell::new(Vec::new()))
            }

            fn asked(&self) -> Vec<Asked> {
                self.1.borrow().clone()
            }
        }

        impl $guards for Answers<'_> {
            type Error = String;

            fn holds(&self, _: Guard, cx: &Context<'_>) -> Result<bool, String> {
                let active = cx.config.active_ids();
                recorded(self.0, &self.1, Kind::Guard, cx.transition.id(), cx.event, active)
            }

            fn quorum_met(
                &self,
                transition: Transition,
                _: u32,
                cx: &Context<'_>,
            ) -> Result<bool, String> {
                let active = cx.config.active_ids();
                recorded(self.0, &self.1, Kind::Quorum, transition.id(), cx.event, active)
            }
        }

        /// What one step of the module did, in the interpreter's terms.
        fn module_seen(result: &$($m)::+::StepResult) -> Seen {
            let mut history: Vec<(String, Vec<String>)> = result
                .config
                .history_ids()
                .into_iter()
                .map(|(h, r)| (h.to_string(), r.into_iter().map(String::from).collect()))
                .collect();
            // The interpreter keys its records by id, the module by position.
            history.sort();
            Seen {
                outcome: format!("{:?}", result.outcome),
                halted: result.halted.map(String::from),
                microsteps: result
                    .microsteps
                    .iter()
                    .map(|m| {
                        (
                            m.event.clone(),
                            m.transitions.iter().map(|t| t.id()).collect(),
                            m.exited.iter().map(|s| s.to_string()).collect(),
                            m.entered.iter().map(|s| s.to_string()).collect(),
                        )
                    })
                    .collect(),
                actions: result
                    .actions
                    .iter()
                    .map(|a| (a.id, format!("{:?}", a.phase), a.state.to_string()))
                    .collect(),
                active: result.config.active_ids().into_iter().map(String::from).collect(),
                history,
            }
        }

        /// The module's steps from `from`, at step `k` of `run`, to its end.
        fn finish(ir: &ResolvedChart, run: &Run, k: usize, from: Config, what: &str) -> Config {
            let mut config = from;
            for (j, logged) in run.log.iter().enumerate().skip(k) {
                let answers = Answers::of(&logged.asked);
                let result = config
                    .step_named(&logged.event, &answers)
                    .unwrap_or_else(|e| panic!("{}: {what}, step {j}: {e:?}", $name));
                assert_eq!(
                    module_seen(&result),
                    seen(ir, &run.results[j]),
                    "{}: {what}, step {j}",
                    $name
                );
                assert_eq!(
                    answers.asked(),
                    logged.asked,
                    "{}: {what}, the questions of step {j}",
                    $name
                );
                config = result.config;
            }
            config
        }

        let ir = example($name);
        let machine = Machine::try_new(&ir).expect("a machine");
        let mut cuts = 0;
        for seed in 0..SEEDS {
            let run = record(&ir, &machine, 0x9e7e_0000 + seed, STEPS, Some(UNKNOWN));
            let answers = Answers::of(&run.initial);
            let first = Config::initial(&answers).expect("the first entry");
            assert_eq!(module_seen(&first), seen(&ir, &run.first), "{}: the first entry", $name);
            assert_eq!(answers.asked(), run.initial, "{}: the questions of the first entry", $name);
            // The module's configuration after each step of the record.
            let mut configs = vec![first.config];
            for (j, logged) in run.log.iter().enumerate() {
                let answers = Answers::of(&logged.asked);
                let result = configs[j]
                    .step_named(&logged.event, &answers)
                    .unwrap_or_else(|e| panic!("{}: step {j}: {e:?}", $name));
                assert_eq!(module_seen(&result), seen(&ir, &run.results[j]), "{}: step {j}", $name);
                assert_eq!(answers.asked(), logged.asked, "{}: the questions of step {j}", $name);
                configs.push(result.config);
            }
            let last = run.configuration(run.log.len());
            for k in 0..=run.log.len() {
                // The interpreter's snapshot read by the module.
                let json = serde_json::to_string(
                    &machine.snapshot(run.configuration(k)).expect("a snapshot"),
                )
                .expect("serializes");
                let read: $($m)::+::Snapshot = serde_json::from_str(&json)
                    .unwrap_or_else(|e| panic!("the module reads {json}: {e}"));
                let restored = Config::restore(&read).expect("the module restores");
                assert_eq!(restored, configs[k], "{}: the module restores {json}", $name);
                let end = finish(&ir, &run, k, restored, "restored from the interpreter");
                assert_eq!(end, configs[run.log.len()], "{}: the module's end", $name);

                // The module's snapshot read by a fresh interpreter.
                let json = serde_json::to_string(&configs[k].snapshot()).expect("serializes");
                let theirs: Snapshot = serde_json::from_str(&json)
                    .unwrap_or_else(|e| panic!("the interpreter reads {json}: {e}"));
                let fresh = Machine::try_new(&ir).expect("a fresh machine");
                let mut configuration = fresh.restore(&theirs).expect("the interpreter restores");
                assert_eq!(&configuration, run.configuration(k), "{}: {json}", $name);
                for (j, logged) in run.log.iter().enumerate().skip(k) {
                    let guards = Recorder::recorded(&logged.asked);
                    let result = fresh
                        .step(&configuration, &Event::new(logged.event.as_str()), &Env::new(&guards))
                        .unwrap_or_else(|e| panic!("{}: step {j} from the module's cut at {k}: {e}", $name));
                    assert_eq!(result, run.results[j], "{}: step {j} from the module's cut at {k}", $name);
                    configuration = result.configuration;
                }
                assert_eq!(&configuration, last, "{}: the interpreter's end", $name);
                cuts += 1;
            }
        }
        cuts
    }};
    ($($m:ident)::+, $name:expr) => {
        resumes!($($m)::+, (Guards), $name)
    };
}

#[test]
fn a_generated_module_and_the_interpreter_resume_each_others_snapshot_at_every_step() {
    let parallel = resumes!(serde_parallel_checks, "parallel_checks");
    let history = resumes!(serde_history_modes, "history_modes");
    println!("cuts: {parallel} of parallel_checks, {history} of history_modes");
    let floor = usize::try_from(SEEDS).expect("fits") * 2;
    assert!(
        parallel >= floor && history >= floor,
        "{parallel} {history}"
    );
}

#[test]
fn a_shared_mode_module_and_the_interpreter_resume_each_others_snapshot_at_every_step() {
    let history = resumes!(
        shared_serde::history_modes,
        (Guards<shared_serde::history_modes::Chart>),
        "history_modes"
    );
    println!("cuts of the shared module: {history}");
    assert!(
        history >= usize::try_from(SEEDS).expect("fits") * 2,
        "{history}"
    );
}
