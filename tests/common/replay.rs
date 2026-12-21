//! A recorded run of the interpreter, for the replay tests: the events it
//! took and every guard and quorum answer it was given, written down by the
//! caller's evaluator, so that a run restored from a snapshot can be
//! finished from the record alone.

use std::sync::Mutex;

use scxml::interpret::{
    Configuration, Env, Event, GuardContext, GuardError, GuardEvaluator, Machine, StepResult,
};
use scxml::{GuardId, ResolvedChart, TransitionId};
use serde::{Deserialize, Serialize};

#[path = "script.rs"]
pub mod script;

/// Whether a guard or a quorum was asked.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Kind {
    /// The guard of the transition.
    Guard,
    /// The quorum of the transition.
    Quorum,
}

/// One question the interpreter asked, and the answer it got.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Asked {
    /// A guard or a quorum.
    pub kind: Kind,
    /// The transition's position in the transition table.
    pub transition: usize,
    /// The event the transition was selected for, `None` when eventless.
    pub event: Option<String>,
    /// The ids of the active states the transition was selected in.
    pub active: Vec<String>,
    /// The answer.
    pub answer: bool,
}

impl Asked {
    /// Whether `self` asks the same question as `other`.
    pub fn same_question(&self, other: &Self) -> bool {
        self.kind == other.kind
            && self.transition == other.transition
            && self.event == other.event
            && self.active == other.active
    }
}

/// One step of a recorded run: the event and the answers it was given.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Logged {
    /// The event's name.
    pub event: String,
    /// The questions the step asked, in the order it asked them.
    pub asked: Vec<Asked>,
}

/// Where an evaluator takes its answers from.
enum Source<'a> {
    /// The scripted answers of a seed and a step.
    Scripted { seed: u64, step: u64 },
    /// The answers a recorded step was given; a question it does not hold is
    /// refused.
    Recorded(&'a [Asked]),
}

/// The caller's evaluator: it answers from its source and writes down each
/// question with its answer. The interpreter asks through a shared
/// reference, so the record sits behind a lock.
pub struct Recorder<'a> {
    source: Source<'a>,
    asked: Mutex<Vec<Asked>>,
}

impl<'a> Recorder<'a> {
    /// An evaluator that answers as the script does for `seed` at `step`.
    pub fn scripted(seed: u64, step: u64) -> Self {
        Self {
            source: Source::Scripted { seed, step },
            asked: Mutex::new(Vec::new()),
        }
    }

    /// An evaluator that answers only what `log` holds.
    pub fn recorded(log: &'a [Asked]) -> Self {
        Self {
            source: Source::Recorded(log),
            asked: Mutex::new(Vec::new()),
        }
    }

    /// The questions asked so far, in order.
    pub fn asked(&self) -> Vec<Asked> {
        self.asked
            .lock()
            .expect("the record is not poisoned")
            .clone()
    }

    /// The answer to `question`, written down.
    fn answer(
        &self,
        mut question: Asked,
        scripted: impl Fn(u64, u64, Option<&str>, &[&str]) -> bool,
    ) -> Result<bool, GuardError> {
        question.answer = match self.source {
            Source::Scripted { seed, step } => {
                let active: Vec<&str> = question.active.iter().map(String::as_str).collect();
                scripted(seed, step, question.event.as_deref(), &active)
            }
            Source::Recorded(log) => log
                .iter()
                .find(|a| a.same_question(&question))
                .map(|a| a.answer)
                .ok_or_else(|| GuardError::new(format!("not in the record: {question:?}")))?,
        };
        let answer = question.answer;
        self.asked
            .lock()
            .map_err(|_| GuardError::new("the record is poisoned"))?
            .push(question);
        Ok(answer)
    }
}

/// The question a context asks of `transition`.
fn question(kind: Kind, transition: TransitionId, ctx: &GuardContext<'_>) -> Asked {
    Asked {
        kind,
        transition: transition.index(),
        event: ctx.event.map(|e| e.name.to_string()),
        active: ctx
            .configuration()
            .active
            .iter()
            .map(ToString::to_string)
            .collect(),
        answer: false,
    }
}

/// A position as the script's answers take it.
fn position(i: usize) -> u32 {
    u32::try_from(i).expect("a position fits in u32")
}

impl GuardEvaluator for Recorder<'_> {
    fn holds(&self, guard: GuardId, _: &str, ctx: &GuardContext<'_>) -> Result<bool, GuardError> {
        let at = position(guard.index());
        self.answer(
            question(Kind::Guard, ctx.transition, ctx),
            |seed, step, event, active| script::answer(seed, step, at, event, active),
        )
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        required: u32,
        ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        let at = position(transition.index());
        self.answer(
            question(Kind::Quorum, transition, ctx),
            |seed, step, event, active| script::quorum(seed, step, at, required, event, active),
        )
    }
}

/// A run of the interpreter from the chart's first configuration.
#[derive(Debug, Clone)]
pub struct Run {
    /// The questions the first entry asked.
    pub initial: Vec<Asked>,
    /// The result of the first entry.
    pub first: StepResult,
    /// Each step's event and answers.
    pub log: Vec<Logged>,
    /// Each step's result.
    pub results: Vec<StepResult>,
}

impl Run {
    /// The configuration after `k` steps: the first one at 0.
    pub fn configuration(&self, k: usize) -> &Configuration {
        match k.checked_sub(1) {
            None => &self.first.configuration,
            Some(at) => &self.results[at].configuration,
        }
    }
}

/// The run of `machine` for `seed`: up to `steps` events drawn from the
/// chart's own, with now and then `unknown`, a name the chart does not
/// know, when one is given, and the answers the script gives. A run that
/// halts takes one more event, which the halted configuration refuses to
/// take, and stops.
pub fn record(
    ir: &ResolvedChart,
    machine: &Machine<&ResolvedChart>,
    seed: u64,
    steps: usize,
    unknown: Option<&str>,
) -> Run {
    let first_guards = Recorder::scripted(seed, u64::MAX);
    let first = machine
        .initial(&Env::new(&first_guards))
        .expect("the first entry");
    let mut run = Run {
        initial: first_guards.asked(),
        first,
        log: Vec::new(),
        results: Vec::new(),
    };
    let mut rng = seed ^ 0x5eed_0000_0000_0000;
    for step in 0..steps {
        let configuration = run.configuration(step).clone();
        let halted = configuration.is_halted(machine);
        let pick = next(&mut rng);
        let event = match unknown {
            Some(name) if pick.is_multiple_of(11) => name.to_string(),
            _ if ir.events.is_empty() => unknown.unwrap_or("none").to_string(),
            _ => {
                let at = usize::try_from(pick >> 8).expect("fits") % ir.events.len();
                ir.events[at].to_string()
            }
        };
        let guards = Recorder::scripted(seed, u64::try_from(step).expect("fits"));
        let result = machine
            .step(
                &configuration,
                &Event::new(event.as_str()),
                &Env::new(&guards),
            )
            .expect("a step of the recorded run");
        run.log.push(Logged {
            event,
            asked: guards.asked(),
        });
        run.results.push(result);
        if halted {
            break;
        }
    }
    run
}

/// The next number of a splitmix64 sequence.
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
