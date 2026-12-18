//! Simulation on the interpreter: the configuration is a value the caller
//! keeps and passes back, so a step starts from the states the last one left
//! active.

use std::collections::BTreeMap;

use serde::Serialize;

use scxml::interpret::{
    ActionRef, Blocked, Configuration, Env, Event, GuardContext, GuardError, GuardEvaluator,
    Machine, Outcome, StepError, StepResult, TimerRequest, Verdict,
};
use scxml::{EventDescriptor, GuardId, IsoDuration, ResolvedChart, StateId, TransitionId};

use crate::Chart;
use crate::payloads::Failure;

/// What a simulation call did, in the one shape `start`, `step` and `fire`
/// return.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct StepPayload {
    /// `taken`, `no_transition` or `halted` as the interpreter reports it,
    /// or `refused` when it refused the call.
    pub outcome: &'static str,
    /// What the interpreter refused, with `outcome` `refused`; `None`
    /// otherwise.
    pub error: Option<Failure>,
    /// The configuration after the call; the one passed in when the call
    /// was refused, and nothing active when `start` was.
    pub configuration: Configuration,
    /// The active states with no active child, in document order.
    pub leaves: Vec<String>,
    /// The transitions taken, in order, by their positions in the resolved
    /// chart.
    pub transitions: Vec<u32>,
    /// The actions to run, in order.
    pub actions: Vec<ActionRef>,
    /// The timers the call starts and cancels, in order.
    pub timers: Vec<TimerPayload>,
}

/// A timer to start or cancel, for a delayed transition of a state the call
/// entered or exited. When a started timer runs out, the caller passes its
/// `transition` to `fire`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum TimerPayload {
    /// Start a timer for a delayed transition of a state the call entered.
    Start {
        /// The id of the state that defines the transition.
        state: String,
        /// The delayed transition, by its position in the resolved chart.
        transition: u32,
        /// The delay after the state's entry, as the chart writes it.
        delay: IsoDuration,
    },
    /// Cancel every timer of a state the call exited.
    Cancel {
        /// The id of the state.
        state: String,
    },
}

/// What `events` returns: a row per transition the active states would
/// try, or what the interpreter refused.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EventsPayload {
    /// What the interpreter refused; `None` when it listed the rows.
    pub error: Option<Failure>,
    /// The rows, empty when the call was refused.
    pub rows: Vec<EventRow>,
}

/// A transition an active state would try, with the events it takes and
/// whether it could fire now.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EventRow {
    /// The transition, by its position in the resolved chart.
    pub transition: u32,
    /// The id of the active atomic or final state that tries it.
    pub state: String,
    /// The id of the state that defines it: `state` or an ancestor.
    pub source: String,
    /// The event descriptors it takes, as the resolved chart stores them;
    /// empty for an eventless transition.
    pub descriptors: Vec<EventDescriptor>,
    /// The ids of its targets; empty for a targetless one.
    pub targets: Vec<String>,
    /// Its delay, as the chart writes it, for a delayed transition; `None`
    /// otherwise. A delayed row is taken by `fire` when its timer runs out;
    /// one with events is also taken by them.
    pub delay: Option<IsoDuration>,
    /// `holds`, `blocked` or `shadowed` (an earlier row of the state takes
    /// every event it takes).
    pub verdict: &'static str,
    /// What blocks it, with `verdict` `blocked`.
    pub blocked: Option<BlockedPayload>,
}

/// What blocks a row.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum BlockedPayload {
    /// Its guard answered false.
    Guard {
        /// The guard's text.
        guard: String,
    },
    /// Its quorum was not met.
    Quorum {
        /// The number of approvals it requires.
        required: u32,
    },
}

/// The answer to every quorum: one for all, or one per transition.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Quorum {
    /// Every quorum is met, or none is.
    All(bool),
    /// The quorum of each transition named is met when its value is true;
    /// a transition not named is not met.
    ByTransition(BTreeMap<u32, bool>),
}

/// The caller's answers to the guards and the quorums, as the interpreter
/// asks them.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Answers {
    /// Guard text to answer; a guard not named holds.
    guards: BTreeMap<String, bool>,
    /// The answer to every quorum.
    quorum: Quorum,
}

impl GuardEvaluator for Answers {
    fn holds(
        &self,
        _guard: GuardId,
        text: &str,
        _ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(self.guards.get(text).copied().unwrap_or(true))
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        _required: u32,
        _ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(match &self.quorum {
            Quorum::All(met) => *met,
            Quorum::ByTransition(map) => u32::try_from(transition.index())
                .ok()
                .and_then(|index| map.get(&index).copied())
                .unwrap_or(false),
        })
    }
}

impl Answers {
    /// The answers of a `guards` and a `quorum` argument, each given as JSON
    /// text, `None` when it was `undefined`.
    fn read(guards: Option<&str>, quorum: Option<&str>) -> Result<Self, Failure> {
        let quorum = match quorum.map(json) {
            None => return Err(Failure::missing("quorum")),
            Some(value) => match value? {
                serde_json::Value::Null => return Err(Failure::missing("quorum")),
                serde_json::Value::Bool(met) => Quorum::All(met),
                serde_json::Value::Object(map) => {
                    let mut answers = BTreeMap::new();
                    for (key, value) in map {
                        let index = key.parse::<u32>().map_err(|_| {
                            Failure::invalid(format!(
                                "quorum: '{key}' is not the position of a transition"
                            ))
                        })?;
                        let met = value.as_bool().ok_or_else(|| {
                            Failure::invalid(format!("quorum['{key}'] must be true or false"))
                        })?;
                        answers.insert(index, met);
                    }
                    Quorum::ByTransition(answers)
                }
                _ => {
                    return Err(Failure::invalid(
                        "quorum must be true, false, or a map from transition position to true or false",
                    ));
                }
            },
        };
        let mut answers = BTreeMap::new();
        match guards.map(json).transpose()? {
            None | Some(serde_json::Value::Null) => {}
            Some(serde_json::Value::Object(map)) => {
                for (text, value) in map {
                    let holds = value.as_bool().ok_or_else(|| {
                        Failure::invalid(format!("guards['{text}'] must be true or false"))
                    })?;
                    answers.insert(text, holds);
                }
            }
            Some(_) => {
                return Err(Failure::invalid(
                    "guards must be a map from guard text to true or false",
                ));
            }
        }
        Ok(Self {
            guards: answers,
            quorum,
        })
    }
}

/// The value of an argument given as JSON text.
fn json(text: &str) -> Result<serde_json::Value, Failure> {
    serde_json::from_str(text).map_err(|e| Failure::invalid(e.to_string()))
}

/// The configuration of a `configuration` argument given as JSON text, in
/// the form `schema/configuration.schema.json` describes.
fn configuration(text: &str) -> Result<Configuration, Failure> {
    serde_json::from_str(text).map_err(|e| Failure::invalid(format!("configuration: {e}")))
}

/// The id of the state at `id`, empty for a position the chart does not
/// hold.
fn state_id(ir: &ResolvedChart, id: StateId) -> String {
    ir.state(id).map(|s| s.id.to_string()).unwrap_or_default()
}

/// A position as the `u32` the declarations give it.
fn position(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

/// The payload of a call the interpreter answered.
fn taken(machine: &Machine<ResolvedChart>, result: StepResult) -> StepPayload {
    let ir = machine.ir();
    let outcome = match result.outcome {
        Outcome::Taken => "taken",
        Outcome::NoTransition => "no_transition",
        Outcome::Halted => "halted",
    };
    let timers = result
        .timers(ir)
        .into_iter()
        .map(|timer| match timer {
            TimerRequest::Start {
                state,
                transition,
                delay,
            } => TimerPayload::Start {
                state: state_id(ir, state),
                transition: position(transition.index()),
                delay,
            },
            TimerRequest::Cancel { state } => TimerPayload::Cancel {
                state: state_id(ir, state),
            },
        })
        .collect();
    let transitions = result
        .microsteps
        .iter()
        .flat_map(|micro| micro.transitions.iter().map(|t| position(t.index())))
        .collect();
    let leaves = result
        .configuration
        .leaves(machine)
        .map(str::to_owned)
        .collect();
    StepPayload {
        outcome,
        error: None,
        configuration: result.configuration,
        leaves,
        transitions,
        actions: result.actions,
        timers,
    }
}

/// The payload of a call the interpreter refused: `configuration` unchanged.
fn refused(
    machine: &Machine<ResolvedChart>,
    configuration: Configuration,
    error: StepError,
) -> StepPayload {
    let leaves = configuration.leaves(machine).map(str::to_owned).collect();
    StepPayload {
        outcome: "refused",
        error: Some(Failure::from(error)),
        configuration,
        leaves,
        transitions: Vec::new(),
        actions: Vec::new(),
        timers: Vec::new(),
    }
}

impl Chart {
    /// Enter the chart: the first configuration, with history substituted
    /// and eventless transitions taken, the entry actions in order, and the
    /// timers of the delayed transitions of the states entered.
    ///
    /// `guards` is JSON text of a map from guard text to a boolean (a guard
    /// not named holds), `None` for none; `quorum` is JSON text of a boolean
    /// for every quorum, or of a map from a transition's position to a
    /// boolean in which a transition not named is not met.
    ///
    /// # Errors
    ///
    /// A missing `quorum`, an argument of another form, or the refusal of
    /// `resolve`. What the interpreter refuses is returned, with `outcome`
    /// `refused`.
    pub fn start(
        &self,
        guards: Option<&str>,
        quorum: Option<&str>,
    ) -> Result<StepPayload, Failure> {
        let answers = Answers::read(guards, quorum)?;
        let machine = self.machine()?;
        let env = Env::new(&answers);
        Ok(match machine.initial(&env) {
            Ok(result) => taken(machine, result),
            Err(error) => refused(
                machine,
                Configuration {
                    active: Vec::new(),
                    history: BTreeMap::new(),
                },
                error,
            ),
        })
    }

    /// Take `event` in `configuration` (JSON text of a configuration, as a
    /// call returned it): one macrostep, from the states it holds.
    ///
    /// # Errors
    ///
    /// As [`start`](Self::start), and a `configuration` that does not read.
    /// A configuration the chart cannot hold is refused by the interpreter
    /// and returned.
    pub fn step(
        &self,
        configuration: &str,
        event: &str,
        guards: Option<&str>,
        quorum: Option<&str>,
    ) -> Result<StepPayload, Failure> {
        let answers = Answers::read(guards, quorum)?;
        let configuration = self::configuration(configuration)?;
        let machine = self.machine()?;
        let env = Env::new(&answers);
        Ok(
            match machine.step(&configuration, &Event::new(event), &env) {
                Ok(result) => taken(machine, result),
                Err(error) => refused(machine, configuration, error),
            },
        )
    }

    /// Fire the transition at position `transition` in `configuration`: one
    /// macrostep that takes it alone, with no event. It is how a delayed
    /// transition is taken when its timer runs out.
    ///
    /// # Errors
    ///
    /// As [`step`](Self::step).
    pub fn fire(
        &self,
        configuration: &str,
        transition: u32,
        guards: Option<&str>,
        quorum: Option<&str>,
    ) -> Result<StepPayload, Failure> {
        let answers = Answers::read(guards, quorum)?;
        let configuration = self::configuration(configuration)?;
        let machine = self.machine()?;
        let env = Env::new(&answers);
        Ok(
            match machine.fire(&configuration, TransitionId::new(transition), &env) {
                Ok(result) => taken(machine, result),
                Err(error) => refused(machine, configuration, error),
            },
        )
    }

    /// The transitions the active states of `configuration` would try, one
    /// row for each active atomic or final state that tries it, with the
    /// events each takes, its delay and what blocks it. A transition that an
    /// ancestor defines, such as one of a parallel state, has a row for each
    /// active leaf below it.
    ///
    /// # Errors
    ///
    /// As [`step`](Self::step).
    pub fn events(
        &self,
        configuration: &str,
        guards: Option<&str>,
        quorum: Option<&str>,
    ) -> Result<EventsPayload, Failure> {
        let answers = Answers::read(guards, quorum)?;
        let configuration = self::configuration(configuration)?;
        let machine = self.machine()?;
        let ir = machine.ir();
        let env = Env::new(&answers);
        Ok(match machine.available(&configuration, &env) {
            Ok(rows) => EventsPayload {
                error: None,
                rows: rows
                    .into_iter()
                    .map(|row| {
                        let (verdict, blocked) = match row.verdict {
                            Verdict::Holds => ("holds", None),
                            Verdict::Shadowed => ("shadowed", None),
                            Verdict::Blocked(Blocked::Guard { guard, .. }) => (
                                "blocked",
                                Some(BlockedPayload::Guard {
                                    guard: ir.guard(guard).unwrap_or_default().to_owned(),
                                }),
                            ),
                            Verdict::Blocked(Blocked::Quorum { required, .. }) => {
                                ("blocked", Some(BlockedPayload::Quorum { required }))
                            }
                        };
                        EventRow {
                            transition: position(row.candidate.transition.index()),
                            state: state_id(ir, row.candidate.state),
                            source: state_id(ir, row.candidate.source),
                            descriptors: row.descriptors.to_vec(),
                            targets: row.targets.iter().map(|&t| state_id(ir, t)).collect(),
                            delay: ir
                                .transition(row.candidate.transition)
                                .and_then(|transition| transition.delay),
                            verdict,
                            blocked,
                        }
                    })
                    .collect(),
            },
            Err(error) => EventsPayload {
                error: Some(Failure::from(error)),
                rows: Vec::new(),
            },
        })
    }
}
