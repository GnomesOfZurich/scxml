//! The simulator as a thin client of the reference interpreter.

use std::collections::BTreeMap;

use compact_str::CompactString;

use crate::Depth;
use crate::error::{Cause, ScxmlError};
use crate::interpret::{
    Blocked, Configuration, Env, Event, GuardEvaluator, Machine, Outcome, TimerRequest,
};
use crate::model::Statechart;
use crate::resolve::{ResolveLimits, ResolvedChart, TransitionId, resolve_with};

/// Statechart simulator for testing, backed by the reference interpreter.
///
/// It holds one [`Machine`] for the chart, built once, and the guard
/// evaluator the caller gave it. Every [`send`](Simulator::send) is one
/// [`Machine::step`], which asks each guard and each quorum at most once.
/// To see each microstep, or the transitions available, drive
/// [`crate::interpret`] directly.
pub struct Simulator {
    /// The interpreter of the resolved chart, or the refusal of `resolve` or
    /// of the interpreter's check, returned unchanged by every call.
    machine: Result<Machine<ResolvedChart>, ScxmlError>,
    guards: Box<dyn GuardEvaluator + Send + Sync>,
    config: Configuration,
    history: Vec<(CompactString, String, CompactString)>, // (from, event, to)
    /// The refusal of the initial step, as [`ScxmlError::SimStep`].
    failure: Option<ScxmlError>,
}

impl Simulator {
    /// Create a simulator at the chart's initial configuration, the one
    /// [`Machine::initial`] gives: the chart's initial entry set entered as
    /// section 3.13 of the Recommendation builds it, each history state
    /// replaced by its default before the set is built, with eventless
    /// transitions settled, and with
    /// `guards` deciding guards and quorums.
    ///
    /// A chart that `resolve` refuses, or whose initial step the interpreter
    /// refuses, still builds a simulator: every [`send`](Self::send) then
    /// returns that refusal. [`try_new`](Self::try_new) returns it at once.
    /// The chart is resolved and checked under
    /// [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH);
    /// [`new_with`](Self::new_with) takes another depth limit.
    pub fn new(chart: &Statechart, guards: impl GuardEvaluator + Send + Sync + 'static) -> Self {
        Self::new_with(chart, Depth::DEFAULT, guards)
    }

    /// [`new`](Self::new) with `max_depth` in place of
    /// [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH): the chart is resolved
    /// with [`resolve_with`](crate::resolve_with) and its machine built with
    /// [`Machine::try_new_with`], both under
    /// `ResolveLimits::default().with_max_depth(max_depth)`, so a state
    /// deeper than `max_depth` is the refusal every call returns. At
    /// [`Depth::DEFAULT`] it is `new`.
    pub fn new_with(
        chart: &Statechart,
        max_depth: Depth,
        guards: impl GuardEvaluator + Send + Sync + 'static,
    ) -> Self {
        let limits = ResolveLimits::default().with_max_depth(max_depth);
        let machine = resolve_with(chart, &limits)
            .and_then(|ir| Machine::try_new_with(ir, &limits).map_err(ScxmlError::Ir));
        let mut sim = Self {
            machine,
            guards: Box::new(guards),
            config: Configuration {
                active: Vec::new(),
                history: BTreeMap::new(),
            },
            history: Vec::new(),
            failure: None,
        };
        sim.reset();
        sim
    }

    /// [`new`](Self::new), returning a refusal at once: the refusal of
    /// `resolve` unchanged, the interpreter's check as [`ScxmlError::Ir`],
    /// and a refused initial step as [`ScxmlError::SimStep`].
    /// [`try_new_with`](Self::try_new_with) takes another depth limit.
    pub fn try_new(
        chart: &Statechart,
        guards: impl GuardEvaluator + Send + Sync + 'static,
    ) -> Result<Self, ScxmlError> {
        Self::try_new_with(chart, Depth::DEFAULT, guards)
    }

    /// [`try_new`](Self::try_new) with `max_depth` in place of
    /// [`DEFAULT_MAX_DEPTH`](crate::DEFAULT_MAX_DEPTH), as
    /// [`new_with`](Self::new_with) applies it. At [`Depth::DEFAULT`] it is
    /// `try_new`.
    pub fn try_new_with(
        chart: &Statechart,
        max_depth: Depth,
        guards: impl GuardEvaluator + Send + Sync + 'static,
    ) -> Result<Self, ScxmlError> {
        let sim = Self::new_with(chart, max_depth, guards);
        if let Err(error) = &sim.machine {
            return Err(error.clone());
        }
        match sim.failure.clone() {
            Some(error) => Err(error),
            None => Ok(sim),
        }
    }

    /// The current state id: the first active state with no active child, in
    /// document order (the only one, unless the chart has parallel regions).
    pub fn state(&self) -> &str {
        match &self.machine {
            Ok(machine) => self.config.leaves(machine).next().unwrap_or(""),
            Err(_) => "",
        }
    }

    /// Every active state id, ancestors included, in document order.
    pub fn configuration(&self) -> &Configuration {
        &self.config
    }

    /// Whether a top-level final state is active.
    pub fn is_final(&self) -> bool {
        self.machine
            .as_ref()
            .is_ok_and(|machine| self.config.is_halted(machine))
    }

    /// Transition history: `(from_state, event, to_state)`, naming
    /// [`state`](Simulator::state) before and after each event that fired
    /// and each transition [`fire`](Simulator::fire) took.
    pub fn history(&self) -> &[(CompactString, String, CompactString)] {
        &self.history
    }

    /// Number of events that fired a transition, and of transitions fired,
    /// so far.
    pub fn step_count(&self) -> usize {
        self.history.len()
    }

    /// Send an event: one macrostep of the interpreter, which asks each guard
    /// and each quorum at most once.
    ///
    /// It returns the new current state, or the refusal: the chart's
    /// refusal or the initial step's, unchanged;
    /// [`SimFinal`](ScxmlError::SimFinal) for a halted machine; when the event
    /// enabled nothing, [`SimGuardBlocked`](ScxmlError::SimGuardBlocked) or
    /// [`SimQuorumBlocked`](ScxmlError::SimQuorumBlocked) when the last
    /// transition that matched it was blocked by its guard or its quorum, and
    /// [`SimNoTransition`](ScxmlError::SimNoTransition) when none matched; and
    /// [`SimStep`](ScxmlError::SimStep) holding the interpreter's error when
    /// it refused the step.
    pub fn send(&mut self, event: &str) -> Result<&str, ScxmlError> {
        let machine = match &self.machine {
            Ok(machine) => machine,
            Err(error) => return Err(error.clone()),
        };
        if let Some(error) = &self.failure {
            return Err(error.clone());
        }
        let env = Env::new(&*self.guards);
        let result = machine
            .step(&self.config, &Event::new(event), &env)
            .map_err(|e| ScxmlError::SimStep(Cause::new(e)))?;
        match result.outcome {
            Outcome::Halted => Err(ScxmlError::SimFinal {
                state: self.state().to_string(),
            }),
            Outcome::NoTransition => {
                let state = self.state().to_string();
                let event = event.to_string();
                Err(match result.blocked.last() {
                    Some(Blocked::Guard { guard, .. }) => ScxmlError::SimGuardBlocked {
                        state,
                        event,
                        guard: machine.ir().guard(*guard).unwrap_or_default().to_string(),
                    },
                    Some(Blocked::Quorum { required, .. }) => ScxmlError::SimQuorumBlocked {
                        state,
                        event,
                        quorum: *required,
                    },
                    None => ScxmlError::SimNoTransition { state, event },
                })
            }
            Outcome::Taken => {
                let from = CompactString::from(self.state());
                self.config = result.configuration;
                let to = CompactString::from(self.state());
                self.history.push((from, event.to_string(), to));
                Ok(self.state())
            }
        }
    }

    /// The timers of the current configuration: a
    /// [`Start`](TimerRequest::Start) for every delayed transition of every
    /// active state, in document order of the states and, for each, in the
    /// order its transitions are written. Each names the transition that
    /// [`fire`](Self::fire) takes when its timer runs out; the simulator
    /// keeps no clock. Empty when the chart or its initial step was refused.
    pub fn pending_timers(&self) -> Vec<TimerRequest> {
        let Ok(machine) = &self.machine else {
            return Vec::new();
        };
        let ir = machine.ir();
        let index = machine.index();
        let mut out = Vec::new();
        for id in &self.config.active {
            let Some(state) = index.state_id(id) else {
                continue;
            };
            let Some(resolved) = ir.state(state) else {
                continue;
            };
            for &transition in &resolved.transitions {
                if let Some(delay) = ir.transition(transition).and_then(|row| row.delay) {
                    out.push(TimerRequest::Start {
                        state,
                        transition,
                        delay,
                    });
                }
            }
        }
        out
    }

    /// Fire one transition by its id, as the caller does when the timer of
    /// a delayed transition runs out: one [`Machine::fire`], which takes the
    /// transition alone, then settles.
    ///
    /// It returns the new current state, or the refusal: the chart's
    /// refusal or the initial step's, unchanged;
    /// [`SimFinal`](ScxmlError::SimFinal) for a halted machine; and
    /// [`SimStep`](ScxmlError::SimStep) holding the interpreter's error when
    /// it refused, such as [`StepError::NotActive`] for a transition whose
    /// state has left. The history records the transition's event
    /// descriptors, separated by a space, empty for an eventless one.
    ///
    /// [`StepError::NotActive`]: crate::interpret::StepError::NotActive
    pub fn fire(&mut self, transition: TransitionId) -> Result<&str, ScxmlError> {
        let machine = match &self.machine {
            Ok(machine) => machine,
            Err(error) => return Err(error.clone()),
        };
        if let Some(error) = &self.failure {
            return Err(error.clone());
        }
        let env = Env::new(&*self.guards);
        let result = machine
            .fire(&self.config, transition, &env)
            .map_err(|e| ScxmlError::SimStep(Cause::new(e)))?;
        if result.outcome == Outcome::Halted {
            return Err(ScxmlError::SimFinal {
                state: self.state().to_string(),
            });
        }
        let event = machine
            .ir()
            .transition(transition)
            .map_or_else(String::new, |row| {
                row.descriptors
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(" ")
            });
        let from = CompactString::from(self.state());
        self.config = result.configuration;
        let to = CompactString::from(self.state());
        self.history.push((from, event, to));
        Ok(self.state())
    }

    /// Reset the simulator to the initial configuration and clear the
    /// history.
    pub fn reset(&mut self) {
        self.history.clear();
        self.failure = None;
        self.config = Configuration {
            active: Vec::new(),
            history: BTreeMap::new(),
        };
        let Ok(machine) = &self.machine else {
            return;
        };
        let env = Env::new(&*self.guards);
        match machine.initial(&env) {
            Ok(result) => self.config = result.configuration,
            Err(e) => self.failure = Some(ScxmlError::SimStep(Cause::new(e))),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::Simulator;
    use crate::interpret::{MACHINES_BUILT, guards_by_text};
    use crate::model::{State, Statechart, Transition};

    /// Two states that send each other `go` under the guard `ready`.
    fn ring() -> Statechart {
        let mut a = State::atomic("a");
        a.transitions
            .push(Transition::new("go", "b").with_guard("ready"));
        let mut b = State::atomic("b");
        b.transitions
            .push(Transition::new("go", "a").with_guard("ready"));
        Statechart::new("a", vec![a, b])
    }

    #[test]
    fn one_machine_serves_ten_sends() {
        MACHINES_BUILT.with(|c| c.set(0));
        let mut sim = Simulator::new(&ring(), guards_by_text(|_| true, |_| true));
        for _ in 0..10 {
            sim.send("go").expect("go fires");
        }
        assert_eq!(MACHINES_BUILT.with(std::cell::Cell::get), 1);
    }

    #[test]
    fn each_guard_is_asked_once_per_send() {
        let asked = Arc::new(AtomicUsize::new(0));
        let counter = Arc::clone(&asked);
        let guards = guards_by_text(
            move |_| {
                counter.fetch_add(1, Ordering::SeqCst);
                true
            },
            |_| true,
        );
        let mut sim = Simulator::new(&ring(), guards);
        for sent in 1..=3 {
            sim.send("go").expect("go fires");
            assert_eq!(asked.load(Ordering::SeqCst), sent);
        }
    }
}
