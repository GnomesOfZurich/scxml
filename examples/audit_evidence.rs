//! Records, for each step, the guard and quorum verdicts the step relied
//! on, from what the crate already hands a host: its `GuardEvaluator` sees
//! every guard the interpreter asks, with the transition in the context,
//! and each `Microstep` of the result names the transitions taken.
//!
//! ```bash
//! cargo run --example audit_evidence --features interpret
//! ```

use std::collections::BTreeSet;
use std::sync::Mutex;

use scxml::interpret::{Env, Event, GuardContext, GuardError, GuardEvaluator, Machine, StepResult};
use scxml::{GuardId, ResolvedChart, TransitionId, parse_xml, resolve};

const CHART: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml"
       version="1.0" initial="draft">
    <state id="draft">
        <transition event="submit" cond="complete" target="review"/>
        <transition event="submit" target="rejected"/>
    </state>
    <state id="review">
        <transition event="approve" cond="limits.ok" target="approved" gnomes:quorum="2"/>
        <transition event="approve" target="escalated"/>
    </state>
    <final id="approved"/>
    <final id="escalated"/>
    <final id="rejected"/>
</scxml>
"#;

/// One answer the evaluator gave.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Verdict {
    Guard {
        transition: TransitionId,
        guard: String,
        held: bool,
    },
    Quorum {
        transition: TransitionId,
        required: u32,
        met: bool,
    },
}

impl Verdict {
    fn transition(&self) -> TransitionId {
        match self {
            Self::Guard { transition, .. } | Self::Quorum { transition, .. } => *transition,
        }
    }

    /// Whether the guard held or the quorum was met.
    fn passed(&self) -> bool {
        match self {
            Self::Guard { held, .. } => *held,
            Self::Quorum { met, .. } => *met,
        }
    }
}

/// The host's evaluator: it answers from its own data and writes down each
/// answer. The interpreter asks through a shared reference, so the record
/// sits behind a lock.
struct Recorder {
    true_guards: BTreeSet<&'static str>,
    approvals: u32,
    asked: Mutex<Vec<Verdict>>,
}

impl Recorder {
    fn new(true_guards: &[&'static str], approvals: u32) -> Self {
        Self {
            true_guards: true_guards.iter().copied().collect(),
            approvals,
            asked: Mutex::new(Vec::new()),
        }
    }

    fn record(&self, verdict: Verdict) -> Result<(), GuardError> {
        self.asked
            .lock()
            .map_err(|_| GuardError::new("the record is poisoned"))?
            .push(verdict);
        Ok(())
    }

    /// The verdicts that held or were met of the transitions `result` took:
    /// the evidence of the step. A verdict for a transition the step did not
    /// take, a guard that was false or a row the selection passed over, is
    /// left out, and so is a false verdict of a taken transition, which a
    /// guard that reads the configuration gives in a microstep before the
    /// one that takes it.
    fn evidence(&self, result: &StepResult) -> Vec<Verdict> {
        let taken: BTreeSet<TransitionId> = result
            .microsteps
            .iter()
            .flat_map(|m| m.transitions.iter().copied())
            .collect();
        let asked = self.asked.lock().map(|a| a.clone()).unwrap_or_default();
        let mut kept: Vec<Verdict> = asked
            .into_iter()
            .filter(|v| v.passed() && taken.contains(&v.transition()))
            .collect();
        kept.sort();
        kept.dedup();
        kept
    }
}

impl GuardEvaluator for Recorder {
    fn holds(&self, _: GuardId, text: &str, ctx: &GuardContext<'_>) -> Result<bool, GuardError> {
        let held = self.true_guards.contains(text);
        self.record(Verdict::Guard {
            transition: ctx.transition,
            guard: text.to_string(),
            held,
        })?;
        Ok(held)
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        required: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        let met = self.approvals >= required;
        self.record(Verdict::Quorum {
            transition,
            required,
            met,
        })?;
        Ok(met)
    }
}

/// What a step relied on, read from the chart: the guard and the quorum of
/// every transition it took. The evidence must hold each, as held.
fn relied_on(ir: &ResolvedChart, result: &StepResult) -> Vec<Verdict> {
    let mut relied = Vec::new();
    for micro in &result.microsteps {
        for &transition in &micro.transitions {
            let Some(row) = ir.transition(transition) else {
                continue;
            };
            if let Some(guard) = row.guard_id.and_then(|g| ir.guard(g)) {
                relied.push(Verdict::Guard {
                    transition,
                    guard: guard.to_string(),
                    held: true,
                });
            }
            if let Some(required) = row.quorum {
                relied.push(Verdict::Quorum {
                    transition,
                    required,
                    met: true,
                });
            }
        }
    }
    relied.sort();
    relied.dedup();
    relied
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let ir = resolve(&parse_xml(CHART)?)?;
    let machine = Machine::try_new(&ir)?;
    let start = machine
        .initial(&Env::new(&Recorder::new(&[], 0)))?
        .configuration;

    for (guards, approvals, events) in [
        (&["complete", "limits.ok"][..], 2, ["submit", "approve"]),
        (&["complete"][..], 2, ["submit", "approve"]),
        (&["complete", "limits.ok"][..], 1, ["submit", "approve"]),
        (&[][..], 0, ["submit", "approve"]),
    ] {
        println!("guards {guards:?}, {approvals} approvals");
        let mut configuration = start.clone();
        for name in events {
            let recorder = Recorder::new(guards, approvals);
            let result = machine.step(&configuration, &Event::new(name), &Env::new(&recorder))?;
            let evidence = recorder.evidence(&result);
            if evidence != relied_on(&ir, &result) {
                return Err(
                    format!("the evidence of {name} is not what the step relied on").into(),
                );
            }
            println!("  {name} -> {:?}", result.configuration.active);
            for verdict in &evidence {
                println!("    {verdict:?}");
            }
            configuration = result.configuration;
        }
    }
    Ok(())
}
