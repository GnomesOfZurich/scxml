//! The engines over one resolved chart, shared by the targets that read
//! one: the check, the fingerprint, the structured graph, the code
//! generator, and the interpreter's `Machine::try_new`, its initial step and at most [`STEPS`]
//! steps on the chart's own events under the default limits, every guard
//! and quorum holding. Every result is dropped: a refusal is an answer, and
//! only a panic or a run past its bound is a crash.

use scxml::ResolvedChart;
use scxml::codegen::{CodegenOptions, generate};
use scxml::interpret::{Env, Event, Limits, Machine, guards_by_text};

/// The most steps run on one chart.
pub const STEPS: usize = 64;

/// Run every engine on `ir`.
pub fn run(ir: &ResolvedChart) {
    let _ = ir.check();
    let _ = ir.fingerprint();
    let _ = scxml::export::graph::state_graph(ir);
    let _ = generate(ir, &CodegenOptions::default());
    let Ok(machine) = Machine::try_new(ir) else {
        return;
    };
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards).with_limits(Limits::default());
    let Ok(start) = machine.initial(&env) else {
        return;
    };
    let mut configuration = start.configuration;
    for name in ir.events.iter().cycle().take(STEPS) {
        match machine.step(&configuration, &Event::new(name.clone()), &env) {
            Ok(next) => configuration = next.configuration,
            Err(_) => return,
        }
    }
}
