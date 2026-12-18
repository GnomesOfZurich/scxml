//! The chart, its resolved form and its index can be shared across threads,
//! so independent charts can be processed in parallel by the caller; with
//! `interpret`, so can a machine, its configurations, its environment and
//! what a step returns, so that a host can step a chart on another thread.

use scxml::{Extension, ResolvedChart, StateIndex, Statechart};

fn assert_send_sync<T: Send + Sync>() {}

#[test]
fn model_types_are_send_and_sync() {
    assert_send_sync::<Statechart>();
    assert_send_sync::<Extension>();
    assert_send_sync::<ResolvedChart>();
    assert_send_sync::<StateIndex<'static>>();
}

#[cfg(feature = "interpret")]
#[test]
fn the_interpreter_is_send_and_sync() {
    use scxml::interpret::{Configuration, Env, Machine, Snapshot, StepError, StepResult};

    assert_send_sync::<Configuration>();
    assert_send_sync::<Machine<ResolvedChart>>();
    assert_send_sync::<Machine<&'static ResolvedChart>>();
    assert_send_sync::<Env<'static>>();
    assert_send_sync::<StepResult>();
    assert_send_sync::<StepError>();
    assert_send_sync::<Snapshot>();
}
