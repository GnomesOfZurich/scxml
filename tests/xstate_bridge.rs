//! The XState bridge on charts and machines drawn at random
//! (`common/chart_gen.rs`, `common/near_machine.rs`): the readers agree with
//! each other, a refusal names a place of the input, and what the writer
//! writes reads back as a chart that runs alike.
//!
//! The case count comes from `PROPTEST_CASES` (256 when unset).

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "common/near_machine.rs"]
mod near_machine;

use near_machine::{arb_machine, arb_near_machine};
use proptest::prelude::*;
use proptest::sample::Index;
use scxml::interpret::{Env, Event, Machine, StepError, StepResult, guards_by_text};
use scxml::model::{ActionKind, State, Statechart};
use scxml::sanitize::InputLimits;
use scxml::xstate::{
    parse_xstate_untrusted, parse_xstate_value_with_warnings, parse_xstate_with_warnings,
    to_xstate_value,
};
use scxml::{ResolvedChart, ScxmlError, Warning, parse_xstate, resolve, to_xstate, validate_all};
use serde_json::Value;

/// Three times in four, by the text and the seed.
fn answers(seed: u64, text: &str) -> bool {
    let mix = |h: u64, b: u8| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    let hash = text.trim().bytes().fold(seed, mix);
    !hash.wrapping_mul(31).rotate_left(17).is_multiple_of(4)
}

/// What a step leaves active, records and runs.
fn seen(ir: &ResolvedChart, step: &Result<StepResult, StepError>) -> Vec<String> {
    let step = match step {
        Ok(step) => step,
        Err(_) => return vec!["refused".into()],
    };
    let sorted = |ids: Vec<String>| {
        let mut ids = ids;
        ids.sort();
        ids
    };
    let active = step.configuration.active.iter().map(|s| s.to_string());
    let history = step.configuration.history.iter().map(|(id, states)| {
        let states = states.iter().map(|s| s.to_string()).collect();
        format!("{id}: {:?}", sorted(states))
    });
    let mut out = vec![
        format!("{:?}", step.outcome),
        format!("{:?}", sorted(active.collect())),
        format!("{:?}", sorted(history.collect())),
    ];
    out.extend(step.actions.iter().map(|a| {
        let action = &ir.actions[a.id.index()];
        format!("{:?} {} {action:?}", a.phase, a.state)
    }));
    out
}

/// Whether the two charts run alike on the events drawn from those they
/// name.
fn run_alike(
    one: &Statechart,
    other: &Statechart,
    seed: u64,
    picks: &[Index],
) -> Result<(), TestCaseError> {
    let (Ok(one_ir), Ok(other_ir)) = (resolve(one), resolve(other)) else {
        prop_assert_eq!(resolve(one).is_ok(), resolve(other).is_ok());
        return Ok(());
    };
    let guards = guards_by_text(|text| answers(seed, text), |_| true);
    let env = Env::new(&guards);
    let machine = |ir| Machine::<ResolvedChart>::try_new(ir).expect("a resolved chart runs");
    let (one_ir, other_ir) = (machine(one_ir), machine(other_ir));
    let mut events: Vec<String> = one
        .iter_all_states()
        .flat_map(|s| &s.transitions)
        .filter_map(|t| t.event.as_deref())
        .flat_map(str::split_ascii_whitespace)
        .map(|word| {
            word.trim_end_matches(".*")
                .trim_end_matches('.')
                .replace('*', "other")
        })
        .collect();
    events.extend(["go.on.on".to_string(), "unknown".to_string()]);
    let (mut a, mut b) = (one_ir.initial(&env), other_ir.initial(&env));
    let mut sent: Vec<&str> = Vec::new();
    prop_assert_eq!(
        seen(one_ir.ir(), &a),
        seen(other_ir.ir(), &b),
        "at the start"
    );
    for pick in picks {
        let (Ok(x), Ok(y)) = (&a, &b) else {
            return Ok(());
        };
        let event = pick.get(&events);
        sent.push(event);
        let event = Event::new(event.as_str());
        let next = (
            one_ir.step(&x.configuration, &event, &env),
            other_ir.step(&y.configuration, &event, &env),
        );
        (a, b) = next;
        prop_assert_eq!(
            seen(one_ir.ir(), &a),
            seen(other_ir.ir(), &b),
            "after {:?}",
            sent
        );
    }
    Ok(())
}

/// The one of a few flat names that stands for `event`.
fn flat(event: &str) -> String {
    format!("n{}", event.bytes().map(usize::from).sum::<usize>() % 6)
}

/// `chart` without what no machine holds (the attributes of its document,
/// the data of a state, a place of a transition among the children) and with
/// less of what the writer often refuses: each event but the completion of a
/// state under a flat name, no delay beside an event, and no initial that is
/// not a child.
fn exportable(mut chart: Statechart) -> Statechart {
    let plain = Statechart::new("x", Vec::new());
    chart.version = plain.version;
    chart.xmlns = plain.xmlns;
    chart.binding = plain.binding;
    chart.datamodel_language = None;
    chart.script = None;
    chart.datamodel.items.clear();
    chart.extensions.clear();
    let child = |of: &[State], id: &str| of.iter().any(|s| s.id == id);
    if chart.initial.len() > 1 || !chart.initial.iter().all(|id| child(&chart.states, id)) {
        chart.initial.clear();
    }
    let mut stack: Vec<_> = chart.states.iter_mut().collect();
    while let Some(state) = stack.pop() {
        state.datamodel.items.clear();
        state.donedata = Default::default();
        state.extensions.clear();
        if state.initial.len() > 1 || !state.initial.iter().all(|id| child(&state.children, id)) {
            state.initial.clear();
            state.initial_actions.clear();
        }
        for t in &mut state.transitions {
            t.children_before = 0;
            t.quorum = None;
            t.extensions.clear();
            if let Some(event) = &mut t.event {
                t.delay = None;
                let words = event.split_ascii_whitespace().map(|word| match word {
                    word if word.starts_with("done.state.") => word.to_string(),
                    word => flat(word),
                });
                *event = words.collect::<Vec<_>>().join(" ").into();
            }
        }
        let own = state.transitions.iter_mut().map(|t| &mut t.actions);
        let lists = [
            &mut state.on_entry,
            &mut state.on_exit,
            &mut state.initial_actions,
        ];
        for action in own.chain(lists).flatten() {
            if let ActionKind::Raise { event } = &mut action.kind {
                *event = flat(event).into();
            }
        }
        stack.extend(state.children.iter_mut());
    }
    chart
}

/// `chart` written reads back as a chart that is written alike and, `at`
/// the events drawn, runs alike; or is refused.
fn survives(chart: &Statechart, seed: u64, picks: &[Index]) -> Result<(), TestCaseError> {
    let (text, value) = (to_xstate(chart), to_xstate_value(chart));
    let text = match (text, value) {
        (Ok(text), Ok(value)) => {
            // serde_json reads no text as deep as the actions may nest.
            if let Ok(read) = serde_json::from_str::<Value>(&text) {
                prop_assert_eq!(read, value);
            }
            text
        }
        (text, value) => {
            prop_assert_eq!(text.err(), value.err());
            return Ok(());
        }
    };
    let back = parse_xstate_with_warnings(&text);
    let (back, warnings) = back.map_err(|e| TestCaseError::fail(format!("{e}: {text}")))?;
    prop_assert_eq!(warnings, Vec::new(), "{}", text);
    // The reader puts the keys of `on` in the order XState tries them; once
    // in that order, the chart is written and read back as it is.
    let again = to_xstate(&back).map_err(|e| TestCaseError::fail(format!("{e}: {text}")))?;
    prop_assert_eq!(
        parse_xstate(&again),
        Ok(back.clone()),
        "{} then {}",
        text,
        again
    );
    run_alike(chart, &back, seed, picks)
}

/// The object or value `error` or `warning` names is in `machine`.
fn is_a_place(
    machine: &Value,
    pointer: &str,
    what: &dyn std::fmt::Debug,
) -> Result<Value, TestCaseError> {
    let place = machine.pointer(pointer).cloned();
    place.ok_or_else(|| TestCaseError::fail(format!("no such place: {what:?}")))
}

fn names_a_place(machine: &Value, error: &ScxmlError) -> Result<(), TestCaseError> {
    match error {
        ScxmlError::UnexpectedKey { pointer, key } => {
            let object = is_a_place(machine, pointer, error)?;
            prop_assert!(object.get(key.as_str()).is_some(), "{error:?}");
        }
        ScxmlError::MissingKey { pointer, key } => {
            let object = is_a_place(machine, pointer, error)?;
            // An empty `initial` and a null are no value to XState, and an if
            // without a branch lacks the condition of its first one.
            let value = object.get(*key).unwrap_or(&Value::Null);
            prop_assert!(value.is_null() || value == "", "{error:?}");
            prop_assert!(
                object.is_object() || pointer.ends_with("/branches"),
                "{error:?}"
            );
        }
        ScxmlError::InvalidValue { pointer, .. } => drop(is_a_place(machine, pointer, error)?),
        ScxmlError::XStateMismatch { pointer, .. } => {
            let pointer = pointer.as_deref();
            prop_assert!(pointer.is_some(), "{error:?}");
            is_a_place(machine, pointer.unwrap_or_default(), error)?;
        }
        _ => {}
    }
    Ok(())
}

/// What holds of every text: the readers agree, and each refusal and each
/// warning names a place of it.
fn readers_agree(text: &str) -> Result<(), TestCaseError> {
    let lenient = parse_xstate_with_warnings(text);
    let strict = parse_xstate_untrusted(text, &InputLimits::default());
    prop_assert_eq!(parse_xstate(text), lenient.clone().map(|(chart, _)| chart));
    if let Ok(chart) = &strict {
        prop_assert_eq!(Ok((chart.clone(), Vec::new())), lenient.clone());
        for error in validate_all(chart) {
            let of_a_key = matches!(error, ScxmlError::UnsafeIdentifier { .. });
            prop_assert!(of_a_key, "{error:?}");
        }
    }
    let Ok(machine) = serde_json::from_str::<Value>(text) else {
        prop_assert!(lenient.is_err() && strict.is_err());
        return Ok(());
    };
    if let Err(error) = &strict {
        names_a_place(&machine, error)?;
    }
    match &lenient {
        Err(error) => names_a_place(&machine, error)?,
        Ok((_, warnings)) => {
            for warning in warnings {
                match warning {
                    Warning::DroppedKey { pointer, key } => {
                        let object = is_a_place(&machine, pointer, warning)?;
                        prop_assert!(object.get(key.as_str()).is_some(), "{warning:?}");
                    }
                    Warning::RedundantTarget { pointer, .. } => {
                        is_a_place(&machine, pointer, warning)?;
                    }
                    other => prop_assert!(false, "{other:?}"),
                }
            }
        }
    }
    // A value holds its keys in an order of its own: the text in that order
    // reads alike. A text that repeats a key is refused, where a value has
    // lost one of the two.
    if !matches!(lenient, Err(ScxmlError::XState(_))) {
        let sorted = machine.to_string();
        prop_assert_eq!(
            parse_xstate_with_warnings(&sorted),
            parse_xstate_value_with_warnings(machine)
        );
    }
    Ok(())
}

proptest! {
    #[test]
    fn a_chart_written_as_a_machine_reads_back_and_runs_alike(
        chart in chart_gen::arb_chart(),
        seed in any::<u64>(),
        picks in prop::collection::vec(any::<Index>(), 0..12),
    ) {
        survives(&exportable(chart), seed, &picks)?;
    }

    #[test]
    fn a_machine_read_and_written_reads_back_and_runs_alike(
        text in arb_machine(),
        seed in any::<u64>(),
        picks in prop::collection::vec(any::<Index>(), 0..12),
    ) {
        readers_agree(&text)?;
        if let Ok(chart) = parse_xstate(&text) {
            survives(&chart, seed, &picks)?;
        }
    }

    #[test]
    fn the_readers_agree_on_a_machine_that_is_nearly_sound(text in arb_near_machine()) {
        readers_agree(&text)?;
    }
}
