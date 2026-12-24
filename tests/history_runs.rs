//! Runs of charts full of history states, held to the promise of `validate`
//! about the lists that name them (`docs/appendix-d.md`).
//!
//! A list that names history states is legal only when every record they can
//! hold makes it so. The charts here (`common/history_gen.rs`) hold no list that
//! `validate` refuses, and they are walked: jumps from every state to every state inside it
//! leave records of many kinds behind, and each row left is taken from many of
//! them. None may enter a configuration that is not legal, but for a row that
//! names a history state of a parallel state above its source: its domain
//! depends on the record, a case the documentation leaves to the run.

use std::collections::BTreeMap;

#[path = "common/history_gen.rs"]
mod history_gen;

use compact_str::CompactString;
use history_gen::{Ids, arb_history_chart, each, is_history};
use proptest::prelude::*;
use proptest::sample::Index;
use proptest::strategy::ValueTree;
use scxml::interpret::{Env, Event, Machine, StepError, guards_by_text};
use scxml::model::{State, StateKind, Statechart, Transition};
use scxml::parse::sanitize::{InputLimits, check};
use scxml::{Limit, ScxmlError, resolve};

/// Whether `row` of the state `source` names a history state of a parallel
/// state above its source.
fn left_to_the_run(chart: &Statechart, source: &State, row: &Transition) -> bool {
    chart.iter_all_states().any(|p| {
        p.kind == StateKind::Parallel
            && p.iter_all().any(|s| s.id == source.id)
            && p.children
                .iter()
                .any(|h| is_history(h) && row.targets.contains(&h.id))
    })
}

/// Take from each state, by an event of its own, the rows judged, and the
/// jumps that lead from it to each state inside it, and from a top state to
/// every state. The sources, by event: those of the rows and of the jumps.
fn events(chart: &mut Statechart) -> [BTreeMap<String, CompactString>; 2] {
    let judged = chart.clone();
    let all = Ids::of(judged.iter_all_states()).other;
    let top: Vec<CompactString> = judged.states.iter().map(|s| s.id.clone()).collect();
    let mut rows = BTreeMap::new();
    let mut jumps = BTreeMap::new();
    let mut before = judged.iter_all_states();
    each(&mut chart.states, &mut |s| {
        let Some(source) = before.next().filter(|s| !is_history(s)) else {
            return;
        };
        s.transitions
            .retain(|row| !left_to_the_run(&judged, source, row));
        for row in &mut s.transitions {
            let event = format!("r{}", rows.len());
            row.event = Some(event.as_str().into());
            rows.insert(event, s.id.clone());
        }
        let inside = Ids::of(source.children.iter().flat_map(State::iter_all)).other;
        for to in if top.contains(&s.id) { &all } else { &inside } {
            let event = format!("j{}", jumps.len());
            s.transitions
                .push(Transition::new(event.as_str(), to.clone()));
            jumps.insert(event, s.id.clone());
        }
    });
    [rows, jumps]
}

/// The least `max_history_steps` under which `check` does not stop at it.
fn steps_needed(chart: &Statechart) -> usize {
    let stops = |most: usize| {
        let limits = InputLimits::default().with_max_history_steps(most);
        let refusal = check(chart, &limits);
        matches!(refusal, Err(ScxmlError::LimitExceeded { what, .. }) if what == Limit::HistorySteps)
    };
    let (mut least, mut most) = (0, InputLimits::default().max_history_steps() + 1);
    while least < most {
        let middle = least.midpoint(most);
        if stops(middle) {
            least = middle + 1;
        } else {
            most = middle;
        }
    }
    least
}

/// Every document of the examples and of the tests that holds a history
/// state, and charts drawn full of them, need less than a hundredth of the
/// default bound on the steps through history defaults.
#[test]
fn no_chart_at_hand_comes_near_the_bound_on_history_steps() {
    let far = InputLimits::default().max_history_steps() / 100;
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut folders = vec![root.join("examples"), root.join("tests")];
    let (mut read, mut most) = (0, (0, String::new()));
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(folder).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                folders.push(path);
                continue;
            }
            let text = std::fs::read_to_string(&path).unwrap_or_default();
            if let Ok(chart) = scxml::parse_xml(&text)
                && chart.iter_all_states().any(is_history)
            {
                read += 1;
                most = most.max((steps_needed(&chart), path.display().to_string()));
            }
        }
    }
    eprintln!("{read} documents with history states need at most {most:?} steps");
    assert!(read >= 25 && most.0 < far, "{read} documents, {most:?}");

    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let drawn = (0..500).map(|_| {
        let chart = arb_history_chart(4)
            .new_tree(&mut runner)
            .unwrap()
            .current();
        steps_needed(&chart)
    });
    let drawn = drawn.max().unwrap_or(0);
    eprintln!("500 drawn charts need at most {drawn} steps");
    assert!(drawn > 0 && drawn < far, "{drawn}");
}

proptest! {
    /// No row `validate` admits enters a configuration that is not legal,
    /// whatever the run recorded before.
    #[test]
    fn no_admitted_row_enters_an_illegal_configuration(
        chart in arb_history_chart(2),
        walk in prop::collection::vec((any::<Index>(), prop::bool::weighted(0.4)), 200),
    ) {
        let mut chart = chart;
        let [rows, jumps] = events(&mut chart);
        let ir = resolve(&chart);
        prop_assert!(ir.is_ok(), "{:?}", ir.err());
        let machine = Machine::try_new(ir.unwrap()).unwrap();
        let guards = guards_by_text(|_| true, |_| true);
        let env = Env::new(&guards);
        let mut now = machine.initial(&env).unwrap().configuration;
        for (at, row) in walk {
            let from = if row { &rows } else { &jumps };
            let open: Vec<&String> = from
                .iter()
                .filter(|(_, source)| now.is_active(source))
                .map(|(event, _)| event)
                .collect();
            if open.is_empty() {
                continue;
            }
            let event = *at.get(&open);
            match machine.step(&now, &Event::new(event.as_str()), &env) {
                Ok(step) => now = step.configuration,
                Err(e @ StepError::IllegalEntry { .. }) => {
                    let xml = scxml::export::xml::to_xml(&chart).unwrap_or_default();
                    prop_assert!(false, "{event} from {}: {e}\n{xml}", from[event]);
                }
                Err(e) => prop_assert!(false, "{event}: {e}"),
            }
        }
    }
}
