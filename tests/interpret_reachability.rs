//! The exact reachability analysis of the interpreter over a machine, compared
//! with an explorer of the chart's configurations.
#![cfg(feature = "interpret")]

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "reachability/explorer.rs"]
pub mod explorer;

use std::collections::BTreeSet;

use proptest::strategy::{Strategy, ValueTree};
use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
use scxml::interpret::{
    Configuration, Env, Event, Machine, Micro, ReachLimits, StepError, guards_by_text, reachable,
};
use scxml::model::StateKind;
use scxml::{
    ResolvedChart, ScxmlError, Statechart, TransitionId, parse_xml, resolve, validate_all,
};

/// The pair limit both searches share, as the reachability tests use.
const LIMIT: usize = 20_000;

fn doc(body: &str, initial: &str) -> Statechart {
    parse_xml(&format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    ))
    .expect("the chart parses")
}

/// The ids of the states `reachable` lists, and whether its search was
/// complete.
fn listed(ir: &ResolvedChart) -> (BTreeSet<String>, bool) {
    let machine = Machine::try_new(ir).expect("the chart passes the check");
    let found = reachable(&machine, &ReachLimits::default().with_max_pairs(LIMIT));
    let states = found
        .states
        .iter()
        .map(|s| ir.state(*s).expect("a state").id.to_string())
        .collect();
    (states, found.complete)
}

/// The first `n` charts of the generator on a fixed seed.
fn generated(n: usize) -> Vec<Statechart> {
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let strategy = chart_gen::arb_chart();
    (0..n)
        .map(|_| {
            strategy
                .new_tree(&mut runner)
                .expect("the generator draws a chart")
                .current()
        })
        .collect()
}

/// Whether every history state of `chart` writes a transition: on one that
/// writes none the explorer enters nothing, where `resolve` takes the
/// parent's default entry.
fn every_history_writes_a_transition(chart: &Statechart) -> bool {
    chart
        .iter_all_states()
        .all(|s| !matches!(s.kind, StateKind::History(_)) || !s.transitions.is_empty())
}

#[test]
fn the_reachable_states_are_the_explorers_on_generated_charts() {
    let mut checked = 0;
    let mut equal = 0;
    for (case, mut chart) in generated(300).into_iter().enumerate() {
        if !every_history_writes_a_transition(&chart) {
            continue;
        }
        let Ok(ir) = resolve(&chart) else { continue };
        checked += 1;
        // The explorer reads the chart's `initial` as written; with none, the
        // chart starts in its first state, which `resolve` writes down.
        if chart.initial.is_empty() {
            chart.initial = ir
                .initial
                .iter()
                .map(|s| ir.state(*s).expect("a state").id.clone())
                .collect();
        }
        let Some(theirs) = explorer::Chart::new(&chart).entered(LIMIT) else {
            continue;
        };
        let (mine, complete) = listed(&ir);
        if !complete {
            continue;
        }
        assert_eq!(mine, theirs, "generated chart {case}");
        equal += 1;
    }
    eprintln!("{equal} of {checked} charts compared");
    assert!(checked >= 100, "{checked} charts checked");
    assert!(
        10 * equal >= 9 * checked,
        "{equal} of {checked} charts compared"
    );
}

#[test]
fn the_reachable_states_are_the_explorers_on_the_history_domain_charts() {
    let mut compared = 0;
    for file in [
        "deep_history_default_from_inside_a_region.scxml",
        "deep_history_default_in_a_sibling_region.scxml",
        "deep_restore_widens_domain.scxml",
        "deep_restore_of_parallel_fills_sibling_region.scxml",
        "shallow_history_with_a_deep_default.scxml",
    ] {
        let path = format!(
            "{}/tests/reachability/charts/{file}",
            env!("CARGO_MANIFEST_DIR")
        );
        let chart = parse_xml(&std::fs::read_to_string(path).expect("chart readable"))
            .expect("the chart parses");
        let ir = match resolve(&chart) {
            Ok(ir) => ir,
            // A shallow history state whose default names a state below one
            // of its siblings is refused by `resolve`: no machine runs it.
            Err(ScxmlError::HistoryTargetOutsideParent { .. })
                if file == "shallow_history_with_a_deep_default.scxml" =>
            {
                continue;
            }
            Err(e) => panic!("{file}: {e}"),
        };
        compared += 1;
        let theirs = explorer::Chart::new(&chart)
            .entered(LIMIT)
            .expect("the explorer finishes");
        let (mine, complete) = listed(&ir);
        assert!(complete, "{file}");
        assert_eq!(mine, theirs, "{file}");
    }
    assert_eq!(compared, 4);
}

/// An FNV-1a hash of the parts, for the answers of a run.
fn hash(parts: &[&[u8]]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for part in parts {
        for &b in part.iter().chain(&[0xff]) {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
    }
    h
}

/// The configuration a macrostep that starts with `first` ends in, through
/// `resume` with nothing raised by the caller; `None` on a refusal.
fn settled(
    machine: &Machine<&ResolvedChart>,
    first: Result<Micro, StepError>,
    env: &Env<'_>,
) -> Option<Configuration> {
    let mut micro = first.ok()?;
    loop {
        let here = micro.configuration().clone();
        match machine.resume(micro, &[], env) {
            Ok(Some(next)) => micro = next,
            Ok(None) => return Some(here),
            Err(_) => return None,
        }
    }
}

#[test]
fn every_state_a_run_enters_is_reachable() {
    let mut runs = 0;
    let mut configurations = 0;
    for (case, chart) in generated(200).into_iter().enumerate() {
        let Ok(ir) = resolve(&chart) else { continue };
        let machine = Machine::try_new(&ir).expect("the chart passes the check");
        let found = reachable(&machine, &ReachLimits::default().with_max_pairs(LIMIT));
        if !found.complete {
            continue;
        }
        let listed: BTreeSet<&str> = found
            .states
            .iter()
            .map(|s| ir.state(*s).expect("a state").id.as_str())
            .collect();
        let seed = case.to_le_bytes();
        let names: Vec<&str> = ir.events.iter().map(|e| e.as_str()).collect();
        let rows = ir.transitions.len();
        for run in 0u64..4 {
            let salt = run.to_le_bytes();
            let mut step = 0u64;
            let answer = move |text: &str, step: u64| {
                !hash(&[&seed, &salt, &step.to_le_bytes(), text.as_bytes()]).is_multiple_of(4)
            };
            let guards = |step: u64| {
                guards_by_text(
                    move |t: &str| answer(t, step),
                    move |_| answer("quorum", step),
                )
            };
            let first_guards = guards(0);
            let Some(mut cfg) = settled(
                &machine,
                machine.begin_initial(&Env::new(&first_guards)),
                &Env::new(&first_guards),
            ) else {
                continue;
            };
            runs += 1;
            for _ in 0..30 {
                for id in &cfg.active {
                    assert!(listed.contains(id.as_str()), "chart {case}: `{id}` entered");
                }
                configurations += 1;
                step += 1;
                let pick = hash(&[&seed, &salt, &step.to_le_bytes(), b"pick"]);
                let g = guards(step);
                let env = Env::new(&g);
                let next = if pick.is_multiple_of(3) && rows > 0 {
                    let transition = TransitionId::new(
                        u32::try_from(pick / 3 % rows as u64).expect("a position"),
                    );
                    match machine.fire(&cfg, transition, &env) {
                        Ok(result) => Some(result.configuration),
                        Err(StepError::NeedsContent { .. }) => None,
                        Err(_) => Some(cfg.clone()),
                    }
                } else if names.is_empty() {
                    None
                } else {
                    let name = names[usize::try_from(pick / 3 % names.len() as u64).unwrap_or(0)];
                    settled(&machine, machine.begin(&cfg, &Event::new(name), &env), &env)
                };
                match next {
                    Some(next) => cfg = next,
                    None => break,
                }
            }
        }
    }
    eprintln!("{runs} runs, {configurations} configurations");
    assert!(runs >= 100, "{runs} runs");
}

#[test]
fn a_state_an_eventless_guard_holds_back_is_reachable() {
    // A search that settles with every guard true takes `a` to `x` at once
    // and never sends `e` from `a`.
    let chart = doc(
        r#"<state id="a">
               <transition cond="c" target="x"/>
               <transition event="e" target="d"/>
           </state>
           <state id="x"/>
           <state id="d"/>"#,
        "a",
    );
    let (states, complete) = listed(&resolve(&chart).expect("resolves"));
    assert!(complete);
    assert!(states.contains("d"), "{states:?}");
    assert!(states.contains("x"), "{states:?}");
}

#[test]
fn a_state_reached_only_while_an_internal_event_waits_is_reachable() {
    // A search that settles with every guard false takes `go` at once and
    // never the eventless row to `x` while `go` waits.
    let chart = doc(
        r#"<state id="a">
               <onentry><raise event="go"/></onentry>
               <transition cond="c" target="x"/>
               <transition event="go" target="b"/>
           </state>
           <state id="x"/>
           <state id="b"/>"#,
        "a",
    );
    let (states, complete) = listed(&resolve(&chart).expect("resolves"));
    assert!(complete);
    assert!(states.contains("x"), "{states:?}");
    assert!(states.contains("b"), "{states:?}");
}

#[test]
fn a_default_child_no_run_enters_is_not_reachable() {
    let chart = doc(
        r#"<state id="s"><transition event="go" target="b"/></state>
           <state id="c" initial="a">
               <state id="a"/>
               <state id="b"/>
           </state>"#,
        "s",
    );
    let (states, complete) = listed(&resolve(&chart).expect("resolves"));
    assert!(complete);
    assert!(!states.contains("a"), "{states:?}");
    assert!(states.contains("b") && states.contains("c"), "{states:?}");
    assert!(
        !validate_all(&chart)
            .iter()
            .any(|e| matches!(e, ScxmlError::Unreachable(id) if id == "a")),
        "validate keeps its coarser closure"
    );
}

#[test]
fn validate_reports_no_state_the_search_reaches() {
    let mut compared = 0;
    for (case, chart) in generated(300).into_iter().enumerate() {
        let Ok(ir) = resolve(&chart) else { continue };
        let (states, complete) = listed(&ir);
        if !complete {
            continue;
        }
        for e in validate_all(&chart) {
            if let ScxmlError::Unreachable(id) = e {
                assert!(!states.contains(&id), "generated chart {case}: `{id}`");
            }
        }
        compared += 1;
    }
    assert!(compared >= 100, "{compared} charts compared");
}

#[test]
fn the_search_stops_at_its_limit_and_says_so() {
    let body: String = (0..10)
        .map(|i| {
            format!(
                r#"<state id="s{i}"><transition event="next" target="s{}"/></state>"#,
                i + 1
            )
        })
        .chain(std::iter::once(r#"<state id="s10"/>"#.to_owned()))
        .collect();
    let ir = resolve(&doc(&body, "s0")).expect("resolves");
    let machine = Machine::try_new(&ir).expect("admitted");
    let stopped = reachable(&machine, &ReachLimits::default().with_max_pairs(3));
    assert!(!stopped.complete);
    assert!(
        stopped.states.len() < ir.states.len(),
        "{:?}",
        stopped.states
    );
    let whole = reachable(&machine, &ReachLimits::default());
    assert!(whole.complete);
    assert_eq!(whole.states.len(), ir.states.len());
    assert_eq!(
        ReachLimits::default().max_pairs(),
        ReachLimits::DEFAULT_MAX_PAIRS
    );
}
