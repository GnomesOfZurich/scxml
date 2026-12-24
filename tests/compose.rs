//! `compose`: charts drawn at random, placed side by side, make a valid chart
//! whose every region runs as its part does alone; and `flatten` lists what
//! such a chart holds.
//!
//! The case count comes from `PROPTEST_CASES` (256 when unset).

#[path = "common/chart_gen.rs"]
pub mod chart_gen;

use proptest::prelude::*;
use proptest::sample::Index;
use scxml::compose::compose;
use scxml::interpret::{Env, Event, Machine, StepResult, guards_by_text};
use scxml::model::{Action, ActionKind, State, Statechart, Transition};
use scxml::{ResolvedChart, flatten, resolve, validate};

/// Applies `change` to every state of `chart`.
fn each_state(chart: &mut Statechart, mut change: impl FnMut(&mut State)) {
    let mut stack: Vec<&mut State> = chart.states.iter_mut().collect();
    while let Some(state) = stack.pop() {
        change(state);
        stack.extend(state.children.iter_mut());
    }
}

/// `chart` without what `compose` refuses in two parts at once: a script, a
/// binding or language of its own, and ids that are global to a document.
fn composable(mut chart: Statechart) -> Statechart {
    chart.script = None;
    chart.binding = Default::default();
    chart.datamodel_language = None;
    chart.datamodel.items.clear();
    each_state(&mut chart, |state| {
        state.datamodel.items.clear();
        state.invokes.clear();
        let own = state.transitions.iter_mut().map(|t| &mut t.actions);
        for list in own.chain([
            &mut state.on_entry,
            &mut state.on_exit,
            &mut state.initial_actions,
        ]) {
            list.retain(|a| matches!(a.kind, ActionKind::Raise { .. } | ActionKind::Log { .. }));
        }
    });
    chart
}

/// `chart` with every event but the done events of its states named under
/// `name`, so that no other part raises or takes it.
fn with_own_events(mut chart: Statechart, name: &str) -> Statechart {
    each_state(&mut chart, |state| {
        for t in &mut state.transitions {
            let Some(event) = &t.event else { continue };
            let words = event.split_ascii_whitespace().map(|word| {
                if word.starts_with("done.state.") && word != "done.state.*" {
                    word.to_string()
                } else {
                    format!("{name}.{word}")
                }
            });
            t.event = Some(words.collect::<Vec<_>>().join(" ").into());
        }
        let own = state.transitions.iter_mut().map(|t| &mut t.actions);
        let lists = [
            &mut state.on_entry,
            &mut state.on_exit,
            &mut state.initial_actions,
        ];
        for action in own.chain(lists).flatten() {
            if let Action {
                kind: ActionKind::Raise { event },
            } = action
            {
                *event = format!("{name}.{event}").into();
            }
        }
    });
    chart
}

/// Three times in four, by the text and the seed.
fn answers(seed: u64, text: &str) -> bool {
    let mix = |h: u64, b: u8| (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
    !text
        .bytes()
        .fold(seed, mix)
        .wrapping_mul(31)
        .rotate_left(17)
        .is_multiple_of(4)
}

/// What a step leaves active, records as history and runs, of the states
/// whose id starts with `prefix`, in order and without the prefix.
fn seen(step: &StepResult, prefix: &str) -> [Vec<String>; 3] {
    let own = |id: &str| id.strip_prefix(prefix).map(str::to_string);
    let mut active: Vec<_> = step
        .configuration
        .active
        .iter()
        .filter_map(|s| own(s))
        .collect();
    active.sort();
    let mut history = Vec::new();
    for (id, states) in &step.configuration.history {
        let mut states: Vec<_> = states.iter().filter_map(|s| own(s)).collect();
        states.sort();
        history.extend(own(id).map(|id| format!("{id}: {states:?}")));
    }
    history.sort();
    let actions = step.actions.iter();
    let actions = actions.filter_map(|a| own(&a.state).map(|id| format!("{:?} {id}", a.phase)));
    [active, history, actions.collect()]
}

/// The events the rows of `chart` name.
fn events_of(chart: &Statechart) -> Vec<String> {
    let rows = chart.iter_all_states().flat_map(|s| &s.transitions);
    let words = rows
        .filter_map(|t| t.event.as_deref())
        .flat_map(str::split_whitespace);
    words
        .map(|word| {
            word.trim_end_matches(".*")
                .trim_end_matches('.')
                .to_string()
        })
        .filter(|word| !word.starts_with("done.state."))
        .collect()
}

proptest! {
    /// Valid parts make a valid chart with each state and row once, which
    /// `flatten` lists with its region as the parent of a part's top states.
    #[test]
    fn valid_parts_make_a_valid_chart(
        left in chart_gen::arb_chart(),
        right in chart_gen::arb_chart(),
    ) {
        let (left, right) = (composable(left), composable(right));
        prop_assume!(validate(&left).is_ok() && validate(&right).is_ok());
        let both = compose("both", &[("l", &left), ("r", &right)]).expect("composes");
        prop_assert_eq!(validate(&both).map_err(|e| e.to_string()), Ok(()));
        let ir = resolve(&both).expect("resolves");
        let (states, rows) = scxml::flatten(&both);
        prop_assert_eq!(states.len(), ir.states.len());
        let mut at = 1;
        let mut edges = Vec::new();
        for (name, part) in [("l", &left), ("r", &right)] {
            prop_assert_eq!((states[at].id.as_str(), states[at].depth), (name, 1));
            at += 1;
            let (own, own_rows) = scxml::flatten(part);
            for state in own {
                let parent = match &state.parent {
                    Some(parent) => format!("{name}.{parent}"),
                    None => name.to_string(),
                };
                prop_assert_eq!(&states[at].id, &format!("{name}.{}", state.id));
                prop_assert_eq!(states[at].parent.as_deref(), Some(parent.as_str()));
                prop_assert_eq!(states[at].depth, state.depth + 2);
                prop_assert_eq!(states[at].kind, state.kind);
                at += 1;
            }
            edges.extend(own_rows.iter().map(|t| {
                (format!("{name}.{}", t.source), format!("{name}.{}", t.target), t.guard.clone())
            }));
        }
        let rows = rows.iter().map(|t| (t.source.to_string(), t.target.to_string(), t.guard.clone()));
        prop_assert_eq!(rows.collect::<Vec<_>>(), edges);
    }

    /// Where no part names another's events, each region runs as its part.
    #[test]
    fn a_region_runs_as_its_part_does_alone(
        left in chart_gen::arb_chart(),
        right in chart_gen::arb_chart(),
        seed in any::<u64>(),
        picks in prop::collection::vec((any::<bool>(), any::<Index>()), 1..24),
    ) {
        let parts = [("l", left), ("r", right)].map(|(n, c)| (n, with_own_events(composable(c), n)));
        let [(l, left), (r, right)] = &parts;
        prop_assume!(validate(left).is_ok() && validate(right).is_ok());
        let both = compose("both", &[(l, left), (r, right)]).expect("composes");
        let guards = guards_by_text(|text| answers(seed, text), |_| true);
        let env = Env::new(&guards);
        let machine = |chart: &Statechart| -> Machine<ResolvedChart> {
            Machine::try_new(resolve(chart).expect("resolves")).expect("runs")
        };
        let (all, own) = (machine(&both), [machine(left), machine(right)]);
        // A part that does not come to rest has no run to compare.
        let (Ok(first), Ok(second)) = (own[0].initial(&env), own[1].initial(&env)) else {
            return Ok(());
        };
        let mut alone = [first, second];
        let mut together = all.initial(&env).expect("the parts come to rest");
        let names = [events_of(left), events_of(right)];
        let mut sent = Vec::new();
        for i in 0..2 {
            prop_assert_eq!(seen(&together, ["l.", "r."][i]), seen(&alone[i], ""), "at the start");
        }
        for (side, pick) in picks {
            let side = usize::from(side);
            let event = Event::new(names[side][pick.index(names[side].len())].as_str());
            sent.push(format!("{event:?}"));
            let Ok(next) = own[side].step(&alone[side].configuration, &event, &env) else {
                return Ok(());
            };
            alone[side] = next;
            together = all.step(&together.configuration, &event, &env).expect("the part comes to rest");
            for i in 0..2 {
                let (region, mut part) = (seen(&together, ["l.", "r."][i]), seen(&alone[i], ""));
                if i != side {
                    // The other part got no event.
                    part[2].clear();
                }
                prop_assert_eq!(region, part, "part {} after {:?}", i, sent);
            }
        }
    }
}

/// The least time of three calls of `call`.
fn time_of<T>(call: impl Fn() -> T) -> std::time::Duration {
    let one = |_| {
        let started = std::time::Instant::now();
        drop(call());
        started.elapsed()
    };
    (0..3).map(one).min().unwrap_or_default()
}

/// Holds the time of `call` on `chart` to fifty times its time on `plain`,
/// a chart of the same size. A pass over every id for each state or token
/// takes hundreds of times as long, so a slow machine does not decide it.
fn takes_no_pass_per_state<T>(plain: &Statechart, chart: &Statechart, call: fn(&Statechart) -> T) {
    let (base, took) = (time_of(|| call(plain)), time_of(|| call(chart)));
    println!("{took:?} against {base:?}");
    assert!(took <= base * 50, "{took:?} against {base:?}");
}

const MANY: usize = 40_000;

fn many_states() -> Statechart {
    let states = (0..MANY).map(|i| State::atomic(format!("s{i}"))).collect();
    Statechart::new("s0", states)
}

#[test]
fn a_long_initial_list_is_flattened_in_linear_time() {
    let plain = many_states();
    let mut chart = many_states();
    chart.initial = (0..MANY).rev().map(|i| format!("s{i}").into()).collect();
    assert!(flatten(&chart).0.iter().all(|s| s.initial));
    takes_no_pass_per_state(&plain, &chart, flatten);
}

#[test]
fn done_events_of_no_state_are_composed_in_linear_time() {
    let with_events = |prefix: &str| {
        let mut chart = many_states();
        for (i, state) in chart.states.iter_mut().enumerate() {
            let event = format!("{prefix}{i}");
            state.transitions.push(Transition::new(event, "s0"));
        }
        chart
    };
    let (plain, chart) = (with_events("other.x"), with_events("done.state.x"));
    takes_no_pass_per_state(&plain, &chart, |chart| {
        compose("whole", &[("part", chart)]).expect("composes")
    });
}

#[test]
fn a_done_event_is_renamed_for_an_id_it_names_or_that_continues_it() {
    let mut s = State::atomic("s");
    for event in [
        "done.state.a",
        "done.state.a.b.*",
        "done.state.a.b.c.",
        "done.state.a.b.c.d",
        "done.state.a.bb",
        "done.state.b",
        "done.state.",
    ] {
        s.transitions.push(Transition::new(event, "s"));
    }
    let states = ["a.b.c", "a-z", "a.c"].map(State::atomic);
    let chart = Statechart::new("s", std::iter::once(s).chain(states).collect());
    let whole = compose("whole", &[("p", &chart)]).expect("composes");
    let part = whole.states[0].children.iter().find(|s| s.id == "p");
    let rows = &part.expect("the part is there").children[0].transitions;
    let events: Vec<String> = rows
        .iter()
        .filter_map(|t| t.event.as_deref().map(str::to_owned))
        .collect();
    assert_eq!(
        events,
        [
            "done.state.p.a",
            "done.state.p.a.b.*",
            "done.state.p.a.b.c.",
            "done.state.a.b.c.d",
            "done.state.a.bb",
            "done.state.b",
            "done.state.",
        ]
    );
}
