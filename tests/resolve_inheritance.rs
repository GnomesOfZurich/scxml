//! What `resolve`, `StateIndex` and the simulator do with the charts the
//! model can express, valid or not: inherited rows, the default-entry child,
//! history rows and repeated ids. Every chart is built
//! through the model API, so this file needs no feature.

use std::sync::mpsc;
use std::thread;
use std::time::{Duration, Instant};

use scxml::model::{HistoryKind, State, Statechart, Transition};
use scxml::resolve::{HistoryDefaultEntry, HistoryDefaultTargets};
use scxml::{ResolvedChart, ResolvedState, ScxmlError, StateId, StateIndex, resolve};
#[cfg(feature = "interpret")]
use scxml::{interpret::guards_by_text, simulate::Simulator};

/// How long a call may take before it counts as never returning. Every
/// chart given to [`within_time_limit`] holds a handful of states, and a
/// debug build answers each call in well under a millisecond, so the bound
/// is far beyond what a loaded runner takes: it fails only a call that
/// never returns.
const ANSWER_WITHIN: Duration = Duration::from_secs(60);

/// Run `f` on its own thread and wait for its answer, printing the time the
/// call took. A call that never returns fails the test instead of hanging
/// the suite; the time asserts nothing.
fn within_time_limit<T: Send + 'static>(what: &str, f: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = mpsc::channel();
    thread::spawn(move || {
        let start = Instant::now();
        let answer = f();
        let _ = tx.send((answer, start.elapsed()));
    });
    match rx.recv_timeout(ANSWER_WITHIN) {
        Ok((v, took)) => {
            eprintln!("{what}: answered in {took:?}");
            v
        }
        Err(e) => panic!("{what}: no answer within {ANSWER_WITHIN:?} ({e})"),
    }
}

fn atomic(id: &str, transitions: Vec<Transition>) -> State {
    let mut s = State::atomic(id);
    s.transitions = transitions;
    s
}

fn compound(id: &str, children: Vec<State>, transitions: Vec<Transition>) -> State {
    let initial = children.first().map(|c| c.id.clone()).unwrap_or_default();
    let mut s = State::compound(id, initial, children);
    s.transitions = transitions;
    s
}

fn without_initial(mut s: State) -> State {
    s.initial.clear();
    s
}

fn state<'r>(resolved: &'r ResolvedChart, id: &str) -> &'r ResolvedState {
    resolved
        .states
        .iter()
        .find(|s| s.id == id)
        .unwrap_or_else(|| panic!("no resolved state '{id}'"))
}

/// The position of the first resolved state `id`.
fn at(resolved: &ResolvedChart, id: &str) -> StateId {
    let index = resolved
        .states
        .iter()
        .position(|s| s.id == id)
        .unwrap_or_else(|| panic!("no resolved state '{id}'"));
    StateId::new(u32::try_from(index).expect("a small chart"))
}

/// The transitions the state at `state` takes, as (event, source id) pairs.
fn rows(resolved: &ResolvedChart, state: StateId) -> Vec<(String, &str)> {
    resolved
        .effective_transitions(state)
        .map(|t| {
            let t = &resolved.transitions[t.index()];
            let event = t.descriptors.iter().map(ToString::to_string).collect();
            (event, resolved.states[t.source.index()].id.as_str())
        })
        .collect()
}

/// Charts that repeat a state id, none of them valid.
fn repeated_id_charts() -> Vec<(&'static str, Statechart)> {
    vec![
        (
            "a > a",
            Statechart::new(
                "a",
                vec![compound(
                    "a",
                    vec![atomic("a", vec![Transition::new("in", "a")])],
                    vec![Transition::new("up", "a")],
                )],
            ),
        ),
        (
            "a > b > a",
            Statechart::new(
                "a",
                vec![compound(
                    "a",
                    vec![compound(
                        "b",
                        vec![atomic("a", vec![Transition::new("in", "a")])],
                        vec![],
                    )],
                    vec![Transition::new("up", "b")],
                )],
            ),
        ),
        (
            "x > a beside a > x",
            Statechart::new(
                "a",
                vec![
                    compound(
                        "x",
                        vec![atomic("a", vec![Transition::new("in", "x")])],
                        vec![Transition::new("up", "a")],
                    ),
                    compound(
                        "a",
                        vec![atomic("x", vec![Transition::new("in", "a")])],
                        vec![Transition::new("up", "x")],
                    ),
                ],
            ),
        ),
        (
            "two siblings with one id",
            Statechart::new(
                "s",
                vec![
                    atomic("s", vec![Transition::new("go", "s")]),
                    atomic("s", vec![Transition::new("go", "s")]),
                ],
            ),
        ),
    ]
}

/// The refusal of each chart of [`repeated_id_charts`], in its order: the
/// first repeated id and its position in pre-order.
fn repeated_id_refusals() -> Vec<ScxmlError> {
    [("a", 1), ("a", 2), ("a", 2), ("s", 1)]
        .into_iter()
        .map(|(id, index)| ScxmlError::DuplicateStateId {
            id: id.into(),
            index,
        })
        .collect()
}

// ── Repeated ids ───────────────────────────────────────────────────────────────

#[test]
fn resolve_returns_on_repeated_ids() {
    for ((name, chart), refusal) in repeated_id_charts().into_iter().zip(repeated_id_refusals()) {
        let resolved = within_time_limit(name, move || resolve(&chart));
        assert_eq!(resolved, Err(refusal), "{name}");
    }
}

#[test]
fn state_index_try_new_refuses_repeated_ids() {
    for ((name, chart), refusal) in repeated_id_charts().into_iter().zip(repeated_id_refusals()) {
        let indexed = within_time_limit(name, move || StateIndex::try_new(&chart).map(|_| ()));
        assert_eq!(indexed, Err(refusal), "{name}");
    }
}

#[cfg(feature = "interpret")]
#[test]
fn simulator_send_returns_on_repeated_ids() {
    for (name, chart) in repeated_id_charts() {
        let answer = within_time_limit(name, move || {
            let mut sim = Simulator::new(&chart, guards_by_text(|_| true, |_| true));
            sim.send("x").map(str::to_owned)
        });
        assert!(
            matches!(answer, Err(ScxmlError::DuplicateStateId { .. })),
            "{name}: {answer:?}"
        );
    }
}

#[test]
fn parent_links_end_within_state_count_steps() {
    for (name, chart) in repeated_id_charts() {
        let index = StateIndex::new(&chart);
        let limit = index.state_count();
        for (id, _) in index.iter() {
            let mut steps = 0;
            let mut at = index.parent(id);
            while let Some(p) = at {
                steps += 1;
                assert!(
                    steps <= limit,
                    "{name}: parent links from '{id}' run past {limit} steps"
                );
                at = index.parent(p);
            }
        }
    }
}

// ── History rows ───────────────────────────────────────────────────────────────

#[test]
fn history_state_holds_only_its_own_rows() {
    let main = compound(
        "main",
        vec![
            State::history("hist", HistoryKind::Shallow),
            atomic("a", vec![Transition::new("next", "b")]),
            atomic("b", vec![Transition::new("next", "a")]),
        ],
        vec![Transition::new("PAUSE", "paused")],
    );
    let chart = Statechart::new("main", vec![main, State::final_state("paused")]);
    let resolved = resolve(&chart).expect("the chart resolves");

    let hist = state(&resolved, "hist");
    assert!(hist.transitions.is_empty());
    // With no transition of its own, the history state takes its parent's
    // default entry: `main` enters `hist` by its initial, so the first child
    // that is not a history state, `a`, to whose default entry the default
    // refers with `a`.
    let default = hist
        .history_default
        .as_ref()
        .expect("every history state has a default");
    assert_eq!(default.targets, HistoryDefaultTargets::ParentsDefault);
    assert_eq!(default.entry, HistoryDefaultEntry::SubstitutedChild);
    // The other children still inherit.
    let a = rows(&resolved, at(&resolved, "a"));
    assert_eq!(a.len(), 2);
    assert_eq!(a[1], ("PAUSE".to_string(), "main"));

    // A history state with a default transition lists no row: the
    // transition is its default.
    let mut hist = State::history("hist", HistoryKind::Deep);
    hist.transitions.push(Transition::eventless("b"));
    let main = compound(
        "main",
        vec![
            atomic("a", vec![Transition::new("next", "b")]),
            hist,
            atomic("b", vec![]),
        ],
        vec![Transition::new("PAUSE", "paused")],
    );
    let chart = Statechart::new("main", vec![main, State::final_state("paused")]);
    let resolved = resolve(&chart).expect("the chart resolves");
    let hist = state(&resolved, "hist");
    assert!(hist.transitions.is_empty());
    let default = hist
        .history_default
        .as_ref()
        .expect("the default is lowered");
    assert_eq!(
        default.targets,
        HistoryDefaultTargets::Written {
            targets: vec![at(&resolved, "b")],
            action_ids: Vec::new(),
        }
    );
    match &default.entry {
        HistoryDefaultEntry::Stored(stored) => assert_eq!(stored.entry, vec![at(&resolved, "b")]),
        other => panic!("the default stores its set: {other:?}"),
    }
    // Only `main`'s PAUSE is in the table.
    assert_eq!(resolved.transitions.len(), 2);
}

// ── Default entry ──────────────────────────────────────────────────────────────

#[test]
fn compound_without_initial_resolves_to_its_first_child() {
    let p = without_initial(compound(
        "p",
        vec![
            atomic("first", vec![Transition::new("go", "second")]),
            atomic("second", vec![]),
        ],
        vec![],
    ));
    let chart = Statechart::new("p", vec![p]);
    let resolved = resolve(&chart).expect("the chart resolves");
    assert_eq!(state(&resolved, "p").initial, [at(&resolved, "first")]);
}

#[test]
fn first_child_rule_skips_a_history_state() {
    let p = without_initial(compound(
        "p",
        vec![
            State::history("h", HistoryKind::Shallow),
            atomic("a", vec![]),
            atomic("b", vec![]),
        ],
        vec![],
    ));
    let chart = Statechart::new("p", vec![p]);
    let resolved = resolve(&chart).expect("the chart resolves");
    assert_eq!(state(&resolved, "p").initial, [at(&resolved, "a")]);

    // No child that is not a history state: nothing is entered by default,
    // and the structural checks refuse the state.
    let p = without_initial(compound(
        "p",
        vec![State::history("h", HistoryKind::Shallow)],
        vec![],
    ));
    let chart = Statechart::new("p", vec![p]);
    assert_eq!(
        resolve(&chart),
        Err(ScxmlError::CompoundNoInitial("p".into()))
    );
}

#[test]
fn declared_initial_is_kept() {
    let child = State::compound("p", "b", vec![atomic("a", vec![]), atomic("b", vec![])]);
    let chart = Statechart::new("p", vec![child]);
    let resolved = resolve(&chart).expect("the chart resolves");
    assert_eq!(state(&resolved, "p").initial, [at(&resolved, "b")]);

    let deeper = State::compound(
        "p",
        "deep",
        vec![compound("a", vec![atomic("deep", vec![])], vec![])],
    );
    let chart = Statechart::new("p", vec![deeper]);
    let resolved = resolve(&chart).expect("the chart resolves");
    assert_eq!(state(&resolved, "p").initial, [at(&resolved, "deep")]);
    // An atomic state has none.
    assert!(state(&resolved, "deep").initial.is_empty());

    // A declared list is kept whole, in document order without repeats, as
    // a list of targets is.
    let mut regions = State::parallel(
        "par",
        vec![
            compound(
                "r1",
                vec![atomic("r1a", vec![]), atomic("r1b", vec![])],
                vec![],
            ),
            compound(
                "r2",
                vec![atomic("r2a", vec![]), atomic("r2b", vec![])],
                vec![],
            ),
        ],
    );
    regions.transitions.clear();
    let mut top = State::compound("top", "r2b", vec![regions]);
    top.initial.push("r1b".into());
    let chart = Statechart::new("top", vec![top]);
    let resolved = resolve(&chart).expect("the chart resolves");
    assert_eq!(
        state(&resolved, "top").initial,
        [at(&resolved, "r1b"), at(&resolved, "r2b")]
    );
}
