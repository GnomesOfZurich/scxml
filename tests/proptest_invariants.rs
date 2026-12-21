//! Properties over generated charts: the hierarchical generator of
//! `common/chart_gen.rs` for resolve and the round trips, and linear chains
//! for flatten. The resolved chart's entry sets are compared with the
//! transcription of the algorithm of Appendix D of the W3C Recommendation in
//! `common/oracle.rs`, whose own tests are here too, on charts derived by
//! hand. The case count comes from `PROPTEST_CASES` (256 when unset); the
//! hardening job runs 20,000 cases.

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "common/oracle.rs"]
pub mod oracle;

use std::collections::{BTreeMap, BTreeSet};

use chart_gen::arb_chart;
use compact_str::CompactString;
use oracle::{Fault, Holds, Oracle};
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{RngAlgorithm, TestRng, TestRunner};
#[cfg(feature = "json")]
use scxml::export::json;
use scxml::export::xml;
use scxml::model::{
    Action, ActionKind, Binding, Content, DataModel, DataValue, DoneData, HistoryKind, Invoke,
    InvokeData, InvokeSource, Param, ParamValue, SendMessage, State, StateKind, Statechart,
    Transition, TransitionType, ValueOrExpr,
};
#[cfg(feature = "json")]
use scxml::parse::sanitize::parse_json_untrusted;
use scxml::parse::sanitize::{InputLimits, check, parse_untrusted};
#[cfg(feature = "json")]
use scxml::parse_json;
use scxml::resolve::{HistoryDefaultEntry, HistoryDefaultTargets, HistoryTarget};
use scxml::{
    Domain, EventDescriptor, ExitEntry, Field, IsoDuration, ResolvedChart, ResolvedTransition,
    ScxmlError, StateId, TextFault, flatten, parse_xml, resolve, validate,
};

const SCXML_NS: &str = "http://www.w3.org/2005/07/scxml";

/// The deepest action nesting `parse_xml` reads (an action directly in a
/// block is at depth 0).
const XML_ACTION_DEPTH: usize = 32;

/// The default configuration (which reads `PROPTEST_CASES`) with room for the
/// few charts the generator's filter and the round trips' preconditions
/// refuse.
fn config() -> ProptestConfig {
    ProptestConfig {
        max_global_rejects: 10_000,
        source_file: Some(file!()),
        ..ProptestConfig::default()
    }
}

/// Generate a random linear statechart with 2..=max_states states.
fn arb_linear_chart(max_states: usize) -> impl Strategy<Value = Statechart> {
    (2..=max_states).prop_flat_map(|n| {
        let states: Vec<State> = (0..n)
            .map(|i| {
                if i == n - 1 {
                    State::final_state(format!("s{i}"))
                } else {
                    let mut s = State::atomic(format!("s{i}"));
                    s.transitions
                        .push(Transition::new("next", format!("s{}", i + 1)));
                    s
                }
            })
            .collect();
        Just(Statechart::new("s0", states))
    })
}

// ── Walking a chart ─────────────────────────────────────────────────────────

/// A state with its ancestors, nearest last.
struct Placed<'a> {
    state: &'a State,
    ancestors: Vec<&'a State>,
}

/// Every state of `states` in document order (a state, then its children),
/// written here without the crate's iterators.
fn document_order(states: &[State]) -> Vec<Placed<'_>> {
    fn visit<'a>(state: &'a State, ancestors: &mut Vec<&'a State>, out: &mut Vec<Placed<'a>>) {
        out.push(Placed {
            state,
            ancestors: ancestors.clone(),
        });
        ancestors.push(state);
        for child in &state.children {
            visit(child, ancestors, out);
        }
        ancestors.pop();
    }
    let mut out = Vec::new();
    for state in states {
        visit(state, &mut Vec::new(), &mut out);
    }
    out
}

/// A guard as `resolve` keeps it: without surrounding white
/// space, `None` when nothing is left.
fn ir_text(text: &Option<CompactString>) -> Option<CompactString> {
    text.as_deref()
        .map(str::trim)
        .filter(|t| !t.is_empty())
        .map(CompactString::from)
}

/// Actions as `resolve` keeps them: the condition of every `<if>` and
/// `<elseif>`, nested ones included, without surrounding white space.
fn ir_actions(actions: &[Action]) -> Vec<Action> {
    fn trim_conditions(action: &mut Action) {
        match &mut action.kind {
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            } => {
                *cond = cond.trim().into();
                actions.iter_mut().for_each(trim_conditions);
                for branch in else_ifs.iter_mut() {
                    branch.cond = branch.cond.trim().into();
                    branch.actions.iter_mut().for_each(trim_conditions);
                }
                else_actions.iter_mut().flatten().for_each(trim_conditions);
            }
            ActionKind::Foreach { actions, .. } => actions.iter_mut().for_each(trim_conditions),
            _ => {}
        }
    }
    let mut out = actions.to_vec();
    out.iter_mut().for_each(trim_conditions);
    out
}

/// Targets in the canonical order of the resolved IR: the document
/// position of the first state with each id, in order, without repeats; a
/// name of no state is left out.
fn ir_targets(targets: &[CompactString], position: &BTreeMap<&str, usize>) -> Vec<usize> {
    let mut out: Vec<usize> = targets
        .iter()
        .filter_map(|id| position.get(id.as_str()).copied())
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// True when `id` names a proper descendant of `state`.
fn is_proper_descendant(state: &State, id: &str) -> bool {
    state
        .children
        .iter()
        .any(|c| c.iter_all().any(|d| d.id == id))
}

/// Every action of `list` and of the actions it holds, with its nesting
/// depth (an action directly in the list is at `depth`).
fn visit_actions<'a>(list: &'a [Action], depth: usize, f: &mut impl FnMut(&'a Action, usize)) {
    for action in list {
        f(action, depth);
        match &action.kind {
            ActionKind::If {
                actions,
                else_ifs,
                else_actions,
                ..
            } => {
                visit_actions(actions, depth + 1, f);
                for branch in else_ifs {
                    visit_actions(&branch.actions, depth + 1, f);
                }
                if let Some(list) = else_actions {
                    visit_actions(list, depth + 1, f);
                }
            }
            ActionKind::Foreach { actions, .. } => visit_actions(actions, depth + 1, f),
            _ => {}
        }
    }
}

/// Every action of the chart, with its nesting depth.
fn chart_actions(chart: &Statechart) -> Vec<(&Action, usize)> {
    let mut out = Vec::new();
    for state in chart.iter_all_states() {
        visit_actions(&state.on_entry, 0, &mut |a, d| out.push((a, d)));
        visit_actions(&state.initial_actions, 0, &mut |a, d| out.push((a, d)));
        visit_actions(&state.on_exit, 0, &mut |a, d| out.push((a, d)));
        for invoke in &state.invokes {
            visit_actions(&invoke.finalize, 0, &mut |a, d| out.push((a, d)));
        }
        for t in &state.transitions {
            visit_actions(&t.actions, 0, &mut |a, d| out.push((a, d)));
        }
    }
    out
}

/// Every string field of an action list, its nested actions included.
fn action_strings_mut(list: &mut [Action], f: &mut impl FnMut(&mut CompactString)) {
    for action in list {
        match &mut action.kind {
            ActionKind::Raise { event } => f(event),
            ActionKind::Send {
                message,
                target,
                send_type,
                id,
                delay,
            } => {
                match message {
                    SendMessage::Event {
                        event,
                        namelist,
                        params,
                    } => {
                        pair_strings_mut(event, f);
                        namelist.iter_mut().for_each(&mut *f);
                        params_strings_mut(params, f);
                    }
                    SendMessage::Content(content) => content_strings_mut(content, f),
                }
                for pair in [target, send_type, id, delay].into_iter().flatten() {
                    pair_strings_mut(pair, f);
                }
            }
            ActionKind::Assign { location, value } => {
                f(location);
                content_strings_mut(value, f);
            }
            ActionKind::Log { label, expr } => {
                label.iter_mut().for_each(&mut *f);
                expr.iter_mut().for_each(&mut *f);
            }
            ActionKind::Cancel { sendid } => pair_strings_mut(sendid, f),
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            } => {
                f(cond);
                action_strings_mut(actions, f);
                for branch in else_ifs.iter_mut() {
                    f(&mut branch.cond);
                    action_strings_mut(&mut branch.actions, f);
                }
                if let Some(list) = else_actions {
                    action_strings_mut(list, f);
                }
            }
            ActionKind::Foreach {
                array,
                item,
                index,
                actions,
            } => {
                f(array);
                f(item);
                index.iter_mut().for_each(&mut *f);
                action_strings_mut(actions, f);
            }
            ActionKind::Script { content } => f(content),
            ActionKind::Custom { name, params } => {
                f(name);
                for (k, v) in params.iter_mut() {
                    f(k);
                    f(v);
                }
            }
        }
    }
}

fn pair_strings_mut(pair: &mut ValueOrExpr, f: &mut impl FnMut(&mut CompactString)) {
    match pair {
        ValueOrExpr::Value(v) | ValueOrExpr::Expr(v) => f(v),
    }
}

fn content_strings_mut(content: &mut Content, f: &mut impl FnMut(&mut CompactString)) {
    match content {
        Content::Expr(v) | Content::Inline(v) => f(v),
    }
}

fn params_strings_mut(params: &mut [Param], f: &mut impl FnMut(&mut CompactString)) {
    for param in params {
        f(&mut param.name);
        match &mut param.value {
            ParamValue::Expr(v) | ParamValue::Location(v) => f(v),
        }
    }
}

/// Every string field of an invocation, its `<finalize>` actions included.
fn invoke_strings_mut(invoke: &mut Invoke, f: &mut impl FnMut(&mut CompactString)) {
    for pair in [&mut invoke.id, &mut invoke.invoke_type]
        .into_iter()
        .flatten()
    {
        pair_strings_mut(pair, f);
    }
    match &mut invoke.source {
        Some(InvokeSource::Src(src)) => pair_strings_mut(src, f),
        Some(InvokeSource::Content(content)) => content_strings_mut(content, f),
        None => {}
    }
    match &mut invoke.data {
        InvokeData::Namelist(names) => names.iter_mut().for_each(&mut *f),
        InvokeData::Params(params) => params_strings_mut(params, f),
    }
    action_strings_mut(&mut invoke.finalize, f);
}

/// Every string field of a data model.
fn data_strings_mut(datamodel: &mut DataModel, f: &mut impl FnMut(&mut CompactString)) {
    for item in &mut datamodel.items {
        f(&mut item.id);
        match &mut item.value {
            Some(DataValue::Expr(v) | DataValue::Src(v) | DataValue::Content(v)) => f(v),
            None => {}
        }
    }
}

/// Every string field of a chart but its namespace.
fn chart_strings_mut(chart: &mut Statechart, f: &mut impl FnMut(&mut CompactString)) {
    chart.name.iter_mut().for_each(&mut *f);
    chart.initial.iter_mut().for_each(&mut *f);
    f(&mut chart.version);
    chart.script.iter_mut().for_each(&mut *f);
    chart.datamodel_language.iter_mut().for_each(&mut *f);
    data_strings_mut(&mut chart.datamodel, f);
    let mut stack: Vec<&mut State> = chart.states.iter_mut().collect();
    while let Some(state) = stack.pop() {
        f(&mut state.id);
        data_strings_mut(&mut state.datamodel, f);
        state.initial.iter_mut().for_each(&mut *f);
        action_strings_mut(&mut state.on_entry, f);
        action_strings_mut(&mut state.initial_actions, f);
        action_strings_mut(&mut state.on_exit, f);
        for invoke in &mut state.invokes {
            invoke_strings_mut(invoke, f);
        }
        match &mut state.donedata {
            DoneData::Params(params) => params_strings_mut(params, f),
            DoneData::Content(content) => content_strings_mut(content, f),
        }
        for t in &mut state.transitions {
            t.event.iter_mut().for_each(&mut *f);
            t.guard.iter_mut().for_each(&mut *f);
            t.targets.iter_mut().for_each(&mut *f);
            t.delay.iter_mut().for_each(&mut *f);
            action_strings_mut(&mut t.actions, f);
        }
        stack.extend(state.children.iter_mut());
    }
}

/// Every string field of a chart but its namespace, copied.
fn chart_strings(chart: &Statechart) -> Vec<CompactString> {
    let mut copy = chart.clone();
    let mut out = Vec::new();
    chart_strings_mut(&mut copy, &mut |s| out.push(s.clone()));
    out
}

// ── What the XML form carries ───────────────────────────────────────────────

/// The identifier alphabet of `sanitize::check`: not empty, and only ASCII
/// letters and digits, `_`, `-`, `.` and `:`.
fn is_identifier(id: &str) -> bool {
    !id.is_empty()
        && id
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.' | ':'))
}

/// Precondition of the XML round trip: every state id, data id, initial and
/// target is an identifier. The standard types these as XML IDs and IDREFS,
/// which hold no white space: the reader trims an id, refuses one with white
/// space inside, and splits a target list at white space.
fn ids_are_identifiers(chart: &Statechart) -> bool {
    chart.initial.iter().all(|i| is_identifier(i))
        && chart.datamodel.items.iter().all(|d| is_identifier(&d.id))
        && chart.iter_all_states().all(|s| {
            is_identifier(&s.id)
                && s.initial.iter().all(|i| is_identifier(i))
                && s.transitions
                    .iter()
                    .all(|t| t.targets.iter().all(|x| is_identifier(x)))
        })
}

/// The deepest action nesting of a chart (0 for a chart without nesting).
fn deepest_action(chart: &Statechart) -> usize {
    chart_actions(chart)
        .into_iter()
        .map(|(_, d)| d)
        .max()
        .unwrap_or(0)
}

/// The untrusted readers check the limits on the input text; a re-read of
/// an export may be longer than what the check saw, so it is allowed its
/// own length.
fn limits_for(text: &str) -> InputLimits {
    let limits = InputLimits::default();
    let max_input_bytes = limits.max_input_bytes().max(text.len());
    limits.with_max_input_bytes(max_input_bytes)
}

// ── The transcription of Appendix D, on charts derived by hand ─────────────
//
// Each chart is built to exercise one procedure of the text; the expected answer is derived by
// hand from the procedure in the comment above it. The charts are read by the oracle as trees
// and need not pass `validate` (some hold states nothing reaches, one an eventless cycle). Each
// test runs once more with the fault that concerns it and asserts that the answer changes, so it
// shows the test can tell a wrong reading.

fn ids(list: &[&str]) -> Vec<String> {
    list.iter().map(|s| (*s).to_owned()).collect()
}

fn no_record() -> BTreeMap<String, Vec<String>> {
    BTreeMap::new()
}

fn record(entries: &[(&str, &[&str])]) -> BTreeMap<String, Vec<String>> {
    entries
        .iter()
        .map(|(h, states)| ((*h).to_owned(), ids(states)))
        .collect()
}

fn log(label: &str) -> Action {
    Action::log(Some(label.into()), None)
}

fn item(phase: oracle::Phase, state: &str, action: Action) -> oracle::Item {
    oracle::Item {
        phase,
        state: state.to_owned(),
        action,
    }
}

/// A row on `event` without a target.
fn targetless(event: &str) -> Transition {
    let mut row = Transition::new(event, "");
    row.targets.clear();
    row
}

fn with_rows(mut state: State, rows: Vec<Transition>) -> State {
    state.transitions.extend(rows);
    state
}

/// `c` declares `c2`: addDescendantStatesToEnter adds `c`, then its initial transition's
/// target `c2`. `go` from `c2` to the parallel `p`: addDescendantStatesToEnter adds `p` and
/// each of its children, each by its own initial (`a1`, `b1`). `deep` to `a2`:
/// addAncestorStatesToEnter adds `r1`, then `p`, and because `p` is a parallel state, fills
/// its other child `r2` by default with `b1`.
#[test]
fn the_oracle_enters_a_compound_state_by_its_initial_and_a_parallel_state_by_every_region() {
    let c = with_rows(
        State::compound("c", "c2", vec![State::atomic("c1"), State::atomic("c2")]),
        vec![Transition::new("go", "p"), Transition::new("deep", "a2")],
    );
    let p = State::parallel(
        "p",
        vec![
            State::compound("r1", "a1", vec![State::atomic("a1"), State::atomic("a2")]),
            State::compound("r2", "b1", vec![State::atomic("b1"), State::atomic("b2")]),
        ],
    );
    let chart = Statechart::new("c", vec![c, p, State::final_state("fin")]);
    let oracle = Oracle::new(&chart);
    let start = oracle.initial(&Holds);
    assert_eq!(start.configuration, ids(&["c", "c2"]));
    let go = oracle.step(&["c", "c2"], &no_record(), "go", &Holds);
    assert_eq!(go.configuration, ids(&["p", "r1", "a1", "r2", "b1"]));
    let deep = oracle.step(&["c", "c2"], &no_record(), "deep", &Holds);
    assert_eq!(deep.configuration, ids(&["p", "r1", "a2", "r2", "b1"]));

    let wrong = Oracle::new(&chart).with_fault(Fault::IgnoreDeclaredInitial);
    assert_ne!(wrong.initial(&Holds).configuration, start.configuration);
    let wrong = Oracle::new(&chart).with_fault(Fault::SkipRegionCompletion);
    assert_ne!(
        wrong
            .step(&["c", "c2"], &no_record(), "deep", &Holds)
            .configuration,
        deep.configuration
    );
}

/// getTransitionDomain: the internal `go` of `s` targets `s2`, a proper descendant of the
/// compound source, so its domain is `s`, and `s` is neither exited nor entered: no exit or
/// entry action of `s` runs. The external `ext` to the same target has the domain findLCCA
/// gives for `[s, s2]`: the first proper ancestor of `s` that is compound or the root and holds
/// `s2`, the root. It exits and enters `s`.
#[test]
fn the_oracle_takes_the_domain_of_an_internal_transition_from_its_source() {
    let mut s = with_rows(
        State::compound("s", "s1", vec![State::atomic("s1"), State::atomic("s2")]),
        vec![
            Transition::new("go", "s2").internal(),
            Transition::new("ext", "s2"),
        ],
    );
    s.on_entry.push(log("enter s"));
    s.on_exit.push(log("exit s"));
    let chart = Statechart::new("s", vec![s, State::final_state("fin")]);
    let oracle = Oracle::new(&chart);
    let internal = oracle.entry_of("s", 0).expect("a row");
    assert_eq!(internal.domain, oracle::Domain::State("s".into()));
    assert_eq!(internal.states, ids(&["s2"]));
    let external = oracle.entry_of("s", 1).expect("a row");
    assert_eq!(external.domain, oracle::Domain::Root);
    assert_eq!(external.states, ids(&["s", "s2"]));

    let go = oracle.step(&["s", "s1"], &no_record(), "go", &Holds);
    assert_eq!(go.configuration, ids(&["s", "s2"]));
    assert_eq!(go.actions, Vec::new());
    let ext = oracle.step(&["s", "s1"], &no_record(), "ext", &Holds);
    assert_eq!(
        ext.actions,
        vec![
            item(oracle::Phase::Exit, "s", log("exit s")),
            item(oracle::Phase::Entry, "s", log("enter s")),
        ]
    );

    let wrong = Oracle::new(&chart).with_fault(Fault::InternalAsExternal);
    assert_ne!(wrong.entry_of("s", 0), Some(internal));
    assert_ne!(
        wrong.step(&["s", "s1"], &no_record(), "go", &Holds).actions,
        go.actions
    );
}

/// The chart for the history test: `a` holds a shallow and a deep history state, both
/// defaulting to `a1`; the parallel `p` holds a deep history state with no default
/// transition; `out` targets each history state.
fn history_chart() -> Statechart {
    let mut hs = State::history("hs", scxml::model::HistoryKind::Shallow);
    hs.transitions.push(Transition::eventless("a1"));
    let mut hd = State::history("hd", scxml::model::HistoryKind::Deep);
    hd.transitions.push(Transition::eventless("a1"));
    let mut a = with_rows(
        State::compound(
            "a",
            "a1",
            vec![
                hs,
                hd,
                State::atomic("a1"),
                State::compound("a2", "x1", vec![State::atomic("x1"), State::atomic("x2")]),
            ],
        ),
        vec![
            Transition::new("to.x2", "x2"),
            Transition::new("leave", "out"),
        ],
    );
    // No declared initial: `a` is entered by its first child state, `a1`.
    a.initial.clear();
    let p = with_rows(
        State::parallel(
            "p",
            vec![
                State::history("hp", scxml::model::HistoryKind::Deep),
                State::compound("rb", "b1", vec![State::atomic("b1"), State::atomic("b2")]),
                State::compound("rc", "c1", vec![State::atomic("c1"), State::atomic("c2")]),
            ],
        ),
        vec![Transition::new("leave", "out")],
    );
    let out = with_rows(
        State::atomic("out"),
        vec![
            Transition::new("shallow", "hs"),
            Transition::new("deep", "hd"),
            Transition::new("par", "hp"),
        ],
    );
    Statechart::new("out", vec![a, p, out, State::final_state("fin")])
}

/// exitStates records, for each history state of a state it exits, before any exit: a
/// shallow one the state's active children, a deep one its active atomic descendants.
/// Leaving `a` from `x2` records `hs: [a2]` and `hd: [x2]`; leaving `p` from `b2` and `c2`
/// records `hp: [b2, c2]` (the deep history directly under a parallel state). Entering a
/// history state with a record enters the record and the ancestors between it and the
/// parent (addDescendantStatesToEnter): `shallow` enters `a2` and, `a2` being compound,
/// its initial `x1`; `deep` enters `x2`; `par` enters `b2` and `c2` and their parents, one
/// child in each region. Without a record, the default: `shallow` and `deep` enter `a1`;
/// `par`, whose history state writes no default, enters what the crate reads as its parent's
/// default entry, every region by its initial.
#[test]
fn the_oracle_restores_shallow_and_deep_history_and_takes_the_default_without_a_record() {
    let chart = history_chart();
    let oracle = Oracle::new(&chart);
    let left = oracle.step(&["a", "a2", "x2"], &no_record(), "leave", &Holds);
    assert_eq!(left.configuration, ids(&["out"]));
    assert_eq!(left.history, record(&[("hd", &["x2"]), ("hs", &["a2"])]));
    let left_p = oracle.step(
        &["p", "rb", "b2", "rc", "c2"],
        &no_record(),
        "leave",
        &Holds,
    );
    assert_eq!(left_p.history, record(&[("hp", &["b2", "c2"])]));

    let held = record(&[("hs", &["a2"]), ("hd", &["x2"]), ("hp", &["b2", "c2"])]);
    let shallow = oracle.step(&["out"], &held, "shallow", &Holds);
    assert_eq!(shallow.configuration, ids(&["a", "a2", "x1"]));
    let deep = oracle.step(&["out"], &held, "deep", &Holds);
    assert_eq!(deep.configuration, ids(&["a", "a2", "x2"]));
    let par = oracle.step(&["out"], &held, "par", &Holds);
    assert_eq!(par.configuration, ids(&["p", "rb", "b2", "rc", "c2"]));

    for event in ["shallow", "deep"] {
        let default = oracle.step(&["out"], &no_record(), event, &Holds);
        assert_eq!(default.configuration, ids(&["a", "a1"]), "{event}");
    }
    let default = oracle.step(&["out"], &no_record(), "par", &Holds);
    assert_eq!(default.configuration, ids(&["p", "rb", "b1", "rc", "c1"]));

    let wrong = Oracle::new(&chart).with_fault(Fault::RecordDeepAsShallow);
    assert_ne!(
        wrong
            .step(
                &["p", "rb", "b2", "rc", "c2"],
                &no_record(),
                "leave",
                &Holds
            )
            .history,
        left_p.history
    );
    let wrong = Oracle::new(&chart).with_fault(Fault::EnterHistoryParentByDefault);
    assert_ne!(
        wrong.step(&["out"], &held, "shallow", &Holds).configuration,
        shallow.configuration
    );
}

/// selectTransitions takes, for each atomic state in document order, the first enabled row of
/// the state or its nearest ancestor: `b` takes `p`'s `go` (to `out`), then `a` takes its own
/// `go` (to `a2`). removeConflictingTransitions: their exit sets meet (`p`'s holds all of `p`),
/// and `a` is a descendant of `p`, so `a`'s row preempts the ancestor's, which is removed.
#[test]
fn the_oracle_removes_the_conflicting_transition_of_an_ancestor() {
    let p = with_rows(
        State::parallel(
            "p",
            vec![
                State::compound("r2", "b", vec![State::atomic("b")]),
                State::compound(
                    "r1",
                    "a",
                    vec![
                        with_rows(State::atomic("a"), vec![Transition::new("go", "a2")]),
                        State::atomic("a2"),
                    ],
                ),
            ],
        ),
        vec![Transition::new("go", "out")],
    );
    let chart = Statechart::new(
        "p",
        vec![p, State::atomic("out"), State::final_state("fin")],
    );
    let oracle = Oracle::new(&chart);
    let from = ["p", "r2", "b", "r1", "a"];
    let go = oracle.step(&from, &no_record(), "go", &Holds);
    assert_eq!(go.configuration, ids(&["p", "r2", "b", "r1", "a2"]));

    let wrong = Oracle::new(&chart).with_fault(Fault::KeepConflicting);
    assert_ne!(
        wrong.step(&from, &no_record(), "go", &Holds).configuration,
        go.configuration
    );
}

/// The macrostep after `go` (microstep 1, `s1` to `s2`, whose content raises `r`): the
/// eventless row of `s2` is taken before the queue is read (microstep 2, to `s3`); then `r`
/// takes `s3` to `s4` (microstep 3), whose entry raises `q`; then `q` takes `s4` to `s5`
/// (microstep 4). Nothing is then enabled and the queue is empty.
#[test]
fn the_oracle_runs_eventless_transitions_and_raised_events_to_a_stable_configuration() {
    let mut s4 = with_rows(State::atomic("s4"), vec![Transition::new("q", "s5")]);
    s4.on_entry.push(Action::raise("q"));
    let chart = Statechart::new(
        "s1",
        vec![
            with_rows(
                State::atomic("s1"),
                vec![Transition::new("go", "s2").with_action(Action::raise("r"))],
            ),
            with_rows(State::atomic("s2"), vec![Transition::eventless("s3")]),
            with_rows(State::atomic("s3"), vec![Transition::new("r", "s4")]),
            s4,
            State::atomic("s5"),
        ],
    );
    let oracle = Oracle::new(&chart);
    let go = oracle.step(&["s1"], &no_record(), "go", &Holds);
    assert_eq!(go.configuration, ids(&["s5"]));
    assert_eq!(go.microsteps, 4);
    assert_eq!(
        go.actions,
        vec![
            item(oracle::Phase::Transition, "s1", Action::raise("r")),
            item(oracle::Phase::Entry, "s4", Action::raise("q")),
        ]
    );

    let wrong = Oracle::new(&chart).with_fault(Fault::DropInternalQueue);
    assert_ne!(
        wrong
            .step(&["s1"], &no_record(), "go", &Holds)
            .configuration,
        go.configuration
    );
}

/// `go` takes both regions of `p` to their final states in one microstep. enterStates, in
/// entry order: entering `af` raises `done.state.r1`; `r2` is not yet in a final state, so not
/// `done.state.p`. Entering `bf` raises `done.state.r2`, and now every child of `p` is in a
/// final state (isInFinalState), so `done.state.p`. The queue: `done.state.r1` takes `r1`'s
/// targetless row (its log runs), `done.state.r2` takes nothing, `done.state.p` takes `p`'s
/// row to `out`.
#[test]
fn the_oracle_raises_done_events_for_a_compound_and_a_parallel_state() {
    let r1 = with_rows(
        State::compound(
            "r1",
            "a",
            vec![
                with_rows(State::atomic("a"), vec![Transition::new("go", "af")]),
                State::final_state("af"),
            ],
        ),
        vec![targetless("done.state.r1").with_action(log("r1 done"))],
    );
    let r2 = State::compound(
        "r2",
        "b",
        vec![
            with_rows(State::atomic("b"), vec![Transition::new("go", "bf")]),
            State::final_state("bf"),
        ],
    );
    let p = with_rows(
        State::parallel("p", vec![r1, r2]),
        vec![Transition::new("done.state.p", "out")],
    );
    let chart = Statechart::new(
        "p",
        vec![p, State::atomic("out"), State::final_state("fin")],
    );
    let oracle = Oracle::new(&chart);
    let from = ["p", "r1", "a", "r2", "b"];
    let go = oracle.step(&from, &no_record(), "go", &Holds);
    assert_eq!(go.configuration, ids(&["out"]));
    assert_eq!(
        go.actions,
        vec![item(oracle::Phase::Transition, "r1", log("r1 done"))]
    );

    let wrong = Oracle::new(&chart).with_fault(Fault::NoDoneEvents);
    assert_ne!(
        wrong.step(&from, &no_record(), "go", &Holds).configuration,
        go.configuration
    );
}

/// microstep: exitStates in exit order (`a1`, then `a`), executeTransitionContent (`t`, owned
/// by the source `a`), enterStates in entry order. `b` is a target, so a default entry state:
/// its entry action, then its initial content; its initial names the history state `h`, which
/// has no record, so `h`'s default content is recorded for `h`'s parent `b` and runs after
/// `b`'s initial content; then `b2`, the default's target, is entered.
#[test]
fn the_oracle_orders_exit_transition_and_entry_content() {
    let mut a1 = State::atomic("a1");
    a1.on_exit.push(log("exit a1"));
    let mut a = with_rows(
        State::compound("a", "a1", vec![a1]),
        vec![Transition::new("go", "b").with_action(log("t"))],
    );
    a.on_exit.push(log("exit a"));
    let mut h = State::history("h", scxml::model::HistoryKind::Shallow);
    h.transitions
        .push(Transition::eventless("b2").with_action(log("default")));
    let mut b1 = State::atomic("b1");
    b1.on_entry.push(log("enter b1"));
    let mut b2 = State::atomic("b2");
    b2.on_entry.push(log("enter b2"));
    let mut b = State::compound("b", "h", vec![h, b1, b2]);
    b.on_entry.push(log("enter b"));
    b.initial_actions.push(log("initial b"));
    let chart = Statechart::new("a", vec![a, b, State::final_state("fin")]);
    let oracle = Oracle::new(&chart);
    let go = oracle.step(&["a", "a1"], &no_record(), "go", &Holds);
    assert_eq!(go.configuration, ids(&["b", "b2"]));
    use oracle::Phase::{Entry, Exit, Transition as Content};
    assert_eq!(
        go.actions,
        vec![
            item(Exit, "a1", log("exit a1")),
            item(Exit, "a", log("exit a")),
            item(Content, "a", log("t")),
            item(Entry, "b", log("enter b")),
            item(Content, "b", log("initial b")),
            item(Content, "h", log("default")),
            item(Entry, "b2", log("enter b2")),
        ]
    );

    let wrong = Oracle::new(&chart).with_fault(Fault::ExitInDocumentOrder);
    assert_ne!(
        wrong.step(&["a", "a1"], &no_record(), "go", &Holds).actions,
        go.actions
    );
}

/// enterStates sets running to false on entering a final child of `<scxml>`; the macrostep
/// ends with `late` still queued, and exitInterpreter runs the exit actions of the active
/// states (the final state alone). A further event finds the run stopped.
#[test]
fn the_oracle_stops_at_a_top_level_final_state() {
    let mut s = with_rows(
        State::atomic("s"),
        vec![
            Transition::new("go", "f").with_action(Action::raise("late")),
            Transition::new("late", "never"),
        ],
    );
    s.on_exit.push(log("exit s"));
    let mut f = State::final_state("f");
    f.on_entry.push(log("enter f"));
    f.on_exit.push(log("exit f"));
    let chart = Statechart::new("s", vec![s, State::atomic("never"), f]);
    let oracle = Oracle::new(&chart);
    let go = oracle.step(&["s"], &no_record(), "go", &Holds);
    assert!(go.halted);
    assert_eq!(go.configuration, ids(&["f"]));
    assert_eq!(
        go.exit_actions,
        vec![item(oracle::Phase::Exit, "f", log("exit f"))]
    );
    let again = oracle.step(&["f"], &no_record(), "late", &Holds);
    assert!(again.halted);
    assert_eq!(again.configuration, ids(&["f"]));
    assert_eq!(again.actions, Vec::new());
    assert_eq!(again.microsteps, 0);

    let wrong = Oracle::new(&chart).with_fault(Fault::NoHalt);
    let not_halted = wrong.step(&["s"], &no_record(), "go", &Holds);
    assert_ne!(
        (not_halted.halted, not_halted.exit_actions),
        (go.halted, go.exit_actions)
    );
}

/// Section 3.12.1: a descriptor matches when its tokens are a prefix of the name's tokens; `*`
/// matches every name and a trailing `.*` zero or more tokens. Against `e.f.g`: `*`, `e.*`,
/// `e`, `e.f` and `e.f.g` match; `e.f.g.h`, `ef`, `e.fg` and `f` do not. The row's event
/// attribute is split at XML white space, so `x<TAB>e.f` holds `e.f`.
#[test]
fn the_oracle_matches_descriptors_by_token_prefix() {
    for d in ["*", "e.*", "e", "e.f", "e.f.g", "e.f."] {
        assert!(oracle::descriptor_matches(d, "e.f.g"), "{d}");
    }
    for d in ["e.f.g.h", "ef", "e.fg", "f", "e.f.g.*.h"] {
        assert!(!oracle::descriptor_matches(d, "e.f.g"), "{d}");
    }
    let chart = Statechart::new(
        "s",
        vec![
            with_rows(State::atomic("s"), vec![Transition::new("x\te.f", "t")]),
            State::atomic("t"),
        ],
    );
    let oracle = Oracle::new(&chart);
    let go = oracle.step(&["s"], &no_record(), "e.f.g", &Holds);
    assert_eq!(go.configuration, ids(&["t"]));

    let wrong = Oracle::new(&chart).with_fault(Fault::MatchWholeName);
    assert_ne!(
        wrong
            .step(&["s"], &no_record(), "e.f.g", &Holds)
            .configuration,
        go.configuration
    );
}

/// The crate bounds the microsteps of a macrostep, which the text lets run for ever. The
/// eventless cycle of `a` and `b` never ends: past the bound, the run answers a livelock. The
/// chain `c0` to `c5` takes exactly five eventless microsteps, which a bound of five admits.
#[test]
fn the_oracle_refuses_a_macrostep_past_its_bound() {
    let cycle = Statechart::new(
        "a",
        vec![
            with_rows(State::atomic("a"), vec![Transition::eventless("b")]),
            with_rows(State::atomic("b"), vec![Transition::eventless("a")]),
        ],
    );
    let looped = Oracle::new(&cycle).with_bound(10).initial(&Holds);
    assert!(looped.livelock);
    assert_eq!(looped.microsteps, 10);
    assert!(!looped.halted);

    let states: Vec<State> = (0..=5)
        .map(|i| {
            let state = State::atomic(format!("c{i}"));
            if i < 5 {
                with_rows(state, vec![Transition::eventless(format!("c{}", i + 1))])
            } else {
                state
            }
        })
        .collect();
    let chain = Statechart::new("c0", states);
    let five = Oracle::new(&chain).with_bound(5).initial(&Holds);
    assert!(!five.livelock);
    assert_eq!(five.microsteps, 5);
    assert_eq!(five.configuration, ids(&["c5"]));

    let wrong = Oracle::new(&chain)
        .with_bound(5)
        .with_fault(Fault::BoundOffByOne);
    assert_ne!(wrong.initial(&Holds).livelock, five.livelock);
}

/// Section 3.11's conditions: one child of `<scxml>`, an atomic state, every ancestor of an
/// atomic state, one child of a compound state, every child of a parallel state; a history
/// state is no member of a configuration. A specification: no state an ancestor of another,
/// and a legal configuration once ancestors and default descendants are added.
#[test]
fn the_oracle_knows_a_legal_configuration() {
    let p = State::parallel(
        "p",
        vec![
            State::compound(
                "r1",
                "a1",
                vec![
                    State::history("h1", scxml::model::HistoryKind::Shallow),
                    State::atomic("a1"),
                    State::atomic("a2"),
                ],
            ),
            State::compound("r2", "b1", vec![State::atomic("b1"), State::atomic("b2")]),
        ],
    );
    let c = State::compound(
        "c",
        "c1",
        vec![
            State::atomic("c1"),
            State::compound("c2", "d1", vec![State::atomic("d1")]),
        ],
    );
    let chart = Statechart::new("p", vec![p, c]);
    let oracle = Oracle::new(&chart);
    for legal in [
        &["p", "r1", "a1", "r2", "b1"][..],
        &["c", "c1"],
        &["c", "c2", "d1"],
    ] {
        assert!(oracle.is_legal(legal), "{legal:?}");
    }
    for illegal in [
        &["p", "r1", "a1"][..],
        &["c", "c1", "c2", "d1"],
        &["c"],
        &["c", "c1", "p", "r1", "a1", "r2", "b1"],
        &["a1"],
        &["p", "r1", "h1", "a1", "r2", "b1"],
        &["c", "nothing"],
        &[],
    ] {
        assert!(!oracle.is_legal(illegal), "{illegal:?}");
    }
    for legal in [&["a1", "b1"][..], &["p"], &["a2"], &["c2"], &["h1"]] {
        assert!(oracle.is_legal_specification(legal), "{legal:?}");
    }
    for illegal in [
        &["a1", "a2"][..],
        &["p", "a1"],
        &["a1", "c1"],
        &["h1", "a2"],
        &[],
    ] {
        assert!(!oracle.is_legal_specification(illegal), "{illegal:?}");
    }

    let wrong = Oracle::new(&chart).with_fault(Fault::LaxLegality);
    assert!(wrong.is_legal(&["c", "c1", "c2", "d1"]));
}

// ── The classes the generator must reach ────────────────────────────────────

/// A class of chart, with the test that a chart holds it.
type Class = (&'static str, fn(&Statechart) -> bool);

/// Each class a round trip can lose, with the test that a chart holds it.
/// What `validate` refuses (actions, children or an initial on a history
/// state, an initial on a state that is not compound, an `<if>` without a
/// branch or with a blank condition, a data id declared twice, an id holding
/// white space) is no class: the generator draws valid charts only.
fn classes() -> Vec<Class> {
    macro_rules! class {
        ($name:expr, $test:expr) => {
            ($name, $test as fn(&Statechart) -> bool)
        };
    }
    fn any_action(c: &Statechart, p: fn(&ActionKind, usize) -> bool) -> bool {
        chart_actions(c).into_iter().any(|(a, d)| p(&a.kind, d))
    }
    fn any_state(c: &Statechart, p: fn(&State) -> bool) -> bool {
        c.iter_all_states().any(p)
    }
    fn any_row(c: &Statechart, p: fn(&Transition) -> bool) -> bool {
        c.iter_all_states().any(|s| s.transitions.iter().any(p))
    }
    fn any_text(c: &Statechart, p: fn(&str) -> bool) -> bool {
        chart_strings(c).iter().any(|s| p(s))
    }
    fn any_id(c: &Statechart, p: fn(&str) -> bool) -> bool {
        c.iter_all_states().any(|s| p(&s.id))
    }
    fn is_history(s: &State) -> bool {
        matches!(s.kind, StateKind::History(_))
    }
    fn histories_in(c: &Statechart, kind: StateKind) -> Vec<(&State, &State)> {
        c.iter_all_states()
            .filter(|p| p.kind == kind)
            .flat_map(|p| {
                p.children
                    .iter()
                    .filter(|h| is_history(h))
                    .map(move |h| (p, h))
            })
            .collect()
    }
    // Whether the default of a history state names another history state of its parent,
    // written before it (`earlier`) or after it.
    fn names_a_history_sibling(c: &Statechart, earlier: bool) -> bool {
        c.iter_all_states().any(|p| {
            let histories: Vec<&State> = p.children.iter().filter(|h| is_history(h)).collect();
            histories.iter().enumerate().any(|(i, h)| {
                h.transitions.iter().flat_map(|t| &t.targets).any(|t| {
                    histories
                        .iter()
                        .position(|o| o.id == *t)
                        .is_some_and(|j| if earlier { j < i } else { j > i })
                })
            })
        })
    }
    vec![
        class!("raise", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::Raise { .. }
        ))),
        class!("send", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::Send { .. }
        ))),
        class!("send with target and delay", |c: &Statechart| {
            any_action(c, |k, _| {
                matches!(
                    k,
                    ActionKind::Send {
                        target: Some(_),
                        delay: Some(_),
                        ..
                    }
                )
            })
        }),
        class!("assign", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::Assign { .. }
        ))),
        class!("log", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::Log { .. }
        ))),
        class!("cancel", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::Cancel { .. }
        ))),
        class!("script", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::Script { .. }
        ))),
        class!("script with white space at an end", |c: &Statechart| {
            any_action(
                c,
                |k, _| matches!(k, ActionKind::Script { content } if content.trim() != content.as_str()),
            )
        }),
        class!("invoke", |c: &Statechart| any_state(c, |s| !s
            .invokes
            .is_empty())),
        class!("custom", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::Custom { .. }
        ))),
        class!("custom with params", |c: &Statechart| {
            any_action(
                c,
                |k, _| matches!(k, ActionKind::Custom { params, .. } if !params.is_empty()),
            )
        }),
        class!("if", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::If { .. }
        ))),
        class!("if with an else branch", |c: &Statechart| {
            any_action(c, |k, _| {
                matches!(
                    k,
                    ActionKind::If {
                        else_actions: Some(_),
                        ..
                    }
                )
            })
        }),
        class!("if with an elseif branch", |c: &Statechart| {
            any_action(
                c,
                |k, _| matches!(k, ActionKind::If { else_ifs, .. } if !else_ifs.is_empty()),
            )
        }),
        class!("foreach", |c: &Statechart| any_action(c, |k, _| matches!(
            k,
            ActionKind::Foreach { .. }
        ))),
        class!("foreach with an index", |c: &Statechart| {
            any_action(c, |k, _| {
                matches!(k, ActionKind::Foreach { index: Some(_), .. })
            })
        }),
        class!(
            "an action nested three levels",
            |c: &Statechart| any_action(c, |_, d| d >= 3)
        ),
        class!(
            "actions nested to the XML reader's bound",
            |c: &Statechart| { deepest_action(c) == XML_ACTION_DEPTH }
        ),
        class!("entry actions", |c: &Statechart| any_state(
            c,
            |s| !is_history(s) && !s.on_entry.is_empty()
        )),
        class!("exit actions", |c: &Statechart| any_state(
            c,
            |s| !is_history(s) && !s.on_exit.is_empty()
        )),
        class!("exit actions of a final state", |c: &Statechart| {
            any_state(c, |s| s.kind == StateKind::Final && !s.on_exit.is_empty())
        }),
        class!("history in a compound state", |c: &Statechart| {
            !histories_in(c, StateKind::Compound).is_empty()
        }),
        class!("history in a parallel state", |c: &Statechart| {
            !histories_in(c, StateKind::Parallel).is_empty()
        }),
        class!("two history states of one parent", |c: &Statechart| {
            any_state(c, |s| {
                s.children.iter().filter(|h| is_history(h)).count() == 2
            })
        }),
        class!(
            "row naming two history states of one parent, each with default content",
            |c: &Statechart| {
                let parents: Vec<&State> = c
                    .iter_all_states()
                    .filter(|p| p.children.iter().filter(|h| is_history(h)).count() == 2)
                    .collect();
                c.iter_all_states().flat_map(|s| &s.transitions).any(|t| {
                    parents.iter().any(|p| {
                        let named: Vec<&State> = p
                            .children
                            .iter()
                            .filter(|h| is_history(h) && t.targets.contains(&h.id))
                            .collect();
                        named.len() == 2
                            && named
                                .iter()
                                .all(|h| h.transitions.iter().any(|d| !d.actions.is_empty()))
                    })
                })
            }
        ),
        class!("history without a default", |c: &Statechart| any_state(
            c,
            |s| is_history(s) && s.transitions.is_empty()
        )),
        class!("history default deeper than a child", |c: &Statechart| {
            c.iter_all_states().any(|p| {
                p.children.iter().filter(|h| is_history(h)).any(|h| {
                    h.transitions
                        .iter()
                        .flat_map(|t| &t.targets)
                        .any(|t| !p.children.iter().any(|x| x.id == *t))
                })
            })
        }),
        class!(
            "history default naming an earlier history state of its parent",
            |c: &Statechart| names_a_history_sibling(c, true)
        ),
        class!(
            "history default naming a later history state of its parent",
            |c: &Statechart| names_a_history_sibling(c, false)
        ),
        class!("deep history", |c: &Statechart| any_state(c, |s| matches!(
            s.kind,
            StateKind::History(scxml::model::HistoryKind::Deep)
        ))),
        class!("shallow history", |c: &Statechart| any_state(
            c,
            |s| matches!(
                s.kind,
                StateKind::History(scxml::model::HistoryKind::Shallow)
            )
        )),
        class!("parallel state", |c: &Statechart| any_state(c, |s| s.kind
            == StateKind::Parallel)),
        class!("parallel state of one region", |c: &Statechart| {
            any_state(c, |s| {
                s.kind == StateKind::Parallel
                    && s.children.iter().filter(|x| !is_history(x)).count() == 1
            })
        }),
        class!("final state inside a compound state", |c: &Statechart| {
            any_state(c, |s| {
                s.kind == StateKind::Compound
                    && s.children.iter().any(|x| x.kind == StateKind::Final)
            })
        }),
        class!("compound without a declared initial", |c: &Statechart| {
            any_state(c, |s| s.kind == StateKind::Compound && s.initial.is_empty())
        }),
        class!("compound initial naming a child", |c: &Statechart| {
            any_state(c, |s| {
                s.kind == StateKind::Compound
                    && s.initial
                        .first()
                        .is_some_and(|i| s.children.iter().any(|x| x.id == *i && !is_history(x)))
            })
        }),
        class!("compound initial deeper than a child", |c: &Statechart| {
            any_state(c, |s| {
                s.kind == StateKind::Compound
                    && s.initial
                        .first()
                        .is_some_and(|i| !s.children.iter().any(|x| x.id == *i))
            })
        }),
        class!(
            "compound initial naming a history state",
            |c: &Statechart| {
                any_state(c, |s| {
                    s.kind == StateKind::Compound
                        && s.initial
                            .first()
                            .is_some_and(|i| s.children.iter().any(|x| x.id == *i && is_history(x)))
                })
            }
        ),
        class!("chart initial not the first state", |c: &Statechart| c
            .states
            .first()
            .is_some_and(|s| c.initial.first() != Some(&s.id))),
        class!("chart initial nested", |c: &Statechart| !c
            .states
            .iter()
            .any(|s| c.initial.first() == Some(&s.id))),
        class!("data model", |c: &Statechart| !c.datamodel.items.is_empty()),
        class!("data with src", |c: &Statechart| c
            .datamodel
            .items
            .iter()
            .any(|d| matches!(d.value, Some(DataValue::Src(_))))),
        class!("late binding", |c: &Statechart| c.binding == Binding::Late),
        class!("chart name", |c: &Statechart| c.name.is_some()),
        class!("version other than 1.0", |c: &Statechart| c.version
            != "1.0"),
        class!("namespace other than SCXML", |c: &Statechart| c.xmlns
            != SCXML_NS),
        class!("targetless row", |c: &Statechart| any_row(c, |t| t
            .targets
            .is_empty())),
        class!("two targets", |c: &Statechart| any_row(c, |t| t
            .targets
            .len()
            == 2)),
        class!("three targets", |c: &Statechart| any_row(c, |t| t
            .targets
            .len()
            == 3)),
        class!("internal row", |c: &Statechart| any_row(c, |t| t
            .transition_type
            == TransitionType::Internal
            && !t.targets.is_empty())),
        class!("targetless internal row", |c: &Statechart| any_row(
            c,
            |t| t.transition_type == TransitionType::Internal && t.targets.is_empty()
        )),
        class!("eventless row", |c: &Statechart| any_row(c, |t| t
            .event
            .is_none())),
        class!("delay", |c: &Statechart| any_row(c, |t| t.delay.is_some())),
        class!("delay outside the standard ones", |c: &Statechart| any_row(
            c,
            |t| t
                .delay
                .as_deref()
                .is_some_and(|d| !chart_gen::DELAYS.contains(&d))
        )),
        class!("quorum", |c: &Statechart| any_row(c, |t| t
            .quorum
            .is_some())),
        class!("largest quorum", |c: &Statechart| any_row(c, |t| t.quorum
            == Some(u32::MAX))),
        class!("row actions", |c: &Statechart| any_row(c, |t| !t
            .actions
            .is_empty())),
        class!("guard", |c: &Statechart| any_row(c, |t| t.guard.is_some())),
        class!("event of several descriptors", |c: &Statechart| any_row(
            c,
            |t| t.event.as_deref().is_some_and(|e| e.contains(' '))
        )),
        class!("event with a wildcard", |c: &Statechart| any_row(c, |t| t
            .event
            .as_deref()
            .is_some_and(|e| e.contains('*')))),
        class!("text with tab, LF or CR", |c: &Statechart| any_text(
            c,
            |s| s.contains(['\t', '\n', '\r'])
        )),
        class!("text with markup", |c: &Statechart| any_text(c, |s| s
            .contains(['<', '>', '&', '"', '\'']))),
        class!("text beyond ASCII", |c: &Statechart| any_text(c, |s| !s
            .is_ascii())),
        class!("text with a C0 control", |c: &Statechart| any_text(
            c,
            |s| s.chars().any(|ch| ch.is_control()
                && !matches!(ch, '\t' | '\n' | '\r')
                && (ch as u32) < 0x20)
        )),
        class!("text with DEL or a C1 control", |c: &Statechart| any_text(
            c,
            |s| s.chars().any(|ch| ('\u{7f}'..='\u{9f}').contains(&ch))
        )),
        class!("text with a noncharacter", |c: &Statechart| any_text(
            c,
            |s| s.contains(['\u{fffe}', '\u{ffff}'])
        )),
        class!("id with an underscore", |c: &Statechart| any_id(c, |s| s
            .contains('_'))),
        class!("id with a hyphen", |c: &Statechart| any_id(c, |s| s
            .contains('-'))),
        class!("id with a dot", |c: &Statechart| any_id(c, |s| s
            .contains('.'))),
        class!("id beyond ASCII", |c: &Statechart| any_id(c, |s| !s
            .is_ascii())),
        class!("id starting with an underscore", |c: &Statechart| any_id(
            c,
            |s| s.starts_with('_')
        )),
        class!("ids outside the identifier alphabet", |c: &Statechart| {
            !ids_are_identifiers(c)
        }),
        class!("initial list of several targets", |c: &Statechart| {
            any_state(c, |s| s.initial.len() >= 2)
        }),
        class!("chart initial of several targets", |c: &Statechart| c
            .initial
            .len()
            >= 2),
        class!("empty chart initial", |c: &Statechart| c.initial.is_empty()),
        class!("initial content", |c: &Statechart| any_state(c, |s| !s
            .initial_actions
            .is_empty())),
        class!("state data", |c: &Statechart| any_state(c, |s| !s
            .datamodel
            .items
            .is_empty())),
        class!("data with inline content", |c: &Statechart| {
            c.datamodel
                .items
                .iter()
                .chain(c.iter_all_states().flat_map(|s| &s.datamodel.items))
                .any(|d| matches!(d.value, Some(DataValue::Content(_))))
        }),
        class!("done data of params", |c: &Statechart| any_state(c, |s| {
            matches!(&s.donedata, DoneData::Params(p) if !p.is_empty())
        })),
        class!("done data of content", |c: &Statechart| any_state(c, |s| {
            matches!(s.donedata, DoneData::Content(_))
        })),
        class!("chart script", |c: &Statechart| c.script.is_some()),
        class!("data model language", |c: &Statechart| c
            .datamodel_language
            .is_some()),
        class!("send with an expression arm", |c: &Statechart| {
            any_action(c, |k, _| match k {
                ActionKind::Send {
                    message,
                    target,
                    send_type,
                    id,
                    delay,
                } => {
                    matches!(
                        message,
                        SendMessage::Event {
                            event: ValueOrExpr::Expr(_),
                            ..
                        }
                    ) || [target, send_type, id, delay]
                        .into_iter()
                        .any(|p| matches!(p, Some(ValueOrExpr::Expr(_))))
                }
                _ => false,
            })
        }),
        class!("send with a type and an id", |c: &Statechart| {
            any_action(c, |k, _| {
                matches!(
                    k,
                    ActionKind::Send {
                        send_type: Some(_),
                        id: Some(_),
                        ..
                    }
                )
            })
        }),
        class!("send with a name list and params", |c: &Statechart| {
            any_action(c, |k, _| {
                matches!(k, ActionKind::Send { message: SendMessage::Event { namelist, params, .. }, .. }
                    if !namelist.is_empty() && !params.is_empty())
            })
        }),
        class!("send of content", |c: &Statechart| any_action(c, |k, _| {
            matches!(
                k,
                ActionKind::Send {
                    message: SendMessage::Content(_),
                    ..
                }
            )
        })),
        class!("send to the internal queue", |c: &Statechart| {
            any_action(
                c,
                |k, _| matches!(k, ActionKind::Send { target: Some(ValueOrExpr::Value(t)), .. } if t == "#_internal"),
            )
        }),
        class!("assign of inline content", |c: &Statechart| {
            any_action(c, |k, _| {
                matches!(
                    k,
                    ActionKind::Assign {
                        value: Content::Inline(_),
                        ..
                    }
                )
            })
        }),
        class!("cancel of an expression", |c: &Statechart| any_action(
            c,
            |k, _| matches!(
                k,
                ActionKind::Cancel {
                    sendid: ValueOrExpr::Expr(_)
                }
            )
        )),
        class!("invoke with an expression arm", |c: &Statechart| {
            any_state(c, |s| {
                s.invokes.iter().any(|i| {
                    [&i.id, &i.invoke_type]
                        .into_iter()
                        .any(|p| matches!(p, Some(ValueOrExpr::Expr(_))))
                        || matches!(i.source, Some(InvokeSource::Src(ValueOrExpr::Expr(_))))
                })
            })
        }),
        class!("invoke of content", |c: &Statechart| any_state(c, |s| s
            .invokes
            .iter()
            .any(|i| matches!(i.source, Some(InvokeSource::Content(_)))))),
        class!("invoke with params", |c: &Statechart| any_state(c, |s| s
            .invokes
            .iter()
            .any(
                |i| matches!(&i.data, InvokeData::Params(p) if !p.is_empty())
            ))),
        class!("invoke with a name list", |c: &Statechart| any_state(
            c,
            |s| s
                .invokes
                .iter()
                .any(|i| matches!(i.data, InvokeData::Namelist(_)))
        )),
        class!("invoke with autoforward", |c: &Statechart| any_state(
            c,
            |s| s.invokes.iter().any(|i| i.autoforward)
        )),
        class!("invoke with finalize actions", |c: &Statechart| any_state(
            c,
            |s| s.invokes.iter().any(|i| !i.finalize.is_empty())
        )),
        class!("history default with actions", |c: &Statechart| any_state(
            c,
            |s| is_history(s) && s.transitions.iter().any(|t| !t.actions.is_empty())
        )),
        class!("history default of several targets", |c: &Statechart| {
            any_state(c, |s| {
                is_history(s) && s.transitions.iter().any(|t| t.targets.len() >= 2)
            })
        }),
        class!("prefix descriptor of a drawn name", |c: &Statechart| {
            any_row(c, |t| {
                t.event.as_deref().is_some_and(|e| {
                    e.split(' ')
                        .any(|d| matches!(d, "e" | "e.f" | "done" | "done.state"))
                })
            })
        }),
        class!("raise of a name a row takes", |c: &Statechart| {
            let descriptors: Vec<String> = c
                .iter_all_states()
                .flat_map(|s| s.transitions.iter().filter_map(|t| t.event.clone()))
                .flat_map(|e| e.split(' ').map(str::to_owned).collect::<Vec<_>>())
                .collect();
            chart_actions(c).into_iter().any(|(a, _)| match &a.kind {
                ActionKind::Raise { event } => descriptors
                    .iter()
                    .any(|d| oracle::descriptor_matches(d, event)),
                _ => false,
            })
        }),
        class!("row on its own state's done event", |c: &Statechart| {
            c.iter_all_states().any(|s| {
                s.transitions.iter().any(|t| {
                    t.event
                        .as_deref()
                        .is_some_and(|e| e == format!("done.state.{}", s.id))
                })
            })
        }),
    ]
}

#[test]
fn generated_charts_reach_every_class() {
    const CHARTS: usize = 2000;
    let config = ProptestConfig {
        cases: CHARTS as u32,
        ..config()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let strategy = arb_chart();
    let classes = classes();
    let mut seen: BTreeMap<&str, usize> = classes.iter().map(|(name, _)| (*name, 0)).collect();
    for case in 0..CHARTS {
        let chart = strategy
            .new_tree(&mut runner)
            .unwrap_or_else(|e| panic!("case {case}: the generator gave up: {e:?}"))
            .current();
        assert_eq!(validate(&chart), Ok(()), "case {case}: {chart:#?}");
        for (name, holds) in &classes {
            if holds(&chart) {
                *seen.entry(*name).or_default() += 1;
            }
        }
    }
    let missing: Vec<&&str> = seen
        .iter()
        .filter(|(_, n)| **n == 0)
        .map(|(name, _)| name)
        .collect();
    assert!(
        missing.is_empty(),
        "no chart of {CHARTS} holds {missing:?}; counts: {seen:#?}"
    );
    eprintln!("charts of {CHARTS} that hold each class: {seen:#?}");
}

/// Every generated chart holds only what the rules of the crate admit, read here against the
/// transcription of the standard: every delay parses; every row with several targets and every
/// initial list is a legal state specification; no state but a compound one declares an
/// initial; and no state holds initial content without a declared initial.
#[test]
fn generated_charts_hold_only_what_the_rules_admit() {
    const CHARTS: usize = 2000;
    let config = ProptestConfig {
        cases: CHARTS as u32,
        ..config()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let strategy = arb_chart();
    let mut faults: Vec<String> = Vec::new();
    for case in 0..CHARTS {
        let chart = strategy
            .new_tree(&mut runner)
            .unwrap_or_else(|e| panic!("case {case}: the generator gave up: {e:?}"))
            .current();
        let oracle = Oracle::new(&chart);
        let mut fault = |what: String| faults.push(format!("case {case}: {what}"));
        if !chart.initial.is_empty() && !oracle.is_legal_specification(&chart.initial) {
            fault(format!("chart initial {:?}", chart.initial));
        }
        for state in chart.iter_all_states() {
            for t in &state.transitions {
                if let Some(delay) = &t.delay
                    && IsoDuration::parse(delay).is_err()
                {
                    fault(format!("delay {delay:?} of a row of {}", state.id));
                }
                if t.targets.len() >= 2 && !oracle.is_legal_specification(&t.targets) {
                    fault(format!("targets {:?} of a row of {}", t.targets, state.id));
                }
            }
            if !state.initial.is_empty() {
                if state.kind != StateKind::Compound {
                    fault(format!("an initial on {:?} {}", state.kind, state.id));
                } else if !oracle.is_legal_specification(&state.initial) {
                    fault(format!("initial {:?} of {}", state.initial, state.id));
                }
            }
            if !state.initial_actions.is_empty() && state.initial.is_empty() {
                fault(format!(
                    "initial content without an initial on {}",
                    state.id
                ));
            }
        }
        for (action, _) in chart_actions(&chart) {
            if let ActionKind::Send {
                delay: Some(ValueOrExpr::Value(delay)),
                ..
            } = &action.kind
                && IsoDuration::parse(delay).is_err()
            {
                faults.push(format!("case {case}: send delay {delay:?}"));
            }
        }
    }
    assert!(
        faults.is_empty(),
        "{} faults in {CHARTS} charts, the first: {:#?}",
        faults.len(),
        &faults[..faults.len().min(20)]
    );
}

// ── Resolve at the depth limit ───────────────────────────────────────────────

/// A chain of compound states whose deepest state, a final one, is at
/// `depth` (a top-level state is at depth 0).
fn chain(depth: usize) -> Statechart {
    let mut state = State::final_state(format!("s{depth}"));
    for i in (0..depth).rev() {
        let child = state.id.clone();
        let mut s = State::compound(format!("s{i}"), child, vec![state]);
        s.transitions.push(Transition::new("up", "s0"));
        state = s;
    }
    Statechart::new("s0", vec![state])
}

#[test]
fn resolve_keeps_the_state_at_the_depth_limit_and_leaves_out_the_one_below() {
    let limit = scxml::DEFAULT_MAX_DEPTH;
    let at = resolve(&chain(limit)).expect("the chain resolves");
    assert_eq!(at.states.len(), limit + 1);
    let deepest = at.states.last().expect("a resolved state");
    assert_eq!(deepest.id, format!("s{limit}"));
    assert_eq!(deepest.depth as usize, limit);

    // The state below the limit is refused, with the chart.
    assert_eq!(
        resolve(&chain(limit + 1)),
        Err(ScxmlError::DepthLimitExceeded {
            state: format!("s{}", limit + 1),
            limit,
        })
    );
}

/// The IR keeps every field of a generated chart as its rules say. `resolve` accepts every
/// generated chart, and the full check accepts what it returns, its transitions placed among the
/// children as the generator draws them (the check's row order refuses no table `resolve`
/// writes).
#[test]
fn resolve_keeps_its_invariants() {
    let mut runner = TestRunner::new(config());
    let result = runner.run(&arb_chart(), |chart| {
        let resolved = resolve(&chart)
            .map_err(|e| TestCaseError::fail(format!("resolve refused a valid chart: {e}")))?;
        prop_assert_eq!(resolved.check(), Ok(()));
        let oracle = Oracle::new(&chart);
        let order = document_order(&chart.states);
        let mut position: BTreeMap<&str, usize> = BTreeMap::new();
        for (i, placed) in order.iter().enumerate() {
            position.entry(placed.state.id.as_str()).or_insert(i);
        }

        // The chart-level fields are copied.
        prop_assert_eq!(&resolved.name, &chart.name);
        // The chart's list, else its first top-level state, by position, in
        // document order without repeats.
        let names: Vec<&str> = if chart.initial.is_empty() {
            chart
                .states
                .first()
                .map(|s| s.id.as_str())
                .into_iter()
                .collect()
        } else {
            chart.initial.iter().map(|i| i.as_str()).collect()
        };
        let mut expected: Vec<usize> = names
            .iter()
            .filter_map(|n| position.get(n).copied())
            .collect();
        expected.sort_unstable();
        expected.dedup();
        let initial: Vec<usize> = resolved.initial.iter().map(|i| i.index()).collect();
        prop_assert_eq!(initial, expected);
        prop_assert_eq!(&resolved.datamodel, &chart.datamodel);

        // One resolved state per state, in document order.
        let out: Vec<&str> = resolved.states.iter().map(|s| s.id.as_str()).collect();
        let source: Vec<&str> = order.iter().map(|p| p.state.id.as_str()).collect();
        prop_assert_eq!(out, source);

        // The event list is sorted, without repeats, and holds the names of
        // the canonical descriptors of every transition the table holds (a
        // history state's transition is its default, not a row).
        prop_assert!(
            resolved.events.windows(2).all(|w| w[0] < w[1]),
            "events not sorted or repeated: {:?}",
            resolved.events
        );
        let mut events: Vec<String> = order
            .iter()
            .filter(|p| !matches!(p.state.kind, StateKind::History(_)))
            .flat_map(|p| {
                p.state
                    .transitions
                    .iter()
                    .filter_map(|t| t.event.as_deref())
            })
            .filter_map(EventDescriptor::parse_list)
            .flatten()
            .filter_map(|d| d.name().map(str::to_owned))
            .collect();
        events.sort_unstable();
        events.dedup();
        let listed: Vec<&str> = resolved.events.iter().map(|e| e.as_str()).collect();
        prop_assert_eq!(listed, events);

        let name = |id: StateId| resolved.states[id.index()].id.as_str();
        for (index, (r, placed)) in resolved.states.iter().zip(&order).enumerate() {
            let state = placed.state;
            prop_assert_eq!(r.kind, state.kind);
            prop_assert_eq!(
                r.parent.map(name),
                placed.ancestors.last().map(|a| a.id.as_str()),
                "parent of {}",
                r.id
            );
            prop_assert_eq!(
                r.depth as usize,
                placed.ancestors.len(),
                "depth of {}",
                r.id
            );
            let children: Vec<&str> = state.children.iter().map(|c| c.id.as_str()).collect();
            let listed: Vec<&str> = r.children.iter().copied().map(name).collect();
            prop_assert_eq!(listed, children);
            // Guards, delays and `<if>` conditions come back trimmed and
            // targets in canonical order, as the IR documents; everything
            // else as written.
            let table = |ids: &[scxml::ActionId]| -> Vec<Action> {
                ids.iter()
                    .filter_map(|id| resolved.action(*id))
                    .cloned()
                    .collect()
            };
            prop_assert_eq!(
                table(&r.on_entry_ids),
                ir_actions(&state.on_entry),
                "entry actions of {}",
                r.id
            );
            prop_assert_eq!(
                table(&r.on_exit_ids),
                ir_actions(&state.on_exit),
                "exit actions of {}",
                r.id
            );

            // A history state's first transition is its default; it lists
            // no row. Without one its default is its parent's default entry.
            let history = matches!(state.kind, StateKind::History(_));
            match (
                &r.history_default,
                history.then(|| state.transitions.first()),
            ) {
                (None, None) => {}
                (Some(default), Some(None)) => {
                    // The transcription's reading of a history state that writes no
                    // default: its parent's default entry. The default lists no
                    // target: an engine reads the parent's default entry from the
                    // parent the IR holds.
                    let names: Vec<CompactString> = oracle
                        .history_default_targets(&r.id)
                        .unwrap_or_default()
                        .into_iter()
                        .map(CompactString::from)
                        .collect();
                    prop_assert_eq!(
                        &default.targets,
                        &HistoryDefaultTargets::ParentsDefault,
                        "fallback default of {}",
                        r.id
                    );
                    let read = r.parent.map_or_else(Vec::new, |p| {
                        let parent = &resolved.states[p.index()];
                        let regions =
                            parent.children.iter().map(|c| c.index()).filter(|&c| {
                                !matches!(resolved.states[c].kind, StateKind::History(_))
                            });
                        let initial: Vec<usize> =
                            parent.initial.iter().map(|x| x.index()).collect();
                        match parent.kind {
                            StateKind::Parallel => regions.collect(),
                            _ if initial.iter().any(|&x| {
                                matches!(resolved.states[x].kind, StateKind::History(_))
                            }) =>
                            {
                                regions.take(1).collect()
                            }
                            _ => initial,
                        }
                    });
                    prop_assert_eq!(
                        read,
                        ir_targets(&names, &position),
                        "fallback default of {}",
                        r.id
                    );
                }
                (Some(default), Some(Some(t))) => {
                    let HistoryDefaultTargets::Written {
                        targets,
                        action_ids,
                    } = &default.targets
                    else {
                        prop_assert!(false, "default of {} is not written", r.id);
                        continue;
                    };
                    let targets: Vec<usize> = targets.iter().map(|x| x.index()).collect();
                    prop_assert_eq!(
                        targets,
                        ir_targets(&t.targets, &position),
                        "default of {}",
                        r.id
                    );
                    prop_assert_eq!(
                        table(action_ids),
                        ir_actions(&t.actions),
                        "default of {}",
                        r.id
                    );
                }
                (got, _) => prop_assert!(false, "history default of {}: {:?}", r.id, got),
            }
            // The state lists its own transitions; it takes them first,
            // then the parent's, then the grandparent's.
            let own: &[Transition] = if history { &[] } else { &state.transitions };
            prop_assert_eq!(r.transitions.len(), own.len(), "rows of {}", r.id);
            for id in &r.transitions {
                prop_assert_eq!(resolved.transitions[id.index()].source.index(), index);
            }
            let mut expected: Vec<(&str, &Transition)> =
                own.iter().map(|t| (state.id.as_str(), t)).collect();
            for ancestor in placed.ancestors.iter().rev() {
                expected.extend(
                    ancestor
                        .transitions
                        .iter()
                        .map(|t| (ancestor.id.as_str(), t)),
                );
            }
            let at = StateId::new(u32::try_from(index).expect("a generated chart is small"));
            let rows: Vec<&ResolvedTransition> = resolved
                .effective_transitions(at)
                .map(|t| &resolved.transitions[t.index()])
                .collect();
            prop_assert_eq!(rows.len(), expected.len(), "rows of {}", r.id);
            for (row, (source, t)) in rows.iter().zip(&expected) {
                prop_assert_eq!(name(row.source), *source, "rows of {}", r.id);
                let descriptors = t
                    .event
                    .as_deref()
                    .and_then(EventDescriptor::parse_list)
                    .unwrap_or_default();
                prop_assert_eq!(&row.descriptors, &descriptors);
                let guard = row
                    .guard_id
                    .and_then(|g| resolved.guard(g))
                    .map(CompactString::from);
                prop_assert_eq!(guard, ir_text(&t.guard));
                let targets: Vec<usize> = row.targets.iter().map(|x| x.index()).collect();
                prop_assert_eq!(targets, ir_targets(&t.targets, &position));
                prop_assert_eq!(row.transition_type, t.transition_type);
                let actions: Vec<Action> = row.actions(&resolved).cloned().collect();
                prop_assert_eq!(actions, ir_actions(&t.actions));
                let delay = t.delay.as_deref().and_then(|d| IsoDuration::parse(d).ok());
                prop_assert_eq!(row.delay, delay);
                prop_assert_eq!(row.quorum, t.quorum);
            }

            // initial: the default entry of a compound state, real
            // descendants; nothing for any other kind.
            let listed: Vec<&str> = r.initial.iter().copied().map(name).collect();
            if state.kind == StateKind::Compound {
                let default: Vec<&str> = if state.initial.is_empty() {
                    state
                        .children
                        .iter()
                        .find(|c| !matches!(c.kind, StateKind::History(_)))
                        .map(|c| c.id.as_str())
                        .into_iter()
                        .collect()
                } else {
                    state.initial.iter().map(|i| i.as_str()).collect()
                };
                // In document order without repeats, as a list of targets.
                let mut default = default;
                default.sort_by_key(|n| position.get(n).copied());
                default.dedup();
                prop_assert_eq!(&listed, &default, "initial of {}", r.id);
                prop_assert!(!listed.is_empty(), "a compound state has a default entry");
                for child in &listed {
                    prop_assert!(
                        is_proper_descendant(state, child),
                        "initial of {} holds {}, not a descendant",
                        r.id,
                        child
                    );
                }
            } else {
                prop_assert!(listed.is_empty(), "initial of {} is {:?}", r.id, listed);
            }
            // A state the transcription enters by default (a compound or a
            // parallel state) has a default entry, relative to the state; no
            // other state has one.
            match (&r.default_entry, oracle.default_entry(&r.id)) {
                (Some(entry), Some(_)) => {
                    prop_assert_eq!(&entry.domain, &Domain::State(at), "{}", r.id);
                }
                (None, None) => {}
                (got, _) => prop_assert!(false, "default entry of {}: {:?}", r.id, got),
            }
        }
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
}

// ── The resolved chart against the transcription ────────────────────────────

/// The ids of states of the resolved chart.
fn names_of(ir: &ResolvedChart, ids: &[StateId]) -> Vec<String> {
    ids.iter()
        .map(|s| ir.states[s.index()].id.to_string())
        .collect()
}

/// A domain of the resolved chart in the transcription's terms.
fn transcribed_domain(ir: &ResolvedChart, domain: Option<StateId>) -> oracle::Domain {
    match domain {
        None => oracle::Domain::Root,
        Some(s) => oracle::Domain::State(ir.states[s.index()].id.to_string()),
    }
}

/// True when `s` lies below `domain` (`None` for the root).
fn lies_below(ir: &ResolvedChart, s: StateId, domain: Option<StateId>) -> bool {
    let Some(d) = domain else { return true };
    let mut at = ir.states[s.index()].parent;
    while let Some(p) = at {
        if p == d {
            return true;
        }
        at = ir.states[p.index()].parent;
    }
    false
}

/// The shape of an entry set relative to `domain` (`None` for the root): in document order,
/// each state below the domain with its parent the domain or a state of the set, a compound
/// state of the set holding one child in it or only history states (a row may name two history
/// states of one parent), a parallel state every region or one of its history states, two or
/// more history states of one parent, a state of the set or the domain, only as
/// [`histories_together`] admits them, and the history list the set's history states, with
/// their kinds, in order.
fn entry_shape(
    ir: &ResolvedChart,
    oracle: &Oracle<'_>,
    domain: Option<StateId>,
    e: &ExitEntry,
) -> Result<(), String> {
    let entry = &e.entry;
    if !entry.windows(2).all(|w| w[0].index() < w[1].index()) {
        return Err(format!("not in document order: {entry:?}"));
    }
    for &s in entry {
        let state = &ir.states[s.index()];
        let parent_in = match state.parent {
            None => domain.is_none(),
            Some(p) => Some(p) == domain || entry.contains(&p),
        };
        if !parent_in || !lies_below(ir, s, domain) {
            return Err(format!("{} without its parent below the domain", state.id));
        }
        let in_set = |c: &&StateId| entry.contains(c);
        let history = |c: &&StateId| matches!(ir.states[c.index()].kind, StateKind::History(_));
        match state.kind {
            StateKind::Compound => {
                let held: Vec<&StateId> = state.children.iter().filter(in_set).collect();
                // One child that is not a history state, beside which its
                // history children may stand, or history children only.
                let resting = held.iter().filter(|c| !history(c)).count();
                if resting > 1 || held.is_empty() {
                    return Err(format!("compound {} holds not one child", state.id));
                }
            }
            StateKind::Parallel => {
                let every_region = state
                    .children
                    .iter()
                    .filter(|c| !history(c))
                    .all(|c| entry.contains(c));
                // Held back: at or below the parent of a history state of the set.
                let held_back = entry.iter().any(|&h| {
                    matches!(ir.states[h.index()].kind, StateKind::History(_))
                        && ir.states[h.index()]
                            .parent
                            .is_some_and(|p| p == s || lies_below(ir, s, Some(p)))
                });
                if !every_region && !held_back {
                    return Err(format!("parallel {} without every region", state.id));
                }
            }
            _ => {}
        }
        let held = histories_held(ir, s, entry);
        if held.len() > 1 {
            histories_together(ir, oracle, s, &held)?;
        }
    }
    // The domain's own history states, entered by a row from inside it, by its default entry
    // or by a history default that names them.
    if let Some(d) = domain {
        let held = histories_held(ir, d, entry);
        if held.len() > 1 {
            histories_together(ir, oracle, d, &held)?;
        }
    }
    let histories: Vec<(StateId, StateKind)> = entry
        .iter()
        .map(|&s| (s, ir.states[s.index()].kind))
        .filter(|(_, k)| matches!(k, StateKind::History(_)))
        .collect();
    let listed: Vec<(StateId, StateKind)> = e
        .history
        .iter()
        .map(|h| (h.state, StateKind::History(h.kind)))
        .collect();
    if listed != histories {
        return Err(format!("history list {listed:?} for {histories:?}"));
    }
    Ok(())
}

/// The history children of `parent` that `entry` holds, in document order.
fn histories_held(ir: &ResolvedChart, parent: StateId, entry: &[StateId]) -> Vec<StateId> {
    ir.states[parent.index()]
        .children
        .iter()
        .copied()
        .filter(|c| entry.contains(c) && matches!(ir.states[c.index()].kind, StateKind::History(_)))
        .collect()
}

/// Whether the history children `held` of the state `parent`, entered together, stand together
/// for every records they can hold, by the rule `resolve` applies. Every exit of `parent`
/// records each of them, from one configuration, so they hold records of one exit or none. With
/// records, a shallow and a deep one restore a child beside the states below it, which breaks
/// the list when `parent` has a child that is not atomic. With none, each is replaced by its
/// default, and the transcription reads the list so replaced as a legal state specification
/// or not (W3C SCXML 3.10.2 and 3.11).
fn histories_together(
    ir: &ResolvedChart,
    oracle: &Oracle<'_>,
    parent: StateId,
    held: &[StateId],
) -> Result<(), String> {
    let name = |s: StateId| ir.states[s.index()].id.as_str();
    let kind_held = |kind: HistoryKind| {
        held.iter()
            .any(|h| ir.states[h.index()].kind == StateKind::History(kind))
    };
    let nonatomic_child = ir.states[parent.index()].children.iter().any(|c| {
        !matches!(
            ir.states[c.index()].kind,
            StateKind::History(_) | StateKind::Atomic | StateKind::Final
        )
    });
    if kind_held(HistoryKind::Shallow) && kind_held(HistoryKind::Deep) && nonatomic_child {
        return Err(format!(
            "a shallow and a deep history state of {} entered together, beside a child that is \
             not atomic",
            name(parent)
        ));
    }
    let names: Vec<&str> = held.iter().map(|&h| name(h)).collect();
    if !oracle.is_legal_specification(&names) {
        return Err(format!(
            "the defaults of the history states {names:?} of {} cannot stand together",
            name(parent)
        ));
    }
    Ok(())
}

/// A compound state `P` with the history states `h1` and `h2`, whose defaults enter `a` and
/// `second`, and the children `a` and `b`.
fn two_history_defaults(second: &str) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="P">
             <state id="P">
               <history id="h1"><transition target="a"/></history>
               <history id="h2"><transition target="{second}"/></history>
               <state id="a"><transition event="go" target="b"/></state>
               <state id="b"/>
             </state>
           </scxml>"#
    )
}

/// The shape check refuses an entry set that holds two history states of one compound state
/// whose defaults enter two of its children, a set `resolve` never writes, and admits the
/// same set when both defaults enter one child.
#[test]
fn the_shape_check_refuses_two_history_states_whose_defaults_enter_two_children() {
    for (second, legal) in [("b", false), ("a", true)] {
        let xml = two_history_defaults(second);
        let chart = parse_xml(&xml).expect("parses");
        let ir = resolve(&chart).expect("resolves");
        let id = |name: &str| ir.state_id(name).expect("a state of the chart");
        let entered = ExitEntry {
            domain: Domain::Root,
            entry: vec![id("P"), id("h1"), id("h2")],
            history: vec![
                HistoryTarget {
                    state: id("h1"),
                    kind: HistoryKind::Shallow,
                },
                HistoryTarget {
                    state: id("h2"),
                    kind: HistoryKind::Shallow,
                },
            ],
        };
        let shape = entry_shape(&ir, &Oracle::new(&chart), None, &entered);
        assert_eq!(shape.is_ok(), legal, "second default {second}: {shape:?}");
    }
}

/// The shape check refuses two history states of one compound state whose defaults enter two
/// of its children also when that state is the domain of the entry set, as for a row from inside
/// it, its own default entry or a history default naming both, and admits them when both
/// defaults enter one child.
#[test]
fn the_shape_check_refuses_two_history_states_of_the_domain_whose_defaults_enter_two_children() {
    for (second, legal) in [("b", false), ("a", true)] {
        let xml = two_history_defaults(second);
        let chart = parse_xml(&xml).expect("parses");
        let ir = resolve(&chart).expect("resolves");
        let id = |name: &str| ir.state_id(name).expect("a state of the chart");
        let history = vec![
            HistoryTarget {
                state: id("h1"),
                kind: HistoryKind::Shallow,
            },
            HistoryTarget {
                state: id("h2"),
                kind: HistoryKind::Shallow,
            },
        ];
        for domain in [
            Domain::ThroughHistory {
                upper: Some(id("P")),
            },
            Domain::State(id("P")),
        ] {
            let entered = ExitEntry {
                domain,
                entry: vec![id("h1"), id("h2")],
                history: history.clone(),
            };
            let shape = entry_shape(&ir, &Oracle::new(&chart), Some(id("P")), &entered);
            assert_eq!(
                shape.is_ok(),
                legal,
                "second default {second}, {:?}: {shape:?}",
                entered.domain
            );
        }
    }
}

/// Every row of the resolved chart against the transcription: its domain (for a domain through
/// history, the one the targets as written give), the shape of its entry set, and, when the set
/// holds no history state, the set itself against statesToEnter. `Ok` counts the sets compared
/// state by state.
fn compare_rows(ir: &ResolvedChart, oracle: &Oracle<'_>) -> Result<usize, String> {
    let mut compared = 0;
    for state in &ir.states {
        for (k, tid) in state.transitions.iter().enumerate() {
            let e = &ir.transitions[tid.index()].exit_entry;
            let row = format!("row {k} of {}", state.id);
            match e.domain {
                Domain::ThroughHistory { upper } => {
                    let written = oracle.domain_as_written(&state.id, k);
                    if written != Some(transcribed_domain(ir, upper)) {
                        return Err(format!("{row}: upper {upper:?}, the text {written:?}"));
                    }
                    entry_shape(ir, oracle, upper, e).map_err(|m| format!("{row}: {m}"))?;
                }
                Domain::Targetless | Domain::Root | Domain::State(_) => {
                    let theirs = oracle
                        .entry_of(&state.id, k)
                        .ok_or_else(|| format!("{row}: no such row in the text"))?;
                    let (mine, below) = match e.domain {
                        Domain::State(d) => (transcribed_domain(ir, Some(d)), Some(d)),
                        Domain::Root => (oracle::Domain::Root, None),
                        _ => (oracle::Domain::None, None),
                    };
                    if mine != theirs.domain {
                        return Err(format!(
                            "{row}: domain {mine:?}, the text {:?}",
                            theirs.domain
                        ));
                    }
                    if mine != oracle::Domain::None {
                        entry_shape(ir, oracle, below, e).map_err(|m| format!("{row}: {m}"))?;
                    }
                    if e.history.is_empty() {
                        let entered = names_of(ir, &e.entry);
                        if entered != theirs.states {
                            return Err(format!(
                                "{row}: enters {entered:?}, the text {:?}",
                                theirs.states
                            ));
                        }
                        compared += 1;
                    }
                }
            }
        }
    }
    Ok(compared)
}

/// The chart's initial entry, each default entry and each history default's entry against the
/// transcription, as [`compare_rows`] compares a row's.
fn compare_defaults(ir: &ResolvedChart, oracle: &Oracle<'_>) -> Result<usize, String> {
    let mut compared = 0;
    let mut against = |what: String,
                       e: &ExitEntry,
                       below: Option<StateId>,
                       theirs: &[String]|
     -> Result<(), String> {
        entry_shape(ir, oracle, below, e).map_err(|m| format!("{what}: {m}"))?;
        if e.history.is_empty() {
            let entered = names_of(ir, &e.entry);
            if entered != theirs {
                return Err(format!("{what}: enters {entered:?}, the text {theirs:?}"));
            }
            compared += 1;
        }
        Ok(())
    };
    let initial = oracle.initial_entry();
    if ir.initial_entry.domain != Domain::Root || initial.domain != oracle::Domain::Root {
        return Err(format!(
            "initial entry domain {:?}",
            ir.initial_entry.domain
        ));
    }
    against(
        "the initial entry".into(),
        &ir.initial_entry,
        None,
        &initial.states,
    )?;
    for (i, state) in ir.states.iter().enumerate() {
        let at = StateId::new(u32::try_from(i).expect("a generated chart is small"));
        match (&state.default_entry, oracle.default_entry(&state.id)) {
            (Some(e), Some(theirs)) => {
                if e.domain != Domain::State(at) {
                    return Err(format!(
                        "default entry of {}: domain {:?}",
                        state.id, e.domain
                    ));
                }
                against(
                    format!("default entry of {}", state.id),
                    e,
                    Some(at),
                    &theirs,
                )?;
            }
            (None, None) => {}
            (mine, theirs) => {
                return Err(format!(
                    "default entry of {}: {mine:?}, the text {theirs:?}",
                    state.id
                ));
            }
        }
        if let Some(default) = &state.history_default {
            let parent = state
                .parent
                .ok_or_else(|| format!("history state {} without a parent", state.id))?;
            let theirs = oracle
                .history_default_entry(&state.id)
                .ok_or_else(|| format!("{} is no history state in the text", state.id))?;
            let what = format!("history default of {}", state.id);
            match &default.entry {
                HistoryDefaultEntry::Stored(stored) => {
                    if stored.domain != Domain::State(parent) {
                        return Err(format!("{what}: domain {:?}", stored.domain));
                    }
                    against(what, stored, Some(parent), &theirs)?;
                }
                HistoryDefaultEntry::ParentsDefault => {
                    let parents = ir.states[parent.index()]
                        .default_entry
                        .as_ref()
                        .ok_or_else(|| format!("{what}: refers to a parent without a default"))?;
                    against(what, parents, Some(parent), &theirs)?;
                }
                HistoryDefaultEntry::SubstitutedChild => {
                    // The parent's first child that is not a history state,
                    // then that child's default entry.
                    let child = ir.states[parent.index()]
                        .children
                        .iter()
                        .copied()
                        .find(|c| !matches!(ir.states[c.index()].kind, StateKind::History(_)))
                        .ok_or_else(|| {
                            format!("{what}: refers to a parent without a child state")
                        })?;
                    let mut entry = vec![child];
                    let mut history = Vec::new();
                    if let Some(of_child) = &ir.states[child.index()].default_entry {
                        entry.extend(of_child.entry.iter().copied());
                        history.extend(of_child.history.iter().cloned());
                    }
                    let read = ExitEntry {
                        domain: Domain::State(parent),
                        entry,
                        history,
                    };
                    against(what, &read, Some(parent), &theirs)?;
                }
            }
        }
    }
    Ok(compared)
}

/// A generated chart and its resolved form, which `resolve` accepts.
fn resolved(chart: &Statechart) -> Result<ResolvedChart, TestCaseError> {
    resolve(chart).map_err(|e| TestCaseError::fail(format!("resolve refused a valid chart: {e}")))
}

/// A copy of `chart` written another way that means the same: each row's event tokens
/// reordered, the first repeated, a token added that another of the list subsumes, joined by
/// other XML white space; its targets and every initial list reordered and repeated; and its
/// guards and every `<if>` and `<elseif>` condition padded at the ends with XML white space.
/// `salt` picks the white space.
fn reformatted(chart: &Statechart, salt: u64) -> Statechart {
    const WHITE: [&str; 5] = [" ", "\t", "\n", "\r", " \r\n\t"];
    let mut turn = salt;
    let mut white = move || {
        turn = turn.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
        WHITE[usize::try_from(turn >> 61).unwrap_or(0) % WHITE.len()]
    };
    fn reorder(list: &mut Vec<CompactString>) {
        if let Some(first) = list.first().cloned() {
            list.reverse();
            list.push(first);
        }
    }
    fn conditions(list: &mut [Action], white: &mut impl FnMut() -> &'static str) {
        for action in list {
            match &mut action.kind {
                ActionKind::If {
                    cond,
                    actions,
                    else_ifs,
                    else_actions,
                } => {
                    *cond = format!("{}{cond}{}", white(), white()).into();
                    conditions(actions, white);
                    for branch in else_ifs.iter_mut() {
                        branch.cond = format!("{}{}{}", white(), branch.cond, white()).into();
                        conditions(&mut branch.actions, white);
                    }
                    if let Some(list) = else_actions {
                        conditions(list, white);
                    }
                }
                ActionKind::Foreach { actions, .. } => conditions(actions, white),
                _ => {}
            }
        }
    }
    let mut copy = chart.clone();
    reorder(&mut copy.initial);
    let mut stack: Vec<&mut State> = copy.states.iter_mut().collect();
    while let Some(state) = stack.pop() {
        reorder(&mut state.initial);
        conditions(&mut state.on_entry, &mut white);
        conditions(&mut state.initial_actions, &mut white);
        conditions(&mut state.on_exit, &mut white);
        for invoke in &mut state.invokes {
            conditions(&mut invoke.finalize, &mut white);
        }
        for t in &mut state.transitions {
            if let Some(event) = &t.event {
                let mut tokens: Vec<String> = event
                    .split([' ', '\t', '\n', '\r'])
                    .filter(|d| !d.is_empty())
                    .map(str::to_owned)
                    .collect();
                if let Some(first) = tokens.first().cloned() {
                    let base = first
                        .strip_suffix(".*")
                        .or_else(|| first.strip_suffix('.'))
                        .unwrap_or(&first);
                    let subsumed = if base == "*" {
                        "anything.at.all".to_owned()
                    } else {
                        format!("{base}.below")
                    };
                    tokens.reverse();
                    tokens.push(first.clone());
                    tokens.push(subsumed);
                }
                let mut joined = String::new();
                for (i, token) in tokens.iter().enumerate() {
                    if i > 0 {
                        joined.push_str(white());
                    }
                    joined.push_str(token);
                }
                t.event = Some(joined.into());
            }
            reorder(&mut t.targets);
            if let Some(guard) = &t.guard {
                t.guard = Some(format!("{}{guard}{}", white(), white()).into());
            }
            conditions(&mut t.actions, &mut white);
        }
        stack.extend(state.children.iter_mut());
    }
    copy
}

/// The most cases of the fingerprint property, whatever `PROPTEST_CASES` asks
/// ([`fingerprints_differ_exactly_when_the_irs_do`] gives the measurements).
#[cfg(feature = "json")]
const FINGERPRINT_CASES: u32 = 7_500;

/// Every leaf of a JSON value with its JSON pointer.
#[cfg(feature = "json")]
fn json_leaves(value: &serde_json::Value, at: String, out: &mut Vec<String>) {
    match value {
        serde_json::Value::Object(map) => {
            for (k, v) in map {
                let k = k.replace('~', "~0").replace('/', "~1");
                json_leaves(v, format!("{at}/{k}"), out);
            }
        }
        serde_json::Value::Array(items) => {
            for (i, v) in items.iter().enumerate() {
                json_leaves(v, format!("{at}/{i}"), out);
            }
        }
        serde_json::Value::Null => {}
        _ => out.push(at),
    }
}

/// Changes the leaf at `pointer`: a string lengthened by one character, a number raised by
/// one, a boolean flipped. Gives the leaf as it was, so the caller can put it back.
#[cfg(feature = "json")]
fn change_leaf(value: &mut serde_json::Value, pointer: &str) -> Option<serde_json::Value> {
    let leaf = value.pointer_mut(pointer)?;
    let changed = match &*leaf {
        serde_json::Value::String(s) => serde_json::Value::String(format!("{s}x")),
        serde_json::Value::Bool(b) => serde_json::Value::Bool(!*b),
        serde_json::Value::Number(n) => match (n.as_u64(), n.as_i64()) {
            (Some(u), _) => serde_json::json!(u.saturating_add(1)),
            (None, Some(i)) => serde_json::json!(i.saturating_add(1)),
            _ => serde_json::json!(n.as_f64().unwrap_or(0.0) + 1.0),
        },
        other => other.clone(),
    };
    Some(std::mem::replace(leaf, changed))
}

/// For every row of every generated chart whose entry set holds no history state, the IR's
/// entry set is statesToEnter of the text, and its domain the text's; every entry set has the
/// shape the rule gives.
#[test]
fn resolve_enters_what_the_algorithm_enters() {
    let mut runner = TestRunner::new(config());
    let result = runner.run(&arb_chart(), |chart| {
        let ir = resolved(&chart)?;
        compare_rows(&ir, &Oracle::new(&chart)).map_err(TestCaseError::fail)?;
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
}

/// The chart's initial entry, each compound or parallel state's default entry and each history
/// state's default entry are what the text enters.
#[test]
fn resolve_enters_the_initial_and_default_entries_the_algorithm_enters() {
    let mut runner = TestRunner::new(config());
    let result = runner.run(&arb_chart(), |chart| {
        let ir = resolved(&chart)?;
        compare_defaults(&ir, &Oracle::new(&chart)).map_err(TestCaseError::fail)?;
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
}

/// The entry ids of a generated chart are the states its IR enters first, each in the initial
/// entry set; the entry ids of each state are its resolved state's initial states, each in that
/// state's default entry set, and only a compound state has any.
#[test]
fn entry_ids_agree_with_the_resolved_entries() {
    let mut runner = TestRunner::new(config());
    let result = runner.run(&arb_chart(), |chart| {
        let ir = resolved(&chart)?;
        let listed = |ids: &[CompactString]| {
            ids.iter()
                .map(CompactString::to_string)
                .collect::<BTreeSet<_>>()
        };
        let named = |at: &[StateId]| names_of(&ir, at).into_iter().collect::<BTreeSet<_>>();
        let first = listed(chart.entry_ids());
        prop_assert!(!first.is_empty(), "the chart enters nothing");
        prop_assert_eq!(&first, &named(&ir.initial));
        let entered = named(&ir.initial_entry.entry);
        prop_assert!(first.is_subset(&entered), "{first:?} not in {entered:?}");
        for state in chart.iter_all_states() {
            let id = &state.id;
            let Some(at) = ir.states.iter().position(|s| s.id == *id) else {
                return Err(TestCaseError::fail(format!("no resolved state {id}")));
            };
            let resolved_state = &ir.states[at];
            let own = listed(state.entry_ids());
            prop_assert_eq!(&own, &named(&resolved_state.initial), "state {}", id);
            prop_assert_eq!(own.is_empty(), state.kind != StateKind::Compound);
            if state.kind == StateKind::Compound {
                let Some(default) = &resolved_state.default_entry else {
                    return Err(TestCaseError::fail(format!("no default entry {id}")));
                };
                let entered = named(&default.entry);
                prop_assert!(own.is_subset(&entered), "{own:?} not in {entered:?}");
            }
        }
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
}

proptest! {
    #![proptest_config(config())]

    /// A chart written another way that means the same resolves to an equal IR with an equal
    /// fingerprint.
    #[test]
    fn reformatting_keeps_the_ir_and_its_fingerprint(chart in arb_chart(), salt in any::<u64>()) {
        let ir = resolved(&chart)?;
        let copy = reformatted(&chart, salt);
        let again = resolved(&copy)?;
        prop_assert_eq!(&again, &ir, "reformatted as {:#?}", copy);
        prop_assert_eq!(again.fingerprint(), ir.fingerprint());
    }

    /// A chart whose state ids are keys that are no NCName, as the JSON and
    /// XState readers keep them, resolves to the IR of the chart it was made
    /// from, but for the ids and the done events named after them:
    /// `resolve`, and the interpreter and the code generator that run on its
    /// IR, hold a state id only to being non-empty, unique and free of XML
    /// white space. The keyed chart reads back from its JSON.
    #[test]
    fn keys_that_are_no_ncnames_resolve_as_the_ids_they_stand_for(
        chart in arb_chart(),
        pick in 0..KEY_PREFIXES.len(),
    ) {
        let ir = resolved(&chart)?;
        let prefix = KEY_PREFIXES[pick];
        let copy = keyed(&chart, prefix);
        let mut again = resolved(&copy)?;
        prop_assert_eq!(again.states.len(), ir.states.len());
        // No event of a generated chart starts with `done.state.` and a key
        // prefix, which no NCName starts with, but the done events `keyed`
        // wrote; a descriptor may have lost the id's trailing `.`.
        let unkeyed = |name: &CompactString| -> CompactString {
            match name
                .strip_prefix("done.state.")
                .and_then(|rest| rest.strip_prefix(prefix))
            {
                Some(rest) => compact_str::format_compact!("done.state.{rest}"),
                None => name.clone(),
            }
        };
        for (state, first) in again.states.iter_mut().zip(&ir.states) {
            prop_assert_eq!(state.id.strip_prefix(prefix), Some(first.id.as_str()));
            state.id.clone_from(&first.id);
        }
        for transition in &mut again.transitions {
            for descriptor in &mut transition.descriptors {
                if let EventDescriptor::Prefix(name) = descriptor {
                    *name = unkeyed(name);
                }
            }
        }
        for list in [&mut again.events, &mut again.internal_events] {
            *list = list.iter().map(&unkeyed).collect();
            list.sort();
        }
        prop_assert_eq!(&again, &ir, "keyed as {:#?}", copy);
        #[cfg(feature = "json")]
        {
            let text = json::to_json_string(&copy).unwrap();
            let back = parse_json(&text)
                .map_err(|e| TestCaseError::fail(format!("parse_json refused the export: {e}\n{text}")))?;
            prop_assert_eq!(&copy, &back, "exported as\n{}", &text);
        }
    }
}

/// What a key that is no NCName starts with: a digit, `-`, `.`, or a colon
/// before the id or after a letter.
const KEY_PREFIXES: [&str; 6] = ["-", ".", "0", "9.", ":", "a:"];

/// `chart` with each state id, each id that names a state in an initial
/// list or a target, and each event token that is the done event of a
/// state, `done.state.<id>`, behind `prefix`. Prefixing keeps the ids
/// distinct and in the same order, and keeps what each descriptor matches.
fn keyed(chart: &Statechart, prefix: &str) -> Statechart {
    fn behind(ids: &mut [CompactString], prefix: &str) {
        for id in ids {
            *id = compact_str::format_compact!("{prefix}{id}");
        }
    }
    let mut ids: BTreeSet<CompactString> = BTreeSet::new();
    let mut stack: Vec<&State> = chart.states.iter().collect();
    while let Some(state) = stack.pop() {
        ids.insert(state.id.clone());
        stack.extend(state.children.iter());
    }
    let done = |token: &str| -> String {
        match token.strip_prefix("done.state.") {
            Some(id) if ids.contains(id) => format!("done.state.{prefix}{id}"),
            _ => token.to_string(),
        }
    };
    let mut copy = chart.clone();
    behind(&mut copy.initial, prefix);
    let mut stack: Vec<&mut State> = copy.states.iter_mut().collect();
    while let Some(state) = stack.pop() {
        state.id = compact_str::format_compact!("{prefix}{}", state.id);
        behind(&mut state.initial, prefix);
        for transition in &mut state.transitions {
            behind(&mut transition.targets, prefix);
            if let Some(event) = &mut transition.event {
                let tokens: Vec<String> = event
                    .split([' ', '\t', '\n', '\r'])
                    .filter(|t| !t.is_empty())
                    .map(done)
                    .collect();
                if tokens.iter().any(|t| t.starts_with("done.state.")) {
                    *event = tokens.join(" ").into();
                }
            }
        }
        stack.extend(state.children.iter_mut());
    }
    copy
}

/// Every copy of a generated IR with one leaf of its chart changed differs from it, and so does
/// its fingerprint, for each copy the unchecked reader reads. Most copies of the whole run read;
/// one chart may have more copies that do not, as a chart made mostly of the names of variants
/// does. Every leaf of each generated chart is changed, one copy per leaf.
///
/// The work of a case grows with the square of its chart's size: each leaf costs a
/// serialization, a read and a fingerprint of the whole IR. In a release build with overflow
/// checks and debug assertions, the property alone took 116 s for 256 cases, and this file took
/// 788 s for 2,000 cases, about 131 minutes projected to 20,000. So the property runs at most
/// [`FINGERPRINT_CASES`] cases, whatever `PROPTEST_CASES` asks, which keeps a run of this file at
/// 20,000 cases within an hour. The budget bounds how many charts are drawn, not what a case
/// checks of its chart.
#[cfg(feature = "json")]
#[test]
fn fingerprints_differ_exactly_when_the_irs_do() {
    let read = std::cell::Cell::new(0usize);
    let unread = std::cell::Cell::new(0usize);
    let base = config();
    let mut runner = TestRunner::new(ProptestConfig {
        cases: base.cases.min(FINGERPRINT_CASES),
        ..base
    });
    let result = runner.run(&arb_chart(), |chart| {
        let ir = resolved(&chart)?;
        let mut envelope = ir
            .to_json()
            .map_err(|e| TestCaseError::fail(e.to_string()))?;
        let fingerprint = ir.fingerprint();
        let mut leaves = Vec::new();
        json_leaves(&envelope["chart"], "/chart".into(), &mut leaves);
        for pointer in &leaves {
            let Some(was) = change_leaf(&mut envelope, pointer) else {
                return Err(TestCaseError::fail(format!("no leaf at {pointer}")));
            };
            let text = serde_json::to_string(&envelope);
            if let Some(leaf) = envelope.pointer_mut(pointer) {
                *leaf = was;
            }
            let text = text.map_err(|e| TestCaseError::fail(e.to_string()))?;
            match ResolvedChart::from_json_unchecked(&text) {
                Ok(other) => {
                    read.set(read.get() + 1);
                    prop_assert_ne!(&other, &ir, "{} changed", pointer);
                    prop_assert_ne!(other.fingerprint(), fingerprint, "{} changed", pointer);
                }
                Err(_) => unread.set(unread.get() + 1),
            }
        }
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    let (read, unread) = (read.get(), unread.get());
    eprintln!("fingerprints_differ_exactly_when_the_irs_do: {read} copies read, {unread} did not");
    assert!(read > unread, "{read} copies read, {unread} did not");
}

/// The first case of `cases` on the fixed seed at which `differs` answers true.
fn first_case(cases: usize, mut differs: impl FnMut(&Statechart) -> bool) -> Option<usize> {
    let config = ProptestConfig {
        cases: u32::try_from(cases).unwrap_or(u32::MAX),
        ..config()
    };
    let mut runner =
        TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
    let strategy = arb_chart();
    (0..cases).find(|case| {
        let chart = strategy
            .new_tree(&mut runner)
            .unwrap_or_else(|e| panic!("case {case}: the generator gave up: {e:?}"))
            .current();
        differs(&chart)
    })
}

/// How many charts a negative control draws.
const CONTROL_CHARTS: usize = 1000;

#[test]
fn the_entry_comparison_notices_an_oracle_that_skips_region_completion() {
    let case = first_case(CONTROL_CHARTS, |chart| {
        let Ok(ir) = resolve(chart) else { return false };
        compare_rows(&ir, &Oracle::new(chart)).is_ok()
            && compare_rows(
                &ir,
                &Oracle::new(chart).with_fault(Fault::SkipRegionCompletion),
            )
            .is_err()
    });
    let case = case.expect("no chart told an oracle that skips region completion");
    eprintln!("found at case {case}");
}

#[test]
fn the_default_entry_comparison_notices_an_oracle_that_ignores_a_declared_initial() {
    let case = first_case(CONTROL_CHARTS, |chart| {
        let Ok(ir) = resolve(chart) else { return false };
        compare_defaults(&ir, &Oracle::new(chart)).is_ok()
            && compare_defaults(
                &ir,
                &Oracle::new(chart).with_fault(Fault::IgnoreDeclaredInitial),
            )
            .is_err()
    });
    let case = case.expect("no chart told an oracle that ignores a declared initial");
    eprintln!("found at case {case}");
}

/// A guard with one character that is not white space changed resolves to another IR with
/// another fingerprint.
#[test]
fn a_changed_guard_moves_the_ir_and_its_fingerprint() {
    let mut guarded = 0;
    let unmoved = first_case(CONTROL_CHARTS, |chart| {
        let mut copy = chart.clone();
        let mut stack: Vec<&mut State> = copy.states.iter_mut().collect();
        let mut changed = false;
        while let Some(state) = stack.pop() {
            if let Some(guard) = state
                .transitions
                .iter_mut()
                .find_map(|t| t.guard.as_mut().filter(|g| !g.trim().is_empty()))
            {
                let text: String = guard
                    .chars()
                    .scan(false, |done, c| {
                        Some(if !*done && !c.is_whitespace() {
                            *done = true;
                            if c == 'Q' { 'R' } else { 'Q' }
                        } else {
                            c
                        })
                    })
                    .collect();
                *guard = text.into();
                changed = true;
                break;
            }
            stack.extend(state.children.iter_mut());
        }
        if !changed {
            return false;
        }
        guarded += 1;
        let (Ok(ir), Ok(other)) = (resolve(chart), resolve(&copy)) else {
            return true;
        };
        other == ir || other.fingerprint() == ir.fingerprint()
    });
    assert_eq!(
        unmoved, None,
        "a changed guard left the IR or its fingerprint as it was"
    );
    assert!(guarded > 0, "no chart of {CONTROL_CHARTS} has a guard");
    eprintln!("{guarded} charts with a changed guard");
}

// ── The whole chart through XML ──────────────────────────────────────────────

/// Every inline content of a chart: of data items, assigns, sends, invocations and done data.
fn inline_texts(chart: &Statechart) -> Vec<CompactString> {
    let mut out = Vec::new();
    let content = |c: &Content, out: &mut Vec<CompactString>| {
        if let Content::Inline(text) = c {
            out.push(text.clone());
        }
    };
    let data = |model: &DataModel, out: &mut Vec<CompactString>| {
        for item in &model.items {
            if let Some(DataValue::Content(text)) = &item.value {
                out.push(text.clone());
            }
        }
    };
    data(&chart.datamodel, &mut out);
    for (action, _) in chart_actions(chart) {
        match &action.kind {
            ActionKind::Assign { value, .. } => content(value, &mut out),
            ActionKind::Send {
                message: SendMessage::Content(c),
                ..
            } => content(c, &mut out),
            _ => {}
        }
    }
    for state in chart.iter_all_states() {
        data(&state.datamodel, &mut out);
        for invoke in &state.invokes {
            if let Some(InvokeSource::Content(c)) = &invoke.source {
                content(c, &mut out);
            }
        }
        if let DoneData::Content(c) = &state.donedata {
            content(c, &mut out);
        }
    }
    out
}

/// Whether a refusal of `to_xml` names what the chart holds that XML cannot carry: a
/// namespace other than SCXML's, a string holding a character XML 1.0 cannot hold, inline
/// content that is not well-formed element content (the chart holds that content), an id or a
/// name that is empty or holds white space or such a character, or actions nested past the
/// reader's bound.
fn refusal_names_what_the_chart_holds(chart: &Statechart, e: &ScxmlError) -> bool {
    let strings = chart_strings(chart);
    let holds = |text: &str| strings.iter().any(|s| s == text);
    match e {
        ScxmlError::InvalidAttribute {
            element: "scxml",
            attribute: "xmlns",
            value,
        } => chart.xmlns != SCXML_NS && *value == chart.xmlns,
        ScxmlError::UnsafeText {
            text,
            fault: TextFault::Character(c),
            ..
        } => chart_gen::outside_xml(*c) && text.contains(*c) && holds(text),
        ScxmlError::UnsafeText {
            text,
            fault: TextFault::NotElementContent,
            ..
        } => inline_texts(chart).iter().any(|t| t == text),
        ScxmlError::UnsafeIdentifier { id, fault, .. } => {
            holds(id)
                && match fault {
                    TextFault::Empty => id.is_empty(),
                    TextFault::Character(c) => {
                        id.contains(*c)
                            && (chart_gen::outside_xml(*c) || matches!(c, ' ' | '\t' | '\n' | '\r'))
                    }
                    _ => false,
                }
        }
        ScxmlError::LimitExceeded { .. } => deepest_action(chart) > XML_ACTION_DEPTH,
        _ => false,
    }
}

/// `to_xml` either refuses a generated chart by the variant that names what the chart holds
/// that XML cannot carry, or writes a document `parse_xml` reads back equal to the chart, and
/// `parse_untrusted` too for a chart `check` accepts. Most charts are written.
#[test]
fn xml_round_trip_keeps_the_whole_chart() {
    let written = std::cell::Cell::new(0usize);
    let refused = std::cell::Cell::new(0usize);
    let mut runner = TestRunner::new(config());
    let result = runner.run(&arb_chart(), |chart| {
        let text = match xml::to_xml(&chart) {
            Ok(text) => text,
            Err(e) => {
                prop_assert!(
                    refusal_names_what_the_chart_holds(&chart, &e),
                    "to_xml refused with {:?}",
                    e
                );
                refused.set(refused.get() + 1);
                return Ok(());
            }
        };
        written.set(written.get() + 1);
        let back = parse_xml(&text).map_err(|e| {
            TestCaseError::fail(format!("parse_xml refused the export: {e}\n{text}"))
        })?;
        prop_assert_eq!(&chart, &back, "exported as\n{}", &text);
        if check(&chart, &InputLimits::default()).is_ok() {
            let again = parse_untrusted(&text, &limits_for(&text)).map_err(|e| {
                TestCaseError::fail(format!(
                    "parse_untrusted refused the export of a chart check accepts: {e}\n{text}"
                ))
            })?;
            prop_assert_eq!(&chart, &again, "exported as\n{}", &text);
        }
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    let (written, refused) = (written.get(), refused.get());
    eprintln!("xml_round_trip_keeps_the_whole_chart: {written} charts written, {refused} refused");
    assert!(
        written > refused,
        "{written} charts written, {refused} refused"
    );
}

/// The span table of a written chart numbers the rows as `resolve` does: the span table orders
/// the `<transition>` elements by their offsets in the text, `resolve` by the places the chart
/// gives them among the children, and both give each transition the same row.
#[test]
fn the_rows_of_a_written_chart_are_the_rows_of_its_span_table() {
    use scxml::parse::xml::{XmlOptions, parse_xml_with};
    let placed = std::cell::Cell::new(0usize);
    let mut runner = TestRunner::new(config());
    let result = runner.run(&arb_chart(), |chart| {
        let Ok(text) = xml::to_xml(&chart) else {
            return Ok(());
        };
        let parsed = parse_xml_with(&text, &XmlOptions::default()).map_err(|e| {
            TestCaseError::fail(format!("parse_xml refused the export: {e}\n{text}"))
        })?;
        let ir = resolve(&parsed.chart)
            .map_err(|e| TestCaseError::fail(format!("resolve refused a valid chart: {e}")))?;
        for row in 0..ir.transitions.len() {
            let id = scxml::TransitionId::new(u32::try_from(row).unwrap_or(u32::MAX));
            let (state, index) = ir
                .transition_origin(id)
                .ok_or_else(|| TestCaseError::fail(format!("row {row} has no origin")))?;
            prop_assert_eq!(
                parsed.spans.transition_of(state, index),
                Some(id),
                "row {} in\n{}",
                row,
                &text
            );
        }
        fn places(state: &State) -> bool {
            state.transitions.iter().any(|t| t.children_before > 0)
                || state.children.iter().any(places)
        }
        if chart.states.iter().any(places) {
            placed.set(placed.get() + 1);
        }
        Ok(())
    });
    if let Err(e) = result {
        panic!("{e}");
    }
    assert!(
        placed.get() > 0,
        "no generated chart placed a transition after a child"
    );
}

#[test]
fn the_xml_round_trip_refuses_a_control_character_by_name() {
    let mut s = State::atomic("s");
    s.on_exit.push(Action::raise("\0"));
    let chart = Statechart::new("s", vec![s]);
    let e = xml::to_xml(&chart).expect_err("XML cannot hold U+0000");
    assert!(
        matches!(
            &e,
            ScxmlError::UnsafeText {
                context: Field::RaiseEvent,
                fault: TextFault::Character('\0'),
                ..
            }
        ),
        "{e:?}"
    );
    assert!(refusal_names_what_the_chart_holds(&chart, &e));
}

#[test]
fn the_xml_round_trip_refuses_a_noncharacter_in_a_script_by_name() {
    let mut s = State::atomic("s");
    s.on_entry.push(Action::script("a\t\u{FFFE}"));
    let chart = Statechart::new("s", vec![s]);
    let e = xml::to_xml(&chart).expect_err("XML cannot hold U+FFFE");
    assert!(
        matches!(
            &e,
            ScxmlError::UnsafeText {
                context: Field::ScriptContent,
                fault: TextFault::Character('\u{FFFE}'),
                ..
            }
        ),
        "{e:?}"
    );
    assert!(refusal_names_what_the_chart_holds(&chart, &e));
}

proptest! {
    #![proptest_config(config())]

    /// `parse_json` reads the export back equal to the chart, and so does
    /// `parse_json_untrusted` for a chart `check` accepts.
    #[cfg(feature = "json")]
    #[test]
    fn json_round_trip_keeps_the_whole_chart(chart in arb_chart()) {
        let text = json::to_json_string(&chart).unwrap();
        let back = parse_json(&text)
            .map_err(|e| TestCaseError::fail(format!("parse_json refused the export: {e}\n{text}")))?;
        prop_assert_eq!(&chart, &back, "exported as\n{}", &text);
        if check(&chart, &InputLimits::default()).is_ok() {
            let again = parse_json_untrusted(&text, &limits_for(&text)).map_err(|e| {
                TestCaseError::fail(format!("parse_json_untrusted refused the export of a chart check accepts: {e}\n{text}"))
            })?;
            prop_assert_eq!(&chart, &again, "exported as\n{}", &text);
        }
    }

    #[test]
    fn flatten_count_matches_state_count(chart in arb_linear_chart(100)) {
        let (states, transitions) = flatten::flatten(&chart);
        prop_assert_eq!(states.len(), chart.states.len());
        // Linear chain: n-1 transitions (final has none).
        let expected_transitions: usize = chart
            .states
            .iter()
            .map(|s| s.transitions.len())
            .sum();
        prop_assert_eq!(transitions.len(), expected_transitions);
    }

    #[test]
    fn initial_state_always_in_flat_states(chart in arb_linear_chart(50)) {
        let (states, _) = flatten::flatten(&chart);
        prop_assert!(
            states.iter().any(|s| chart.initial.first() == Some(&s.id) && s.initial),
            "initial state not found or not marked initial in flat output"
        );
    }
}
