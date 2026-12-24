//! The rules behind `validate` and `validate_all`: one implementation, the
//! same first error, a bounded list, and the conflict, descendant and
//! reachability rules as the standard has them.

#![cfg(all(feature = "validate", feature = "xml"))]

use scxml::model::{Action, HistoryKind, State, Statechart, Transition};
use scxml::{ScxmlError, TransitionType, parse_xml, validate, validate_all};

// ── Helpers ────────────────────────────────────────────────────────────────────

fn atomic(id: &str, transitions: Vec<Transition>) -> State {
    let mut s = State::atomic(id);
    s.transitions = transitions;
    s
}

fn wrap(body: &str, initial: &str) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    )
}

/// The conflict of the second row of `state` with the first on `event`,
/// without a delay.
fn conflict(state: &str, event: &str) -> ScxmlError {
    ScxmlError::ConflictingTransitions {
        state: state.into(),
        transition: 1,
        event: Some(scxml::EventDescriptor::Prefix(event.into())),
        delay: None,
    }
}

/// A chart nested `levels` deep: `n0 > n1 > ... > leaf`, with the leaf
/// leading to a final state.
fn nested(levels: usize) -> Statechart {
    let mut inner = atomic("leaf", vec![Transition::new("go", "done")]);
    for i in (0..levels).rev() {
        let id = format!("n{i}");
        let child_id = inner.id.clone();
        inner = State::compound(id, child_id, vec![inner]);
    }
    Statechart::new("n0", vec![inner, State::final_state("done")])
}

/// A compound state `p` over the regions of a parallel state `q`, whose two
/// regions `r1` and `r2` hold `a1`, `a2` and `b1`, `b2`, then a final
/// state `f`; each leaf moves to `f`.
fn regions() -> Vec<State> {
    let leaf = |id: &str| atomic(id, vec![Transition::new("go", "f")]);
    let r1 = State::compound("r1", "a1", vec![leaf("a1"), leaf("a2")]);
    let r2 = State::compound("r2", "b1", vec![leaf("b1"), leaf("b2")]);
    let q = State::parallel("q", vec![r1, r2]);
    vec![State::compound("p", "q", vec![q]), State::final_state("f")]
}

/// A compound state `p` holding the history state `h` (made by `shape`) and
/// the atomic `x`, and a final `f` beside `p`.
fn with_history(shape: impl FnOnce(&mut State)) -> Statechart {
    let mut h = State::history("h", HistoryKind::Shallow);
    h.transitions.push(Transition::eventless("x"));
    shape(&mut h);
    let x = atomic("x", vec![Transition::new("go", "f")]);
    Statechart::new(
        "p",
        vec![
            State::compound("p", "x", vec![x, h]),
            State::final_state("f"),
        ],
    )
}

/// One chart per structural rule, each with that one fault, and the error
/// `validate`, `validate_all` and `resolve` return for it.
fn structural_faults() -> Vec<(&'static str, Statechart)> {
    structural_cases()
        .into_iter()
        .map(|(name, chart, _)| (name, chart))
        .collect()
}

fn structural_cases() -> Vec<(&'static str, Statechart, ScxmlError)> {
    let id = |s: &str| s.to_string();
    let not_allowed = |state: &str, element: &'static str| ScxmlError::ContentNotAllowed {
        state: id(state),
        element,
    };
    let leaf = |name: &str| atomic(name, vec![Transition::new("go", "f")]);
    let mut cases = Vec::new();
    cases.push((
        "empty id",
        Statechart::new(
            "a",
            vec![
                atomic(
                    "a",
                    vec![Transition::new("go", ""), Transition::new("end", "f")],
                ),
                atomic("", vec![Transition::new("go", "f")]),
                State::final_state("f"),
            ],
        ),
        ScxmlError::EmptyStateId { index: 1 },
    ));
    cases.push((
        "unknown state initial",
        Statechart::new(
            "p",
            vec![
                State::compound("p", "nowhere", vec![leaf("a")]),
                State::final_state("f"),
            ],
        ),
        ScxmlError::UnknownInitial {
            state: id("p"),
            initial: id("nowhere"),
        },
    ));
    cases.push((
        "initial not a descendant",
        Statechart::new(
            "p",
            vec![
                State::compound("p", "f", vec![leaf("a")]),
                State::final_state("f"),
            ],
        ),
        ScxmlError::InitialNotDescendant {
            state: id("p"),
            initial: id("f"),
        },
    ));
    cases.push((
        "illegal chart initial set",
        Statechart::new("a", vec![leaf("a"), leaf("b"), State::final_state("f")])
            .with_initial(vec!["a", "b"]),
        ScxmlError::IllegalInitialSet {
            state: None,
            first: id("a"),
            second: id("b"),
        },
    ));
    cases.push((
        "illegal state initial set",
        Statechart::new("p", {
            let mut states = regions();
            states[0].initial = vec!["a2".into(), "a1".into()];
            states
        }),
        ScxmlError::IllegalInitialSet {
            state: Some(id("p")),
            first: id("a2"),
            second: id("a1"),
        },
    ));
    cases.push((
        "illegal target set",
        Statechart::new("s", {
            let mut s = atomic("s", vec![]);
            let mut t = Transition::new("go", "a1");
            t.targets = vec!["a1".into(), "b1".into(), "a2".into()];
            s.transitions.push(t);
            let mut states = regions();
            states.insert(0, s);
            states
        }),
        ScxmlError::IllegalTargetSet {
            state: id("s"),
            transition: 0,
            first: id("a1"),
            second: id("a2"),
        },
    ));
    cases.push((
        "children of a final state",
        Statechart::new("a", {
            let mut f = State::final_state("f");
            f.children.push(State::final_state("g"));
            vec![leaf("a"), f]
        }),
        ScxmlError::ChildrenNotAllowed(id("f")),
    ));
    cases.push((
        "children of a history state",
        with_history(|h| h.children.push(State::final_state("c"))),
        ScxmlError::ChildrenNotAllowed(id("h")),
    ));
    cases.push((
        "initial on an atomic state",
        Statechart::new("a", {
            let mut a = leaf("a");
            a.initial = vec!["f".into()];
            vec![a, State::final_state("f")]
        }),
        ScxmlError::InitialNotAllowed(id("a")),
    ));
    cases.push((
        "initial on a parallel state",
        Statechart::new("p", {
            let mut states = regions();
            states[0].children[0].initial = vec!["r1".into()];
            states
        }),
        ScxmlError::InitialNotAllowed(id("q")),
    ));
    cases.push((
        "initial content on an atomic state",
        Statechart::new("a", {
            let mut a = leaf("a");
            a.initial_actions.push(Action::raise("e"));
            vec![a, State::final_state("f")]
        }),
        ScxmlError::InitialNotAllowed(id("a")),
    ));
    cases.push((
        "initial content beside an empty initial list",
        Statechart::new("p", {
            let mut p = State::compound("p", "a", vec![leaf("a")]);
            p.initial = Vec::new();
            p.initial_actions.push(Action::raise("e"));
            vec![p, State::final_state("f")]
        }),
        ScxmlError::InitialActionsWithoutTarget(id("p")),
    ));
    cases.push((
        "entry actions on a history state",
        with_history(|h| h.on_entry.push(Action::raise("e"))),
        ScxmlError::HistoryHasActions(id("h")),
    ));
    cases.push((
        "invoke on a final state",
        Statechart::new("a", {
            let mut f = State::final_state("f");
            f.invokes.push(scxml::Invoke::new());
            vec![leaf("a"), f]
        }),
        not_allowed("f", "invoke"),
    ));
    cases.push((
        "invoke on a history state",
        with_history(|h| h.invokes.push(scxml::Invoke::new())),
        not_allowed("h", "invoke"),
    ));
    cases.push((
        "done data on a compound state",
        Statechart::new("p", {
            let mut states = regions();
            states[0].donedata = scxml::DoneData::Content(scxml::Content::Expr("1".into()));
            states
        }),
        not_allowed("p", "donedata"),
    ));
    cases.push((
        "data model on a final state",
        Statechart::new("a", {
            let mut f = State::final_state("f");
            f.datamodel.items.push(scxml::DataItem::new("d"));
            vec![leaf("a"), f]
        }),
        not_allowed("f", "datamodel"),
    ));
    cases.push((
        "history with two transitions",
        with_history(|h| h.transitions.push(Transition::eventless("x"))),
        ScxmlError::HistorySeveralTransitions(id("h")),
    ));
    cases.push((
        "history with a conditional transition",
        with_history(|h| h.transitions[0].guard = Some("ok".into())),
        ScxmlError::HistoryTransitionConditional(id("h")),
    ));
    cases.push((
        "history default without a target",
        with_history(|h| h.transitions[0].targets.clear()),
        ScxmlError::HistoryTransitionWithoutTarget(id("h")),
    ));
    cases.push((
        "history default outside its parent",
        with_history(|h| h.transitions[0].targets = vec!["f".into()]),
        ScxmlError::HistoryTargetOutsideParent {
            state: id("h"),
            target: id("f"),
        },
    ));
    cases
}

/// One invalid chart per rule, and several that break two rules.
fn invalid_corpus() -> Vec<(&'static str, Statechart)> {
    let mut corpus: Vec<(&'static str, Statechart)> = Vec::new();

    corpus.push((
        "duplicate id",
        Statechart::new(
            "a",
            vec![
                atomic("a", vec![Transition::new("go", "a")]),
                atomic("a", vec![Transition::new("go", "a")]),
            ],
        ),
    ));
    corpus.push((
        "chart initial missing",
        Statechart::new("nowhere", vec![State::final_state("a")]),
    ));
    corpus.push(("depth limit", nested(scxml::DEFAULT_MAX_DEPTH + 2)));
    corpus.push((
        "final with transitions",
        Statechart::new("f", {
            let mut f = State::final_state("f");
            f.transitions.push(Transition::new("go", "f"));
            vec![f]
        }),
    ));
    corpus.push((
        "compound without initial",
        Statechart::new("p", {
            let mut p = State::compound("p", "x", vec![atomic("a", vec![])]);
            p.initial.clear();
            p.children.clear();
            vec![p]
        }),
    ));
    corpus.push((
        "compound with only a history child",
        Statechart::new("p", {
            let mut p = State::compound("p", "x", vec![State::history("h", HistoryKind::Shallow)]);
            p.initial.clear();
            p.transitions.push(Transition::new("go", "p"));
            vec![p]
        }),
    ));
    corpus.push((
        "parallel without a region",
        Statechart::new("p", {
            let mut p = State::parallel("p", vec![State::history("h", HistoryKind::Shallow)]);
            p.transitions.push(Transition::new("go", "p"));
            vec![p]
        }),
    ));
    corpus.push((
        "orphan history",
        Statechart::new(
            "a",
            vec![
                atomic("a", vec![Transition::new("go", "a")]),
                State::history("h", HistoryKind::Deep),
            ],
        ),
    ));
    corpus.push((
        "atomic with children",
        Statechart::new("a", {
            let mut a = atomic("a", vec![Transition::new("go", "b")]);
            a.children.push(State::final_state("b"));
            vec![a]
        }),
    ));
    corpus.push((
        "unknown target",
        Statechart::new(
            "a",
            vec![atomic("a", vec![Transition::new("go", "missing")])],
        ),
    ));
    corpus.push((
        "unreachable",
        Statechart::new(
            "a",
            vec![
                atomic("a", vec![Transition::new("go", "end")]),
                atomic("orphan", vec![Transition::new("go", "end")]),
                State::final_state("end"),
            ],
        ),
    ));
    corpus.push((
        "deadlock",
        Statechart::new(
            "a",
            vec![
                atomic("a", vec![Transition::new("go", "b")]),
                atomic("b", vec![]),
            ],
        ),
    ));
    corpus.push((
        "bad delay",
        Statechart::new("a", {
            let mut t = Transition::new("go", "f");
            t.delay = Some("10s".into());
            vec![atomic("a", vec![t]), State::final_state("f")]
        }),
    ));
    corpus.push((
        "internal target outside",
        Statechart::new("p", {
            let mut t = Transition::new("go", "f");
            t.transition_type = TransitionType::Internal;
            let mut p = State::compound("p", "c", vec![atomic("c", vec![])]);
            p.transitions.push(t);
            vec![p, State::final_state("f")]
        }),
    ));
    corpus.push((
        "quorum zero",
        Statechart::new("a", {
            let mut t = Transition::new("go", "f");
            t.quorum = Some(0);
            vec![atomic("a", vec![t]), State::final_state("f")]
        }),
    ));
    corpus.push((
        "conflict",
        Statechart::new(
            "a",
            vec![
                atomic(
                    "a",
                    vec![Transition::new("go", "f"), Transition::new("go", "g")],
                ),
                State::final_state("f"),
                State::final_state("g"),
            ],
        ),
    ));

    // Two rules at once.
    corpus.push((
        "duplicate id and unknown target",
        Statechart::new(
            "a",
            vec![
                atomic("a", vec![Transition::new("go", "missing")]),
                atomic("a", vec![Transition::new("go", "a")]),
            ],
        ),
    ));
    corpus.push((
        "unknown target and deadlock",
        Statechart::new(
            "a",
            vec![
                atomic(
                    "a",
                    vec![Transition::new("go", "b"), Transition::new("x", "nope")],
                ),
                atomic("b", vec![]),
            ],
        ),
    ));
    corpus.push((
        "bad delay and quorum zero",
        Statechart::new("a", {
            let mut t = Transition::new("go", "f");
            t.delay = Some("soon".into());
            t.quorum = Some(0);
            vec![atomic("a", vec![t]), State::final_state("f")]
        }),
    ));
    corpus.push((
        "deadlock and conflict",
        Statechart::new(
            "a",
            vec![
                atomic(
                    "a",
                    vec![Transition::new("go", "b"), Transition::new("go", "b")],
                ),
                atomic("b", vec![]),
            ],
        ),
    ));
    for (name, chart) in structural_faults() {
        corpus.push((name, chart));
    }
    corpus.push((
        "final with transitions and a zero quorum",
        Statechart::new("a", {
            let mut go = Transition::new("go", "f");
            go.quorum = Some(0);
            let a = atomic("a", vec![go]);
            let mut f = State::final_state("f");
            f.transitions.push(Transition::new("back", "a"));
            vec![a, f]
        }),
    ));
    corpus
}

// ── One implementation ─────────────────────────────────────────────────────────

#[test]
fn validate_and_validate_all_agree_on_the_first_error() {
    for (name, chart) in invalid_corpus() {
        let first = match validate(&chart) {
            Err(e) => e,
            Ok(()) => panic!("{name}: validate accepted an invalid chart"),
        };
        let all = validate_all(&chart);
        assert!(!all.is_empty(), "{name}: validate_all found nothing");
        assert_eq!(first, all[0], "{name}: first errors differ");
    }
}

/// The entries of the corpus whose first `validate` error is one of the
/// structural checks, which `resolve` runs first.
const STRUCTURAL_ENTRIES: &[&str] = &[
    "empty id",
    "duplicate id",
    "chart initial missing",
    "depth limit",
    "final with transitions",
    "compound without initial",
    "compound with only a history child",
    "parallel without a region",
    "orphan history",
    "atomic with children",
    "unknown target",
    "duplicate id and unknown target",
    "unknown target and deadlock",
    "final with transitions and a zero quorum",
    "unknown state initial",
    "initial not a descendant",
    "illegal chart initial set",
    "illegal state initial set",
    "illegal target set",
    "children of a final state",
    "children of a history state",
    "initial on an atomic state",
    "initial on a parallel state",
    "initial content on an atomic state",
    "initial content beside an empty initial list",
    "entry actions on a history state",
    "invoke on a final state",
    "invoke on a history state",
    "done data on a compound state",
    "data model on a final state",
    "history with two transitions",
    "history with a conditional transition",
    "history default without a target",
    "history default outside its parent",
];

#[test]
fn the_structural_pass_refuses_by_name() {
    for (name, chart, expected) in structural_cases() {
        assert_eq!(validate(&chart), Err(expected.clone()), "{name}");
        assert_eq!(validate_all(&chart).first(), Some(&expected), "{name}");
        assert_eq!(
            scxml::validate::structural::validate_structure(&chart),
            Err(expected.clone()),
            "{name}"
        );
        assert_eq!(scxml::resolve(&chart).err(), Some(expected), "{name}");
    }
    // The rules that the corpus above shares with the reader, from a document.
    let read = |body: &str, initial: &str| parse_xml(&wrap(body, initial)).unwrap();
    assert_eq!(
        validate(&read(
            r#"<state id="p" initial="nowhere"><state id="a"><transition event="go" target="f"/></state></state><final id="f"/>"#,
            "p"
        )),
        Err(ScxmlError::UnknownInitial {
            state: "p".into(),
            initial: "nowhere".into(),
        })
    );
    assert_eq!(
        validate(&read(
            r#"<state id="a"><transition event="go" target="f"/></state><final id="f"><donedata><content expr="1"/></donedata></final><state id="b"><donedata><content expr="1"/></donedata><transition event="go" target="f"/></state>"#,
            "a"
        )),
        Err(ScxmlError::ContentNotAllowed {
            state: "b".into(),
            element: "donedata",
        })
    );
}

#[cfg(feature = "json")]
#[test]
fn initial_actions_without_an_initial_target_are_refused_from_every_reader() {
    let (_, chart, expected) = structural_cases()
        .into_iter()
        .find(|(name, ..)| *name == "initial content beside an empty initial list")
        .unwrap();
    // The JSON readers read the shape, and validation refuses it.
    let json = serde_json::to_string(&chart).unwrap();
    assert_eq!(
        validate(&scxml::parse_json(&json).unwrap()),
        Err(expected.clone())
    );
    let limits = scxml::sanitize::InputLimits::default();
    assert_eq!(
        scxml::sanitize::parse_json_untrusted(&json, &limits),
        Err(expected)
    );
    // In XML the actions stand in the transition of `<initial>`, which the
    // reader refuses without a target.
    let xml = wrap(
        r#"<state id="p"><initial><transition><raise event="e"/></transition></initial><state id="a"><transition event="go" target="f"/></state></state><final id="f"/>"#,
        "p",
    );
    assert_eq!(
        parse_xml(&xml),
        Err(ScxmlError::MissingAttribute {
            element: "transition",
            attribute: "target",
        })
    );
}

#[test]
fn legal_sets_are_accepted_across_regions() {
    // Every leaf is reachable whatever the initial list names.
    let chart = |initial: &str, targets: &str| {
        parse_xml(&wrap(
            &format!(
                r#"<state id="p" initial="{initial}">
  <parallel id="q">
    <state id="r1">
      <state id="a1"><transition event="t" target="{targets}"/><transition event="n" target="a2"/></state>
      <state id="a2"><transition event="n" target="a1"/><transition event="done" target="f"/></state>
    </state>
    <state id="r2">
      <state id="b1"><transition event="n" target="b2"/></state>
      <state id="b2"><transition event="n" target="b1"/></state>
    </state>
  </parallel>
</state>
<final id="f"/>"#
            ),
            "p",
        ))
        .unwrap()
    };
    // One target per region, in any order, a repeated id once.
    for (initial, targets) in [("a2 b2", "a2 b2"), ("b2 a2", "b1 a1 b1"), ("q", "p")] {
        let c = chart(initial, targets);
        assert_eq!(validate(&c), Ok(()), "{initial} / {targets}");
        assert!(scxml::resolve(&c).is_ok(), "{initial} / {targets}");
    }
    // Two states of one region are refused, and so is a target beside its
    // own ancestor, which no legal state specification holds.
    assert_eq!(
        validate(&chart("a1 a2", "a1")),
        Err(ScxmlError::IllegalInitialSet {
            state: Some("p".into()),
            first: "a1".into(),
            second: "a2".into(),
        })
    );
    assert_eq!(
        validate(&chart("q", "r1 a1")),
        Err(ScxmlError::IllegalTargetSet {
            state: "a1".into(),
            transition: 0,
            first: "r1".into(),
            second: "a1".into(),
        })
    );
    // Two top-level states as the chart's list.
    let top = parse_xml(&wrap(
        r#"<state id="a"><transition event="go" target="f"/></state><state id="b"><transition event="go" target="f"/></state><final id="f"/>"#,
        "a b",
    ))
    .unwrap();
    assert_eq!(
        validate(&top),
        Err(ScxmlError::IllegalInitialSet {
            state: None,
            first: "a".into(),
            second: "b".into(),
        })
    );
}

/// The body of a chart with the parallel state `P` of the regions `r1`
/// (`a`, `b`) and `r2` (`x`, `y`), each entered at its first state, and
/// `s`, whose row on `go` names `targets`; `P` goes back to `s` on `out`.
/// `wrap_p` places `P` in the chart: it is given the text of `P` and
/// returns the text that stands for it.
fn beside_p(targets: &str, wrap_p: impl FnOnce(&str) -> String) -> String {
    let p = r#"<parallel id="P"><transition event="out" target="s"/>
  <state id="r1"><state id="a"><transition event="n1" target="b"/></state><state id="b"><transition event="n1" target="a"/></state></state>
  <state id="r2"><state id="x"><transition event="n2" target="y"/></state><state id="y"><transition event="n2" target="x"/></state></state>
</parallel>"#;
    format!(
        r#"<state id="s"><transition event="go" target="{targets}"/></state>{}"#,
        wrap_p(p)
    )
}

/// [`beside_p`] read, with `P` at the top level and the chart entered at
/// `initial`.
fn chart_beside_p(initial: &str, targets: &str) -> Statechart {
    parse_xml(&wrap(&beside_p(targets, str::to_owned), initial)).unwrap()
}

fn target_set(state: &str, first: &str, second: &str) -> ScxmlError {
    ScxmlError::IllegalTargetSet {
        state: state.into(),
        transition: 0,
        first: first.into(),
        second: second.into(),
    }
}

#[test]
fn a_target_beside_its_own_ancestor_is_refused() {
    // A legal state specification holds no state that is an ancestor of
    // another (W3C SCXML 3.11), whatever the kind of the ancestor and the
    // order the list is written in; the pair is reported in that order.
    for (targets, first, second) in [
        ("y P", "y", "P"),
        ("P y", "P", "y"),
        ("a y P", "a", "P"),
        ("r2 y", "r2", "y"),
        ("y r2", "y", "r2"),
    ] {
        let chart = chart_beside_p("s", targets);
        let expected = target_set("s", first, second);
        assert_eq!(validate(&chart), Err(expected.clone()), "{targets}");
        assert_eq!(validate_all(&chart), vec![expected.clone()], "{targets}");
        assert_eq!(scxml::resolve(&chart).map(drop), Err(expected), "{targets}");
    }
    // With `P` a region of a parallel state, the common ancestor of `y` and
    // `P` is that parallel state: the pair is still refused as an ancestor
    // and its descendant.
    let nested = parse_xml(&wrap(
        &beside_p("y P", |p| {
            format!(
                r#"<parallel id="G">{p}<state id="r3"><state id="z"><transition event="n3" target="z"/></state></state></parallel>"#
            )
        }),
        "s",
    ))
    .unwrap();
    assert_eq!(validate(&nested), Err(target_set("s", "y", "P")));
    // A list of one target in each region is legal, and so is the parallel
    // state alone.
    for targets in ["a y", "y a", "P"] {
        let chart = chart_beside_p("s", targets);
        assert_eq!(validate(&chart), Ok(()), "{targets}");
        assert!(scxml::resolve(&chart).is_ok(), "{targets}");
    }
}

#[test]
fn an_initial_list_beside_its_own_ancestor_is_refused() {
    assert_eq!(
        validate(&chart_beside_p("P y", "a")),
        Err(ScxmlError::IllegalInitialSet {
            state: None,
            first: "P".into(),
            second: "y".into(),
        })
    );
    let within = parse_xml(&wrap(
        &beside_p("a", |p| {
            format!(r#"<state id="c" initial="P y">{p}</state>"#)
        }),
        "s",
    ))
    .unwrap();
    assert_eq!(
        validate(&within),
        Err(ScxmlError::IllegalInitialSet {
            state: Some("c".into()),
            first: "P".into(),
            second: "y".into(),
        })
    );
}

#[test]
fn a_history_default_beside_its_own_ancestor_is_refused() {
    let chart = parse_xml(&wrap(
        &beside_p("h", |p| {
            format!(
                r#"<state id="c" initial="P"><history id="h" type="deep"><transition target="y P"/></history>{p}</state>"#
            )
        }),
        "s",
    ))
    .unwrap();
    assert_eq!(validate(&chart), Err(target_set("h", "y", "P")));
}

#[test]
fn a_state_beside_a_history_state_inside_it_is_refused() {
    // A transition into a history state is a transition into states of its
    // parent, so a list that holds the history state and the parent, or
    // any state above the parent, holds a state and states below it.
    let chart = parse_xml(&wrap(
        r#"<state id="o"><transition event="go" target="c h"/></state>
<state id="c" initial="c1"><history id="h"><transition target="c1"/></history><transition event="out" target="o"/>
  <state id="c1"><transition event="n" target="c2"/></state><state id="c2"><transition event="n" target="c1"/></state>
</state>"#,
        "o",
    ))
    .unwrap();
    assert_eq!(validate(&chart), Err(target_set("o", "c", "h")));
    let regions = parse_xml(&wrap(
        &beside_p("P h2", |p| {
            p.replace(
                r#"<state id="r2">"#,
                r#"<state id="r2"><history id="h2"><transition target="x"/></history>"#,
            )
        }),
        "s",
    ))
    .unwrap();
    assert_eq!(validate(&regions), Err(target_set("s", "P", "h2")));
}

/// [`beside_p`] read, with `P` the one child of the compound state `c`
/// beside the deep history state `h` of `c`, which defaults to `a`, and
/// the chart entered at `s`.
fn chart_in_c(targets: &str) -> Statechart {
    parse_xml(&wrap(
        &beside_p(targets, |p| {
            format!(
                r#"<state id="c" initial="P"><history id="h" type="deep"><transition target="a"/></history>{p}</state>"#
            )
        }),
        "s",
    ))
    .unwrap()
}

/// [`beside_p`] read, with `history` written as the first child of `P`
/// and the chart entered at `s`.
fn chart_with_history_of_p(targets: &str, history: &str) -> Statechart {
    parse_xml(&wrap(
        &beside_p(targets, |p| {
            p.replacen(
                r#"<parallel id="P">"#,
                &format!(r#"<parallel id="P">{history}"#),
                1,
            )
        }),
        "s",
    ))
    .unwrap()
}

/// [`beside_p`] read, with `history` written as the first child of the
/// region `r2` and the chart entered at `s`.
fn chart_with_history_of_r2(targets: &str, history: &str) -> Statechart {
    parse_xml(&wrap(
        &beside_p(targets, |p| {
            p.replacen(
                r#"<state id="r2">"#,
                &format!(r#"<state id="r2">{history}"#),
                1,
            )
        }),
        "s",
    ))
    .unwrap()
}

/// `chart` refused as `expected` by `validate`, `validate_all` and
/// `resolve`.
fn refused_three_ways(chart: &Statechart, expected: &ScxmlError, what: &str) {
    assert_eq!(validate(chart), Err(expected.clone()), "{what}");
    assert_eq!(validate_all(chart), vec![expected.clone()], "{what}");
    assert_eq!(
        scxml::resolve(chart).map(drop),
        Err(expected.clone()),
        "{what}"
    );
}

/// `chart` admitted by `validate` and by `resolve`.
fn admitted(chart: &Statechart, what: &str) {
    assert_eq!(validate(chart), Ok(()), "{what}");
    assert!(scxml::resolve(chart).is_ok(), "{what}");
}

#[test]
fn a_history_state_beside_a_state_inside_its_parent_is_refused() {
    // A transition into a history state behaves as if it had taken what
    // the history state restores as its target (W3C SCXML 3.10). Beside a
    // state inside its parent that some record does not agree with, the
    // list is no legal state specification in that run (3.11). Here `h`, a
    // deep history of `c`, may restore `a` and `x`, which `y` cannot stand
    // beside, in either written order.
    for (targets, first, second) in [("h y", "h", "y"), ("y h", "y", "h")] {
        refused_three_ways(
            &chart_in_c(targets),
            &target_set("s", first, second),
            targets,
        );
    }
    // A shallow history of a compound state of two children records either
    // child: beside one of them, or beside a state below one.
    let shallow = r#"<history id="hr"><transition target="x"/></history>"#;
    for (targets, first, second) in [("hr y", "hr", "y"), ("y hr", "y", "hr")] {
        refused_three_ways(
            &chart_with_history_of_r2(targets, shallow),
            &target_set("s", first, second),
            targets,
        );
    }
    let below = parse_xml(&wrap(
        r#"<state id="s"><transition event="go" target="hc d1"/><transition event="side" target="d"/></state>
<state id="c" initial="b"><history id="hc"><transition target="b"/></history><transition event="out" target="s"/>
  <state id="b"><transition event="n" target="d"/></state>
  <state id="d" initial="d1"><state id="d1"><transition event="n" target="d2"/></state><state id="d2"><transition event="n" target="b"/></state></state>
</state>"#,
        "s",
    ))
    .unwrap();
    refused_three_ways(&below, &target_set("s", "hc", "d1"), "hc d1");
    // A shallow history of a parallel state records every region, which a
    // state below a region cannot stand beside.
    refused_three_ways(
        &chart_with_history_of_p("hp y", r#"<history id="hp"/>"#),
        &target_set("s", "hp", "y"),
        "shallow hp y",
    );
    // A deep history records a state below a state that is not atomic, and
    // a record may run through the other child of the region of `y`.
    let deep = r#"<history id="hp" type="deep"/>"#;
    refused_three_ways(
        &chart_with_history_of_p("hp r2", deep),
        &target_set("s", "hp", "r2"),
        "deep hp r2",
    );
    refused_three_ways(
        &chart_with_history_of_p("hp y", deep),
        &target_set("s", "hp", "y"),
        "deep hp y",
    );
}

#[test]
fn a_history_state_beside_a_state_inside_its_parent_is_refused_in_initial_lists_and_defaults() {
    // A compound state's initial list.
    let within = parse_xml(&wrap(
        &beside_p("c", |p| {
            format!(
                r#"<state id="c" initial="h y"><history id="h" type="deep"><transition target="a"/></history>{p}</state>"#
            )
        }),
        "s",
    ))
    .unwrap();
    assert_eq!(
        validate(&within),
        Err(ScxmlError::IllegalInitialSet {
            state: Some("c".into()),
            first: "h".into(),
            second: "y".into(),
        })
    );
    // The chart's initial list is taken only by the first entry, before
    // any record is written: `h` stands for its default `a`, which `y`
    // stands beside, so the same list is admitted there.
    let chart_initial = parse_xml(&wrap(
        &beside_p("c", |p| {
            format!(
                r#"<state id="c" initial="P"><history id="h" type="deep"><transition target="a"/></history>{p}</state>"#
            )
        }),
        "y h",
    ))
    .unwrap();
    assert_eq!(validate(&chart_initial), Ok(()));
    assert_eq!(scxml::resolve(&chart_initial).map(drop), Ok(()));
    // A deep history default that names a shallow history of the region
    // `r2` beside `y`, a child of `r2` the record may not hold.
    let default = parse_xml(&wrap(
        &beside_p("hc", |p| {
            let p = p.replacen(
                r#"<state id="r2">"#,
                r#"<state id="r2"><history id="hr"><transition target="x"/></history>"#,
                1,
            );
            format!(
                r#"<state id="c" initial="P"><history id="hc" type="deep"><transition target="hr y"/></history>{p}</state>"#
            )
        }),
        "s",
    ))
    .unwrap();
    assert_eq!(validate(&default), Err(target_set("hc", "hr", "y")));
    assert_eq!(
        scxml::resolve(&default).map(drop),
        Err(target_set("hc", "hr", "y"))
    );
}

#[test]
fn a_history_state_beside_a_state_its_parent_cannot_stand_beside_is_refused() {
    // Every value of a history state lies inside its parent, so beside a
    // state outside the parent it stands as the parent does: `hk`, a
    // history of `k`, beside `m`, a sibling of `k` in the compound state
    // `c`, and beside the top-level state `s`.
    let chart = |targets: &str| {
        parse_xml(&wrap(
            &format!(
                r#"<state id="s"><transition event="go" target="{targets}"/></state>
<state id="c" initial="k"><transition event="out" target="s"/>
  <state id="k" initial="k1"><history id="hk"><transition target="k1"/></history>
    <state id="k1"><transition event="n" target="k2"/></state><state id="k2"><transition event="n" target="m"/></state>
  </state>
  <state id="m"><transition event="n" target="k"/></state>
</state>"#
            ),
            "s",
        ))
        .unwrap()
    };
    for (targets, first, second) in [
        ("hk m", "hk", "m"),
        ("m hk", "m", "hk"),
        ("hk s", "hk", "s"),
    ] {
        refused_three_ways(&chart(targets), &target_set("s", first, second), targets);
    }
    // A history state of the region `r2` beside a state of the region
    // `r1`: the two regions stand together in `P`.
    let shallow = r#"<history id="hr"><transition target="x"/></history>"#;
    for targets in ["hr a", "a hr"] {
        admitted(&chart_with_history_of_r2(targets, shallow), targets);
    }
}

#[test]
fn a_history_state_beside_a_state_it_restores_in_every_run_is_admitted() {
    // A shallow history of a compound state with one child that is not a
    // history state records that child, and its default, written or the
    // state's default entry, names it.
    let sole = |targets: &str, history: &str| {
        parse_xml(&wrap(
            &beside_p(targets, |p| {
                format!(r#"<state id="c" initial="P">{history}{p}</state>"#)
            }),
            "s",
        ))
        .unwrap()
    };
    for history in [
        r#"<history id="h"/>"#,
        r#"<history id="h"><transition target="P"/></history>"#,
    ] {
        for targets in ["h P", "P h"] {
            admitted(&sole(targets, history), &format!("{targets} / {history}"));
        }
    }
    // A shallow history of a parallel state records every region, and its
    // default, written or the parallel state's default entry, names
    // regions.
    for history in [
        r#"<history id="hp"/>"#,
        r#"<history id="hp"><transition target="r1 r2"/></history>"#,
    ] {
        for targets in ["hp r2", "r2 hp", "hp r1 r2"] {
            admitted(
                &chart_with_history_of_p(targets, history),
                &format!("{targets} / {history}"),
            );
        }
    }
    // A deep history of `c` beside an atomic region `u` of the parallel
    // state `Q`, the one child of `c`: every configuration below `c` holds
    // `u`, and the default names `u` and a state of the other region.
    let every = |targets: &str, default: &str| {
        parse_xml(&wrap(
            &format!(
                r#"<state id="s"><transition event="go" target="{targets}"/></state>
<state id="c" initial="Q"><history id="hc" type="deep"><transition target="{default}"/></history>
  <parallel id="Q"><transition event="out" target="s"/>
    <state id="u"/>
    <state id="v" initial="v1"><state id="v1"><transition event="n" target="v2"/></state><state id="v2"><transition event="n" target="v1"/></state></state>
  </parallel>
</state>"#
            ),
            "s",
        ))
        .unwrap()
    };
    for (targets, default) in [("hc u", "u v2"), ("u hc", "u v2"), ("hc u", "v1")] {
        admitted(&every(targets, default), &format!("{targets} / {default}"));
    }
}

#[test]
fn a_history_state_whose_default_a_state_it_restores_cannot_stand_beside_is_refused() {
    // A history state that has recorded nothing takes its default (W3C
    // SCXML 3.10), so beside a state it restores in every record the list
    // is still no legal state specification (3.11) when the default holds
    // that state's descendant or its ancestor. Here `h`, a shallow history
    // of `c` that writes no default, records `y`, the one other child of
    // `c`, and takes `c`'s default entry, `a`, which lies below `y`.
    let below = |targets: &str| {
        parse_xml(&wrap(
            &format!(
                r#"<state id="s"><transition event="go" target="{targets}"/></state>
<state id="c" initial="a"><history id="h"/><transition event="out" target="s"/>
  <state id="y" initial="a"><state id="a"><transition event="n" target="b"/></state><state id="b"><transition event="n" target="a"/></state></state>
</state>"#
            ),
            "s",
        ))
        .unwrap()
    };
    for (targets, first, second) in [("h y", "h", "y"), ("y h", "y", "h")] {
        refused_three_ways(&below(targets), &target_set("s", first, second), targets);
    }
    // `hc`, a deep history of `c`, records the atomic region `u` of `Q`,
    // the one child of `c`, in every run, and its default names `Q`, an
    // ancestor of `u`.
    let above = |targets: &str| {
        parse_xml(&wrap(
            &format!(
                r#"<state id="s"><transition event="go" target="{targets}"/></state>
<state id="c" initial="Q"><history id="hc" type="deep"><transition target="Q"/></history>
  <parallel id="Q"><transition event="out" target="s"/>
    <state id="u"/>
    <state id="v" initial="v1"><state id="v1"><transition event="n" target="v2"/></state><state id="v2"><transition event="n" target="v1"/></state></state>
  </parallel>
</state>"#
            ),
            "s",
        ))
        .unwrap()
    };
    for (targets, first, second) in [("hc u", "hc", "u"), ("u hc", "u", "hc")] {
        refused_three_ways(&above(targets), &target_set("s", first, second), targets);
    }
}

#[test]
fn two_history_states_of_nested_parents_are_admitted() {
    // Two history states whose parents are one inside the other are taken
    // at times the tree does not relate: the list is left to the run.
    let shallow = r#"<history id="hr"><transition target="x"/></history>"#;
    let nested = |targets: &str| {
        parse_xml(&wrap(
            &beside_p(targets, |p| {
                let p = p.replacen(r#"<state id="r2">"#, &format!(r#"<state id="r2">{shallow}"#), 1);
                format!(
                    r#"<state id="c" initial="P"><history id="h" type="deep"><transition target="a"/></history>{p}</state>"#
                )
            }),
            "s",
        ))
        .unwrap()
    };
    for targets in ["h hr", "hr h"] {
        admitted(&nested(targets), targets);
    }
}

#[test]
fn a_default_that_names_a_history_state_stands_for_that_states_value() {
    // `h`, a shallow history of `c`, whose one other child is `P`, defaults
    // to the deep history `hd` of `c`, which defaults to `a` below `P`:
    // with nothing recorded the list is `a` beside its ancestor `P`.
    let named = parse_xml(&wrap(
        &beside_p("h P", |p| {
            format!(
                r#"<state id="c" initial="P"><history id="h"><transition target="hd"/></history><history id="hd" type="deep"><transition target="a"/></history>{p}</state>"#
            )
        }),
        "s",
    ))
    .unwrap();
    refused_three_ways(&named, &target_set("s", "h", "P"), "h P");
}

#[test]
fn history_transitions_are_refused_by_name() {
    let doc = |history: &str| {
        parse_xml(&wrap(
            &format!(
                r#"<state id="p" initial="x">{history}<state id="x"><transition event="go" target="f"/></state><state id="y"><state id="z"/></state></state><final id="f"/>"#
            ),
            "p",
        ))
        .unwrap()
    };
    for (history, expected) in [
        (
            r#"<history id="h"><transition target="x"/><transition target="x"/></history>"#,
            ScxmlError::HistorySeveralTransitions("h".into()),
        ),
        (
            r#"<history id="h"><transition event="e" target="x"/></history>"#,
            ScxmlError::HistoryTransitionConditional("h".into()),
        ),
        (
            r#"<history id="h"><transition cond="ok" target="x"/></history>"#,
            ScxmlError::HistoryTransitionConditional("h".into()),
        ),
        (
            r#"<history id="h"><transition/></history>"#,
            ScxmlError::HistoryTransitionWithoutTarget("h".into()),
        ),
        (
            r#"<history id="h"><transition><raise event="e"/></transition></history>"#,
            ScxmlError::HistoryTransitionWithoutTarget("h".into()),
        ),
        (
            r#"<history id="h"><transition target="f"/></history>"#,
            ScxmlError::HistoryTargetOutsideParent {
                state: "h".into(),
                target: "f".into(),
            },
        ),
        (
            r#"<history id="h"><transition target="z"/></history>"#,
            ScxmlError::HistoryTargetOutsideParent {
                state: "h".into(),
                target: "z".into(),
            },
        ),
    ] {
        let chart = doc(history);
        assert_eq!(validate(&chart), Err(expected.clone()), "{history}");
        assert_eq!(validate_all(&chart).first(), Some(&expected), "{history}");
        assert_eq!(scxml::resolve(&chart).err(), Some(expected), "{history}");
    }
    // A deep history may name any descendant of its parent.
    let deep = doc(r#"<history id="h" type="deep"><transition target="z"/></history>"#);
    assert!(
        !validate_all(&deep)
            .iter()
            .any(|e| matches!(e, ScxmlError::HistoryTargetOutsideParent { .. })),
        "{:?}",
        validate_all(&deep)
    );
}

/// W3C SCXML 3.10: the transition of `<history>` names a target. Without
/// one, entering the history state with nothing recorded would exit and
/// enter the parent with no child active.
#[test]
fn a_history_default_without_a_target_is_refused_by_every_reader() {
    let expected = ScxmlError::HistoryTransitionWithoutTarget("h".into());
    // The parent's initial names the history state, so the start enters it.
    let xml = wrap(
        r#"<state id="o"><transition event="go" target="P"/></state><state id="P" initial="h"><history id="h"><transition/></history><state id="p1"><transition event="out" target="o"/></state></state>"#,
        "o",
    );
    let chart = parse_xml(&xml).unwrap();
    assert_eq!(validate(&chart), Err(expected.clone()));
    assert_eq!(scxml::resolve(&chart).err(), Some(expected.clone()));
    let limits = scxml::sanitize::InputLimits::default();
    assert_eq!(
        scxml::sanitize::parse_untrusted(&xml, &limits),
        Err(expected.clone())
    );
    #[cfg(feature = "json")]
    {
        let json = serde_json::to_string(&chart).unwrap();
        assert_eq!(
            scxml::sanitize::parse_json_untrusted(&json, &limits),
            Err(expected.clone())
        );
    }
    // The same history state reached by a transition that names it.
    let reached = parse_xml(&wrap(
        r#"<state id="o"><transition event="go" target="h"/></state><state id="P" initial="p1"><history id="h"><transition/></history><state id="p1"><transition event="out" target="o"/></state></state>"#,
        "o",
    ))
    .unwrap();
    assert_eq!(validate(&reached), Err(expected.clone()));
    assert_eq!(scxml::resolve(&reached).err(), Some(expected));
}

#[test]
fn resolve_and_validate_return_equal_errors() {
    let corpus = invalid_corpus();
    for name in STRUCTURAL_ENTRIES {
        let (_, chart) = corpus
            .iter()
            .find(|(entry, _)| entry == name)
            .unwrap_or_else(|| panic!("no corpus entry {name}"));
        let first = validate(chart).expect_err(name);
        assert_eq!(scxml::resolve(chart), Err(first), "{name}");
    }
}

#[test]
fn the_report_carries_its_binding_fields() {
    let chart = Statechart::new(
        "a",
        vec![
            atomic("a", vec![Transition::new("go", "b")]),
            State::final_state("b"),
        ],
    );
    let report = scxml::validate_report(&chart);
    assert_eq!(report.chart_initial, ["a"]);
    assert_eq!(
        report.ir_fingerprint,
        Some(scxml::resolve(&chart).unwrap().fingerprint())
    );
    assert_eq!(report.fingerprint_version, Some(scxml::FINGERPRINT_VERSION));
    assert!(report.warnings.is_empty());
    // An empty list names the first state the chart enters by default.
    let empty = chart.clone().with_initial(Vec::<&str>::new());
    assert_eq!(scxml::validate_report(&empty).chart_initial, ["a"]);
    // The three fields are left out of the JSON form while empty, as for an
    // invalid chart, and the form reads back.
    let invalid = chart.clone().with_initial(vec!["nowhere"]);
    let refused = scxml::validate_report(&invalid);
    assert!(!refused.valid);
    let json = serde_json::to_value(&refused).unwrap();
    for key in ["ir_fingerprint", "fingerprint_version", "warnings"] {
        assert!(json.get(key).is_none(), "{key} in {json}");
    }
    let back: scxml::ValidationReport = serde_json::from_value(json).unwrap();
    assert_eq!(back.chart_initial, refused.chart_initial);
    let back: scxml::ValidationReport =
        serde_json::from_value(serde_json::to_value(&report).unwrap()).unwrap();
    assert_eq!(back.ir_fingerprint, report.ir_fingerprint);
}

#[test]
fn the_report_is_bound_to_its_input() {
    use scxml::parse::xml::XmlOptions;
    use sha2::{Digest, Sha256};
    let xml = wrap(
        r#"<state id="a"><transition event="go" target="f"/></state><final id="f"/>"#,
        "a",
    );
    let hex = |text: &str| -> String {
        Sha256::digest(text.as_bytes())
            .iter()
            .map(|byte| format!("{byte:02x}"))
            .collect()
    };
    let report = scxml::validate::validate_report_for_input(&xml, &XmlOptions::default());
    assert!(report.valid, "{:?}", report.errors);
    assert_eq!(report.input_sha256, Some(hex(&xml)));
    assert_eq!(
        report.ir_fingerprint,
        Some(
            scxml::resolve(&parse_xml(&xml).unwrap())
                .unwrap()
                .fingerprint()
        )
    );
    assert_eq!(report.fingerprint_version, Some(scxml::FINGERPRINT_VERSION));
    // One changed character changes the hash.
    let changed = xml.replace("go", "gp");
    let other = scxml::validate::validate_report_for_input(&changed, &XmlOptions::default());
    assert_ne!(other.input_sha256, report.input_sha256);
    // An invalid chart has no fingerprint.
    let invalid = xml.replace(r#"target="f""#, r#"target="nowhere""#);
    let refused = scxml::validate::validate_report_for_input(&invalid, &XmlOptions::default());
    assert!(!refused.valid);
    assert_eq!(refused.ir_fingerprint, None);
    // An input that does not read.
    let broken = scxml::validate::validate_report_for_input("<scxml", &XmlOptions::default());
    assert!(!broken.valid);
    assert_eq!(broken.errors.len(), 1);
    assert!(
        broken.errors[0].starts_with("XML parse error"),
        "{:?}",
        broken.errors
    );
    assert_eq!((broken.state_count, broken.transition_count), (0, 0));
    assert!(broken.chart_initial.is_empty());
    assert_eq!(broken.input_sha256, Some(hex("<scxml")));
}

#[test]
fn the_report_places_its_errors() {
    use scxml::parse::xml::XmlOptions;
    let xml = "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" initial=\"a\">\n  <state id=\"a\">\n\n\n\n\n    <transition event=\"go\" target=\"nowhere\"/>\n  </state>\n</scxml>";
    let report = scxml::validate::validate_report_for_input(xml, &XmlOptions::default());
    assert!(
        report.errors[0].ends_with(" (line 7, column 36)"),
        "{:?}",
        report.errors
    );
}

#[cfg(feature = "validate")]
#[test]
fn the_report_of_a_deep_action_tree_needs_no_stack() {
    let report = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut action = Action::raise("deep");
            for _ in 0..100_000 {
                action = Action {
                    kind: scxml::ActionKind::If {
                        cond: "c".into(),
                        actions: vec![action],
                        else_ifs: Vec::new(),
                        else_actions: None,
                    },
                };
            }
            let mut a = atomic("a", vec![Transition::new("go", "f")]);
            a.on_entry.push(action);
            let chart = Statechart::new("a", vec![a, State::final_state("f")]);
            scxml::validate_report(&chart).valid
        })
        .expect("a thread")
        .join()
        .expect("the report returns on a 256 KiB stack");
    assert!(!report);
}

#[test]
fn validate_all_caps_its_error_list() {
    let transitions = (0..1500)
        .map(|i| Transition::new(format!("e{i}"), format!("missing{i}")))
        .collect();
    let chart = Statechart::new("s", vec![atomic("s", transitions)]);

    let errors = validate_all(&chart);
    assert_eq!(errors.len(), 1001);
    for (i, e) in errors[..1000].iter().enumerate() {
        assert_eq!(
            *e,
            ScxmlError::UnknownTarget {
                state: "s".into(),
                transition: i,
                target: format!("missing{i}"),
            }
        );
    }
    assert_eq!(
        errors[1000],
        ScxmlError::ErrorsOmitted {
            listed: 1000,
            omitted: 500,
        }
    );
    assert_eq!(validate(&chart), Err(errors[0].clone()));
    let structural = scxml::validate::structural::collect_structural_errors(&chart);
    assert_eq!(structural.len(), 1001);
    assert_eq!(
        structural[1000],
        ScxmlError::ErrorsOmitted {
            listed: 1000,
            omitted: 500,
        }
    );
}

#[test]
fn conflicts_are_reported_once_per_state_and_event() {
    let rows = |n: usize| {
        (0..n)
            .map(|_| Transition::new("go", "b"))
            .collect::<Vec<_>>()
    };

    let three = Statechart::new("a", vec![atomic("a", rows(3)), State::final_state("b")]);
    assert_eq!(validate_all(&three), vec![conflict("a", "go")]);

    let many = Statechart::new("a", vec![atomic("a", rows(1500)), State::final_state("b")]);
    assert_eq!(validate_all(&many), vec![conflict("a", "go")]);
}

// ── The conflict key ───────────────────────────────────────────────────────────

#[test]
fn two_delayed_eventless_rows_do_not_conflict() {
    let delayed = |delay: &str, target: &str| {
        let mut t = Transition::eventless(target);
        t.delay = Some(delay.into());
        t
    };
    let chart = Statechart::new(
        "w",
        vec![
            atomic("w", vec![delayed("PT1S", "a"), delayed("PT5S", "b")]),
            State::final_state("a"),
            State::final_state("b"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
    assert!(validate_all(&chart).is_empty());
}

#[cfg(feature = "xstate")]
#[test]
fn xstate_after_entries_validate() {
    let chart = scxml::parse_xstate(
        r#"{
            "id": "timer",
            "initial": "waiting",
            "states": {
                "waiting": { "after": { "1000": "a", "5000": "b" } },
                "a": { "type": "final" },
                "b": { "type": "final" }
            }
        }"#,
    )
    .unwrap();
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn same_event_and_delay_still_conflicts() {
    let chart = Statechart::new(
        "a",
        vec![
            atomic(
                "a",
                vec![Transition::new("go", "b"), Transition::new("go", "c")],
            ),
            State::final_state("b"),
            State::final_state("c"),
        ],
    );
    assert_eq!(validate(&chart), Err(conflict("a", "go")));

    // Equal in event, delay and targets: the second row can never fire.
    let delayed = || {
        let mut t = Transition::new("go", "b");
        t.delay = Some("PT1S".into());
        t
    };
    let chart = Statechart::new(
        "a",
        vec![
            atomic("a", vec![delayed(), delayed()]),
            State::final_state("b"),
        ],
    );
    assert_eq!(
        validate(&chart),
        Err(ScxmlError::ConflictingTransitions {
            state: "a".into(),
            transition: 1,
            event: Some(scxml::EventDescriptor::Prefix("go".into())),
            delay: Some(scxml::IsoDuration::parse("PT1S").unwrap()),
        })
    );
}

// ── The initial of a compound state ────────────────────────────────────────────

#[test]
fn initial_may_name_a_deeper_descendant() {
    let chart = parse_xml(&wrap(
        r#"<state id="p" initial="deep">
               <state id="a">
                   <state id="deep"><transition event="go" target="done"/></state>
               </state>
           </state>
           <final id="done"/>"#,
        "p",
    ))
    .unwrap();
    assert_eq!(validate(&chart), Ok(()));
    assert!(validate_all(&chart).is_empty());
}

#[test]
fn initial_outside_the_state_is_refused() {
    let chart = parse_xml(&wrap(
        r#"<state id="p" initial="x">
               <state id="a"><transition event="go" target="x"/></state>
           </state>
           <state id="x"><transition event="go" target="done"/></state>
           <final id="done"/>"#,
        "p",
    ))
    .unwrap();
    let outside = ScxmlError::InitialNotDescendant {
        state: "p".into(),
        initial: "x".into(),
    };
    assert_eq!(validate(&chart), Err(outside.clone()));
    assert_eq!(validate_all(&chart).first(), Some(&outside));
}

#[test]
fn default_entry_skips_a_history_first_child_in_reachability() {
    let chart = parse_xml(&wrap(
        r#"<state id="p">
               <history id="h"/>
               <state id="a"><transition event="e" target="b"/></state>
               <final id="b"/>
           </state>"#,
        "p",
    ))
    .unwrap();
    assert_eq!(validate(&chart), Ok(()));
}

// ── Reachability by the entry rules ────────────────────────────────────────────

fn compound_of(id: &str, initial: Option<&str>, children: Vec<State>) -> State {
    let mut s = State::compound(id, initial.unwrap_or(""), children);
    s.initial = initial.into_iter().map(Into::into).collect();
    s
}

fn unreachable(ids: &[&str]) -> Vec<ScxmlError> {
    ids.iter()
        .map(|id| ScxmlError::Unreachable((*id).into()))
        .collect()
}

#[test]
fn compound_child_nothing_enters_is_unreachable() {
    // p enters a by default; nothing targets b or c, and neither is a
    // default entry.
    let p = compound_of(
        "p",
        Some("a"),
        vec![
            atomic("a", vec![Transition::new("go", "done")]),
            compound_of(
                "b",
                None,
                vec![atomic("b1", vec![Transition::new("go", "done")])],
            ),
            compound_of(
                "c",
                None,
                vec![atomic("c1", vec![Transition::new("go", "done")])],
            ),
        ],
    );
    let chart = Statechart::new("p", vec![p, State::final_state("done")]);
    assert_eq!(validate(&chart), Err(ScxmlError::Unreachable("b".into())));
    assert_eq!(validate_all(&chart), unreachable(&["b", "b1", "c", "c1"]));
}

#[test]
fn parallel_child_nothing_enters_is_unreachable() {
    let p = compound_of(
        "p",
        Some("a"),
        vec![
            atomic("a", vec![Transition::new("go", "done")]),
            State::parallel(
                "q",
                vec![
                    atomic("r1", vec![Transition::new("go", "done")]),
                    atomic("r2", vec![Transition::new("go", "done")]),
                ],
            ),
        ],
    );
    let chart = Statechart::new("p", vec![p, State::final_state("done")]);
    assert_eq!(validate(&chart), Err(ScxmlError::Unreachable("q".into())));
    assert_eq!(validate_all(&chart), unreachable(&["q", "r1", "r2"]));
}

#[test]
fn default_entries_three_levels_deep_are_reachable() {
    let chart = Statechart::new(
        "l0",
        vec![
            compound_of(
                "l0",
                None,
                vec![compound_of(
                    "l1",
                    None,
                    vec![compound_of(
                        "l2",
                        None,
                        vec![atomic("leaf", vec![Transition::new("go", "done")])],
                    )],
                )],
            ),
            State::final_state("done"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn declared_deep_initial_and_the_states_between_are_reachable() {
    let chart = Statechart::new(
        "p",
        vec![
            compound_of(
                "p",
                Some("deep"),
                vec![compound_of(
                    "mid",
                    None,
                    vec![atomic("deep", vec![Transition::new("go", "done")])],
                )],
            ),
            State::final_state("done"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn both_regions_of_a_parallel_state_and_their_default_entries_are_reachable() {
    let chart = Statechart::new(
        "par",
        vec![State::parallel(
            "par",
            vec![
                compound_of(
                    "r1",
                    None,
                    vec![
                        atomic("r1a", vec![Transition::new("go", "r1b")]),
                        State::final_state("r1b"),
                    ],
                ),
                compound_of(
                    "r2",
                    Some("r2a"),
                    vec![
                        atomic("r2a", vec![Transition::new("go", "r2b")]),
                        State::final_state("r2b"),
                    ],
                ),
            ],
        )],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn transition_into_a_nested_state_marks_its_ancestors() {
    let chart = Statechart::new(
        "a",
        vec![
            atomic("a", vec![Transition::new("go", "x")]),
            compound_of(
                "outer",
                None,
                vec![compound_of(
                    "middle",
                    None,
                    vec![atomic("x", vec![Transition::new("go", "done")])],
                )],
            ),
            State::final_state("done"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn state_reached_only_through_a_history_default_is_reachable() {
    let mut h = State::history("h", HistoryKind::Shallow);
    h.transitions.push(Transition::eventless("b"));
    let chart = Statechart::new(
        "p",
        vec![
            compound_of(
                "p",
                Some("a"),
                vec![
                    h,
                    atomic("a", vec![Transition::new("back", "h")]),
                    atomic("b", vec![Transition::new("go", "done")]),
                ],
            ),
            State::final_state("done"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[cfg(feature = "xstate")]
#[test]
fn xstate_fixtures_validate() {
    for json in [
        include_str!("../examples/document_lifecycle.xstate.json"),
        include_str!("../examples/onboarding_approval.xstate.json"),
    ] {
        let chart = scxml::parse_xstate(json).unwrap();
        assert_eq!(validate(&chart), Ok(()));
    }
}

#[test]
fn reachable_compound_counts_its_default_entry() {
    // x targets b; p is entered only as b's ancestor, so under the standard
    // its declared initial a is never entered. Reachability takes every
    // reachable compound state to make its default entry, so a is not
    // reported (the over-approximation named in the rustdoc).
    let chart = Statechart::new(
        "x",
        vec![
            atomic("x", vec![Transition::new("go", "b")]),
            compound_of(
                "p",
                Some("a"),
                vec![
                    atomic("a", vec![Transition::new("go", "done")]),
                    atomic("b", vec![Transition::new("go", "done")]),
                ],
            ),
            State::final_state("done"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn history_target_leaves_the_parent_default_unreported() {
    // x targets the history state h, whose default is b: under the standard
    // p's initial a is never entered. p is reachable, so its default entry
    // counts, and a is not reported.
    let mut h = State::history("h", HistoryKind::Shallow);
    h.transitions.push(Transition::eventless("b"));
    let chart = Statechart::new(
        "x",
        vec![
            atomic("x", vec![Transition::new("go", "h")]),
            compound_of(
                "p",
                Some("a"),
                vec![
                    h,
                    atomic("a", vec![Transition::new("go", "done")]),
                    atomic("b", vec![Transition::new("go", "done")]),
                ],
            ),
            State::final_state("done"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn target_in_one_region_counts_every_region_default() {
    // x targets r1b: r2 is entered by default (r2a reachable), r1 only as
    // an ancestor, so under the standard r1a is never entered. r1 is
    // reachable, so its default entry counts, and r1a is not reported.
    let chart = Statechart::new(
        "x",
        vec![
            atomic("x", vec![Transition::new("go", "r1b")]),
            State::parallel(
                "par",
                vec![
                    compound_of(
                        "r1",
                        Some("r1a"),
                        vec![
                            atomic("r1a", vec![Transition::new("go", "done")]),
                            atomic("r1b", vec![Transition::new("go", "done")]),
                        ],
                    ),
                    compound_of(
                        "r2",
                        None,
                        vec![atomic("r2a", vec![Transition::new("go", "done")])],
                    ),
                ],
            ),
            State::final_state("done"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn history_without_a_default_enters_its_parent_by_default() {
    let chart = Statechart::new(
        "x",
        vec![
            atomic("x", vec![Transition::new("go", "h")]),
            compound_of(
                "p",
                Some("a"),
                vec![
                    State::history("h", HistoryKind::Deep),
                    atomic("a", vec![Transition::new("go", "done")]),
                ],
            ),
            State::final_state("done"),
        ],
    );
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn initial_element_names_the_default_child() {
    // The standard <initial> element names b: b is entered by default, and
    // the first child a only when something else enters it.
    let body = |a_entered_elsewhere: bool| {
        format!(
            r#"<state id="x"><transition event="go" target="p"/>{extra}</state>
               <state id="p">
                   <initial><transition target="b"/></initial>
                   <state id="a"><transition event="x" target="done"/></state>
                   <state id="b"><transition event="y" target="done"/></state>
               </state>
               <final id="done"/>"#,
            extra = if a_entered_elsewhere {
                r#"<transition event="to_a" target="a"/>"#
            } else {
                ""
            }
        )
    };
    let chart = parse_xml(&wrap(&body(false), "x")).unwrap();
    assert_eq!(
        validate_all(&chart),
        vec![ScxmlError::Unreachable("a".into())]
    );

    let chart = parse_xml(&wrap(&body(true), "x")).unwrap();
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn validation_messages_bound_hostile_input() {
    // Control characters and 10,000 characters in an id, an event, a delay
    // and a target: every message validation builds escapes and cuts them.
    let hostile = format!("\u{1b}[2J\n{}", "x".repeat(10_000));
    let on_hostile_event = |delay: Option<String>| {
        let mut t = Transition::new(hostile.as_str(), "f");
        t.delay = delay.map(Into::into);
        t
    };
    let with_delay = || on_hostile_event(Some("PT1S".to_string()));
    let mut bad_delay = Transition::new("late", "f");
    bad_delay.delay = Some(hostile.as_str().into());
    let mut no_quorum = Transition::new("vote", "f");
    no_quorum.quorum = Some(0);
    // A state is not a proper descendant of itself.
    let mut outside = Transition::new("in", hostile.as_str());
    outside.transition_type = TransitionType::Internal;
    let mut s = atomic(
        &hostile,
        vec![
            with_delay(),
            with_delay(),
            on_hostile_event(None),
            on_hostile_event(None),
            bad_delay,
            no_quorum,
            outside,
        ],
    );
    s.children.push(State::final_state("child"));
    let chart = Statechart::new(hostile.as_str(), vec![s, State::final_state("f")]);

    let errors = validate_all(&chart);
    let shown: Vec<String> = errors.iter().map(ToString::to_string).collect();
    for e in &shown {
        assert!(
            !e.chars().any(char::is_control),
            "control character shown: {e:?}"
        );
        assert!(e.chars().count() <= 400, "{} characters", e.len());
    }
    // Every site that quotes the input fires, so a site that stops bounding
    // its text fails above.
    let fired = |part: &str, delay: Option<bool>| {
        shown
            .iter()
            .any(|e| e.contains(part) && delay.is_none_or(|d| e.contains("with delay") == d))
    };
    for (part, delay) in [
        ("has invalid delay", None),
        ("internal transition in state", None),
        ("has quorum=0", None),
        ("conflicting guardless transitions", Some(false)),
        ("conflicting guardless transitions", Some(true)),
        ("has child states", None),
    ] {
        assert!(
            fired(part, delay),
            "no message with {part:?} ({delay:?}): {shown:?}"
        );
    }
    let first = validate(&chart).map_err(|e| e.to_string());
    assert!(first.is_err_and(|m| m.chars().count() <= 400));
}

#[test]
fn a_chart_deeper_than_the_limit_is_searched_to_its_last_state() {
    // n0 > n1 > ... > n65 > leaf, leaf -go-> done, with `lost` beside the
    // leaf: no transition names it and it is no default, and it has no
    // transition of its own, while n0 has one every state below inherits.
    let mut chart = nested(scxml::DEFAULT_MAX_DEPTH + 2);
    chart.states[0]
        .transitions
        .push(Transition::new("reset", "done"));
    let mut deepest = &mut chart.states[0];
    while deepest.children[0].kind != scxml::StateKind::Atomic {
        deepest = &mut deepest.children[0];
    }
    deepest.children.push(State::atomic("lost"));
    let errors = validate_all(&chart);
    assert!(
        errors
            .iter()
            .any(|e| matches!(e, ScxmlError::DepthLimitExceeded { .. })),
        "{errors:?}"
    );
    assert!(
        errors.contains(&ScxmlError::Unreachable("lost".into())),
        "{errors:?}"
    );
    assert!(
        !errors.contains(&ScxmlError::Deadlock("lost".into())),
        "{errors:?}"
    );
}

#[test]
fn every_initial_target_is_entered() {
    let chart = parse_xml(&wrap(
        r#"<state id="p" initial="a2 b2">
  <parallel id="q">
    <state id="r1">
      <state id="a1"><transition event="go" target="f"/></state>
      <state id="a2"><transition event="go" target="f"/></state>
    </state>
    <state id="r2">
      <state id="b1"><transition event="go" target="f"/></state>
      <state id="b2"><transition event="go" target="f"/></state>
    </state>
  </parallel>
</state>
<final id="f"/>"#,
        "p",
    ))
    .unwrap();
    let errors = validate_all(&chart);
    for id in ["a2", "b2"] {
        assert!(
            !errors.contains(&ScxmlError::Unreachable(id.into())),
            "{id}: {errors:?}"
        );
    }
    assert_eq!(validate(&chart), Ok(()));
}

// ── What the XML form does not allow ───────────────────────────────────────────

/// A history state holds only its default transition: no entry or exit
/// actions, no children, no initial.
#[test]
fn a_history_state_holds_only_its_default_transition() {
    let chart = |shape: fn(&mut State)| {
        let mut h = State::history("h", HistoryKind::Shallow);
        h.transitions.push(Transition::eventless("x"));
        shape(&mut h);
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("go", "f"));
        Statechart::new(
            "p",
            vec![
                State::compound("p", "x", vec![x, h]),
                State::final_state("f"),
            ],
        )
    };
    let actions = chart(|h| {
        h.on_entry.push(Action::raise("e"));
        h.on_exit.push(Action::raise("e2"));
    });
    assert_eq!(
        validate(&actions),
        Err(ScxmlError::HistoryHasActions("h".into()))
    );
    let children = chart(|h| {
        let mut c = State::atomic("c");
        c.transitions.push(Transition::new("go", "f"));
        h.children.push(c);
    });
    assert!(
        validate_all(&children).contains(&ScxmlError::ChildrenNotAllowed("h".into())),
        "{:?}",
        validate_all(&children)
    );
    let initial = chart(|h| h.initial = vec!["x".into()]);
    assert!(
        validate_all(&initial).contains(&ScxmlError::InitialNotAllowed("h".into())),
        "{:?}",
        validate_all(&initial)
    );
}

/// The XML reader trims an id or refuses one with white space inside, so
/// validation refuses state, history and data ids that hold XML white space.
#[test]
fn ids_holding_white_space_are_refused() {
    let state = |id: &str| {
        let mut s = State::atomic(id);
        s.transitions.push(Transition::new("go", "f"));
        s
    };
    let mut chart = Statechart::new(
        "a",
        vec![
            state("a"),
            state(" a"),
            state("a b"),
            state("tab\there"),
            State::final_state("f"),
        ],
    );
    chart.states[0].transitions.push(Transition::new("x", " a"));
    chart.states[0]
        .transitions
        .push(Transition::new("y", "a b"));
    chart.states[0]
        .transitions
        .push(Transition::new("z", "tab\there"));
    chart.datamodel.items.push(scxml::DataItem {
        id: "d x".into(),
        value: None,
    });
    let found = validate_all(&chart);
    for (id, c) in [(" a", ' '), ("a b", ' '), ("tab\there", '\t')] {
        let refused = ScxmlError::UnsafeIdentifier {
            context: scxml::Field::StateId,
            state: Some(id.into()),
            transition: None,
            id: id.into(),
            fault: scxml::TextFault::Character(c),
        };
        assert!(found.contains(&refused), "{id:?}: {found:?}");
    }
    let data = ScxmlError::UnsafeIdentifier {
        context: scxml::Field::DataId,
        state: None,
        transition: None,
        id: "d x".into(),
        fault: scxml::TextFault::Character(' '),
    };
    assert!(found.contains(&data), "{found:?}");
    let mut history = Statechart::new(
        "p",
        vec![
            State::compound(
                "p",
                "x",
                vec![state("x"), {
                    let mut h = State::history("h ", HistoryKind::Deep);
                    h.transitions.push(Transition::eventless("x"));
                    h
                }],
            ),
            State::final_state("f"),
        ],
    );
    history.states[0]
        .transitions
        .push(Transition::new("back", "h "));
    let refused = ScxmlError::UnsafeIdentifier {
        context: scxml::Field::StateId,
        state: Some("h ".into()),
        transition: None,
        id: "h ".into(),
        fault: scxml::TextFault::Character(' '),
    };
    assert!(
        validate_all(&history).contains(&refused),
        "{:?}",
        validate_all(&history)
    );
}

/// A data id is declared once in a data model.
#[test]
fn repeated_data_ids_are_refused() {
    let mut chart = Statechart::new(
        "a",
        vec![
            {
                let mut a = State::atomic("a");
                a.transitions.push(Transition::new("go", "f"));
                a
            },
            State::final_state("f"),
        ],
    );
    for expr in ["1", "2"] {
        chart
            .datamodel
            .items
            .push(scxml::DataItem::with_expr("d", expr));
    }
    assert_eq!(
        validate(&chart),
        Err(ScxmlError::DuplicateId {
            kind: scxml::IdKind::Data,
            state: None,
            transition: None,
            id: "d".into(),
        })
    );
    // A state's data model and the chart's share the ids.
    let mut state_data = chart.clone();
    state_data.datamodel.items.pop();
    state_data.states[0]
        .datamodel
        .items
        .push(scxml::DataItem::new("d"));
    assert_eq!(
        validate(&state_data),
        Err(ScxmlError::DuplicateId {
            kind: scxml::IdKind::Data,
            state: Some("a".into()),
            transition: None,
            id: "d".into(),
        })
    );
}

// ── Typed semantic rules ───────────────────────────────────────────────────────

/// A chart whose state `a` holds `shape`'s transitions and actions and moves
/// to the final state `f`.
fn shaped(shape: impl FnOnce(&mut State)) -> Statechart {
    let mut a = atomic("a", vec![Transition::new("end", "f")]);
    shape(&mut a);
    Statechart::new("a", vec![a, State::final_state("f")])
}

/// A send of `event` with the id `id` and the delay `delay`, each a value.
fn send(id: Option<&str>, delay: Option<&str>) -> Action {
    Action {
        kind: scxml::ActionKind::Send {
            message: scxml::SendMessage::event("e"),
            target: None,
            send_type: None,
            id: id.map(|id| scxml::ValueOrExpr::Value(id.into())),
            delay: delay.map(|delay| scxml::ValueOrExpr::Value(delay.into())),
        },
    }
}

/// A cancel of the send id `id`, a value.
fn cancel(id: &str) -> Action {
    Action {
        kind: scxml::ActionKind::Cancel {
            sendid: scxml::ValueOrExpr::Value(id.into()),
        },
    }
}

#[test]
fn semantic_rules_are_typed() {
    let cases: Vec<(&str, Statechart, ScxmlError)> = vec![
        (
            "internal target outside",
            Statechart::new("p", {
                let mut t = Transition::new("go", "f");
                t.transition_type = TransitionType::Internal;
                let mut p =
                    State::compound("p", "c", vec![atomic("c", vec![Transition::new("x", "f")])]);
                p.transitions.push(t);
                vec![p, State::final_state("f")]
            }),
            ScxmlError::InternalTargetNotDescendant {
                state: "p".into(),
                transition: 0,
                target: "f".into(),
            },
        ),
        (
            "zero quorum",
            shaped(|a| {
                let mut t = Transition::new("go", "f");
                t.quorum = Some(0);
                a.transitions.push(t);
            }),
            ScxmlError::ZeroQuorum {
                state: "a".into(),
                transition: 1,
            },
        ),
        (
            "invalid transition delay",
            shaped(|a| a.transitions[0].delay = Some("Pxyz".into())),
            ScxmlError::InvalidDelay {
                state: "a".into(),
                transition: Some(0),
                delay: "Pxyz".into(),
            },
        ),
        (
            "invalid send delay",
            shaped(|a| a.on_entry.push(send(None, Some("PT")))),
            ScxmlError::InvalidDelay {
                state: "a".into(),
                transition: None,
                delay: "PT".into(),
            },
        ),
        (
            "invalid send delay in a transition",
            shaped(|a| a.transitions[0].actions.push(send(None, Some("soon")))),
            ScxmlError::InvalidDelay {
                state: "a".into(),
                transition: Some(0),
                delay: "soon".into(),
            },
        ),
        (
            "repeated send id",
            shaped(|a| {
                a.on_entry.push(send(Some("t1"), None));
                a.transitions[0].actions.push(send(Some("t1"), None));
            }),
            ScxmlError::DuplicateId {
                kind: scxml::IdKind::Send,
                state: Some("a".into()),
                transition: Some(0),
                id: "t1".into(),
            },
        ),
        (
            "repeated invoke id",
            shaped(|a| {
                for _ in 0..2 {
                    let mut invoke = scxml::Invoke::new();
                    invoke.id = Some(scxml::ValueOrExpr::Value("i1".into()));
                    a.invokes.push(invoke);
                }
            }),
            ScxmlError::DuplicateId {
                kind: scxml::IdKind::Invoke,
                state: Some("a".into()),
                transition: None,
                id: "i1".into(),
            },
        ),
    ];
    for (name, chart, expected) in cases {
        assert_eq!(validate(&chart), Err(expected.clone()), "{name}");
        assert_eq!(validate_all(&chart).first(), Some(&expected), "{name}");
    }
    // A cancel of a send id the chart writes, and of one from an expression.
    let known = shaped(|a| {
        a.on_entry.push(send(Some("t1"), Some("PT5S")));
        a.transitions[0].actions.push(cancel("t1"));
        a.on_exit.push(Action {
            kind: scxml::ActionKind::Cancel {
                sendid: scxml::ValueOrExpr::Expr("lookup()".into()),
            },
        });
    });
    assert_eq!(validate(&known), Ok(()));
}

#[test]
fn validate_parse_untrusted_and_the_parser_agree_on_delays() {
    let limits = scxml::sanitize::InputLimits::default();
    let document = |delay: &str| {
        wrap(
            &format!(
                r#"<state id="a"><transition event="go" target="f" delay="{delay}"/></state><final id="f"/>"#
            ),
            "a",
        )
    };
    for delay in ["PT30M", "PT0.5S", "PT1.500S", " PT5S "] {
        let chart = parse_xml(&document(delay)).unwrap();
        assert_eq!(validate(&chart), Ok(()), "{delay:?}");
        assert!(scxml::resolve(&chart).is_ok(), "{delay:?}");
        assert!(scxml::IsoDuration::parse(delay).is_ok(), "{delay:?}");
        assert!(
            scxml::sanitize::parse_untrusted(&document(delay), &limits).is_ok(),
            "{delay:?}"
        );
    }
    for delay in ["P1.5D", "PT30", "P", "PT", "P1D1Y", "P1DT"] {
        let chart = parse_xml(&document(delay)).unwrap();
        let refused = ScxmlError::InvalidDelay {
            state: "a".into(),
            transition: Some(0),
            delay: delay.into(),
        };
        assert_eq!(validate(&chart), Err(refused.clone()), "{delay:?}");
        assert_eq!(scxml::resolve(&chart).err(), Some(refused), "{delay:?}");
        assert!(scxml::IsoDuration::parse(delay).is_err(), "{delay:?}");
        assert!(
            scxml::sanitize::parse_untrusted(&document(delay), &limits).is_err(),
            "{delay:?}"
        );
    }
}

#[cfg(feature = "xstate")]
#[test]
fn an_imported_fractional_delay_validates() {
    let chart = scxml::parse_xstate(
        r#"{
            "id": "timer",
            "initial": "waiting",
            "states": {
                "waiting": { "after": { "1500": "done" } },
                "done": { "type": "final" }
            }
        }"#,
    )
    .unwrap();
    assert_eq!(validate(&chart), Ok(()));
}

#[test]
fn descriptor_conflicts_are_found_by_descriptor() {
    let rows = |a: &str, b: &str, delays: (Option<&str>, Option<&str>)| {
        shaped(|s| {
            let mut first = Transition::new(a, "f");
            first.delay = delays.0.map(Into::into);
            let mut second = Transition::new(b, "f");
            second.delay = delays.1.map(Into::into);
            s.transitions = vec![first, second];
        })
    };
    assert_eq!(
        validate(&rows("a b", "a", (None, None))),
        Err(ScxmlError::ConflictingTransitions {
            state: "a".into(),
            transition: 1,
            event: Some(scxml::EventDescriptor::Prefix("a".into())),
            delay: None,
        })
    );
    assert_eq!(
        validate(&rows("t", "t", (Some("PT60S"), Some("PT1M")))),
        Err(ScxmlError::ConflictingTransitions {
            state: "a".into(),
            transition: 1,
            event: Some(scxml::EventDescriptor::Prefix("t".into())),
            delay: Some(scxml::IsoDuration::parse("PT1M").unwrap()),
        })
    );
    assert_eq!(
        validate(&rows("t", "t", (Some("PT1S"), Some("PT2S")))),
        Ok(())
    );
}

#[test]
fn a_prefix_of_a_sibling_is_a_warning() {
    let chart = shaped(|s| {
        s.transitions = vec![Transition::new("x", "f"), Transition::new("x.y", "f")];
    });
    assert_eq!(validate(&chart), Ok(()));
    assert_eq!(
        scxml::validate::warnings(&chart),
        [scxml::Warning::EventPrefixOverlap {
            state: "a".into(),
            transition: 1,
        }]
    );
}

#[test]
fn a_blank_if_condition_is_refused() {
    let blank_if = |cond: &str, else_if: &str| Action {
        kind: scxml::ActionKind::If {
            cond: cond.into(),
            actions: Vec::new(),
            else_ifs: vec![scxml::ElseIf {
                cond: else_if.into(),
                actions: Vec::new(),
            }],
            else_actions: None,
        },
    };
    let entry = shaped(|a| a.on_entry.push(blank_if(" ", "ok")));
    assert_eq!(
        validate(&entry),
        Err(ScxmlError::BlankIfCondition {
            state: "a".into(),
            transition: None,
        })
    );
    let in_transition = shaped(|a| a.transitions[0].actions.push(blank_if("ok", "")));
    assert_eq!(
        validate(&in_transition),
        Err(ScxmlError::BlankIfCondition {
            state: "a".into(),
            transition: Some(0),
        })
    );
    let document = parse_xml(&wrap(
        r#"<state id="a"><onentry><if cond=" "><raise event="x"/></if></onentry><transition event="go" target="f"/></state><final id="f"/>"#,
        "a",
    ))
    .unwrap();
    assert_eq!(
        validate(&document),
        Err(ScxmlError::BlankIfCondition {
            state: "a".into(),
            transition: None,
        })
    );
}

#[test]
fn model_warnings_are_listed_in_document_order() {
    use scxml::Warning;
    let several = shaped(|a| a.transitions[0].event = Some("x y".into()));
    assert_eq!(
        scxml::validate::warnings(&several),
        [Warning::SeveralEventDescriptors {
            state: "a".into(),
            transition: 0,
        }]
    );
    let nested = shaped(|a| {
        a.transitions[0].actions.push(Action {
            kind: scxml::ActionKind::Foreach {
                array: "xs".into(),
                item: "x".into(),
                index: None,
                actions: vec![Action::raise("e")],
            },
        });
        a.on_entry.push(Action::raise("top"));
    });
    assert_eq!(
        scxml::validate::warnings(&nested),
        [Warning::NestedRaise {
            state: "a".into(),
            transition: Some(0),
        }]
    );
    let history = parse_xml(&wrap(
        r#"<state id="p"><history id="h"/><state id="x"><transition event="go" target="f"/></state></state><final id="f"/>"#,
        "p",
    ))
    .unwrap();
    assert_eq!(
        scxml::validate::warnings(&history),
        [Warning::HistoryWithoutDefault("h".into())]
    );
    assert!(scxml::validate::warnings(&shaped(|_| {})).is_empty());
}

// ── Action nesting ─────────────────────────────────────────────────────────────

/// The way an action holds the action nested in it.
#[derive(Debug, Clone, Copy)]
enum Path {
    If,
    ElseIf,
    Else,
    Foreach,
}

/// An action whose innermost action lies `levels` levels below it, each level
/// through `path`, built from the inside out.
fn nested_action(levels: usize, path: Path) -> Action {
    use scxml::{ActionKind, ElseIf};

    let mut action = Action::raise("deep");
    for _ in 0..levels {
        let inner = vec![action];
        let kind = match path {
            Path::If => ActionKind::If {
                cond: "c".into(),
                actions: inner,
                else_ifs: Vec::new(),
                else_actions: None,
            },
            Path::ElseIf => ActionKind::If {
                cond: "c".into(),
                actions: Vec::new(),
                else_ifs: vec![ElseIf {
                    cond: "d".into(),
                    actions: inner,
                }],
                else_actions: None,
            },
            Path::Else => ActionKind::If {
                cond: "c".into(),
                actions: Vec::new(),
                else_ifs: Vec::new(),
                else_actions: Some(inner),
            },
            Path::Foreach => ActionKind::Foreach {
                array: "xs".into(),
                item: "x".into(),
                index: None,
                actions: inner,
            },
        };
        action = Action { kind };
    }
    action
}

/// The action list of a chart that holds the nested action.
#[derive(Debug, Clone, Copy)]
enum List {
    Entry,
    Exit,
    Initial,
    Transition,
    Finalize,
}

/// The chart `p > (a -> b)`, valid apart from `action`, which it holds in
/// `list`: `a`'s entry or exit actions, `p`'s initial actions, the actions of
/// `a`'s transition, or the `<finalize>` of an invocation of `a`.
fn chart_holding(list: List, action: Action) -> Statechart {
    let mut go = Transition::new("go", "b");
    let mut a = State::atomic("a");
    let mut initial = Vec::new();
    match list {
        List::Entry => a.on_entry.push(action),
        List::Exit => a.on_exit.push(action),
        List::Initial => initial.push(action),
        List::Transition => go.actions.push(action),
        List::Finalize => {
            let mut invoke = scxml::Invoke::new();
            invoke.finalize.push(action);
            a.invokes.push(invoke);
        }
    }
    a.transitions.push(go);
    let mut p = State::compound("p", "a", vec![a, State::final_state("b")]);
    p.initial_actions = initial;
    Statechart::new("p", vec![p])
}

/// The refusal of an action nested one level past the bound.
fn too_deep() -> ScxmlError {
    ScxmlError::LimitExceeded {
        what: scxml::Limit::ActionNesting,
        limit: 32,
        actual: 33,
    }
}

#[test]
fn validate_refuses_actions_nested_past_the_bound() {
    let at = chart_holding(
        List::Entry,
        nested_action(scxml::MAX_ACTION_DEPTH, Path::If),
    );
    assert_eq!(validate(&at), Ok(()));
    assert!(validate_all(&at).is_empty());

    let past = chart_holding(
        List::Entry,
        nested_action(scxml::MAX_ACTION_DEPTH + 1, Path::If),
    );
    assert_eq!(validate(&past), Err(too_deep()));
    assert_eq!(validate_all(&past), vec![too_deep()]);
}

#[test]
fn validate_refuses_deep_actions_inside_else_ifs_and_finalize() {
    let cases = [
        (List::Entry, Path::ElseIf),
        (List::Entry, Path::Else),
        (List::Entry, Path::Foreach),
        (List::Initial, Path::If),
        (List::Finalize, Path::If),
        (List::Finalize, Path::ElseIf),
        (List::Exit, Path::If),
        (List::Transition, Path::If),
    ];
    for (list, path) in cases {
        let at = chart_holding(list, nested_action(scxml::MAX_ACTION_DEPTH, path));
        assert_eq!(validate(&at), Ok(()), "{list:?} through {path:?}");
        let past = chart_holding(list, nested_action(scxml::MAX_ACTION_DEPTH + 1, path));
        assert_eq!(
            validate(&past),
            Err(too_deep()),
            "{list:?} through {path:?}"
        );
        assert_eq!(
            validate_all(&past),
            vec![too_deep()],
            "{list:?} through {path:?}"
        );
    }
}

#[cfg(feature = "validate")]
#[test]
fn validate_refuses_a_deep_action_tree_without_recursion() {
    // 256 KiB of stack and 100,000 levels of `<if>`: a check that recursed
    // once per level would overflow it.
    let (first, all) = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let chart = chart_holding(List::Entry, nested_action(100_000, Path::If));
            (validate(&chart), validate_all(&chart))
        })
        .expect("a thread")
        .join()
        .expect("validate returns on a small stack");
    assert_eq!(first, Err(too_deep()));
    assert_eq!(all, vec![too_deep()]);
}

#[test]
fn validate_refuses_an_empty_descriptor_as_resolve_does() {
    // Previously: validate accepted each chart below, which resolve refused.
    for event in ["", ".", ".*", "a .*", " \t"] {
        let chart = shaped(|a| a.transitions.insert(0, Transition::new(event, "f")));
        let refusal = ScxmlError::EmptyEventDescriptor {
            state: "a".into(),
            transition: 0,
            event: event.into(),
        };
        assert_eq!(validate(&chart), Err(refusal.clone()), "{event:?}");
        assert_eq!(validate_all(&chart).first(), Some(&refusal), "{event:?}");
        assert_eq!(
            scxml::resolve(&chart).map(|_| ()),
            Err(refusal),
            "{event:?}"
        );
    }
    // A descriptor list, a wildcard and a trailing `.*` are descriptors.
    for event in ["a b", "*", "a.*", "a."] {
        let chart = shaped(|a| a.transitions.insert(0, Transition::new(event, "f")));
        assert_eq!(validate(&chart), Ok(()), "{event:?}");
    }
}

#[test]
fn resolve_refuses_a_blank_if_condition_as_validate_does() {
    // Previously: resolve accepted the document and wrote the guard "".
    // White space is what resolve trims from a condition: a no-break space
    // and a line separator as well as XML's four characters.
    for cond in [" ", "\t\r\n", "", "\u{a0}", " \u{2028} "] {
        let document = wrap(
            &format!(
                r#"<state id="a"><onentry><if cond="{cond}"><raise event="x"/></if></onentry><transition event="go" target="f"/></state><final id="f"/>"#
            ),
            "a",
        );
        let chart = parse_xml(&document).unwrap();
        let refusal = ScxmlError::BlankIfCondition {
            state: "a".into(),
            transition: None,
        };
        assert_eq!(validate(&chart), Err(refusal.clone()), "{cond:?}");
        assert_eq!(scxml::resolve(&chart).map(|_| ()), Err(refusal), "{cond:?}");
    }
    let in_an_else_if = shaped(|a| {
        a.transitions[0].actions.push(Action {
            kind: scxml::ActionKind::If {
                cond: "ok".into(),
                actions: Vec::new(),
                else_ifs: vec![scxml::ElseIf {
                    cond: " ".into(),
                    actions: Vec::new(),
                }],
                else_actions: None,
            },
        });
    });
    let refusal = ScxmlError::BlankIfCondition {
        state: "a".into(),
        transition: Some(0),
    };
    assert_eq!(validate(&in_an_else_if), Err(refusal.clone()));
    assert_eq!(scxml::resolve(&in_an_else_if).map(|_| ()), Err(refusal));
}

#[test]
fn extension_data_the_xml_form_cannot_carry_is_refused() {
    // Guards the rule of extension data: a name that is not an XML name
    // without a colon, the crate's own `quorum` and a name one element
    // carries twice are refused, each where it stands; any other XML name
    // passes.
    use scxml::model::statechart::Extension;
    use scxml::{Field, TextFault};
    let ext = |name: &str| Extension {
        name: name.into(),
        value: "v".into(),
    };
    let named = |name: &str| shaped(|a| a.transitions[0].extensions.push(ext(name)));
    for name in ["note", "caf\u{e9}", "a.b-c_d", "\u{10000}"] {
        assert_eq!(validate(&named(name)), Ok(()), "{name:?}");
    }
    for (name, fault) in [
        ("", TextFault::Empty),
        ("a b", TextFault::Character(' ')),
        ("p:q", TextFault::Character(':')),
        ("1a", TextFault::Character('1')),
    ] {
        assert_eq!(
            validate(&named(name)),
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::ExtensionName,
                state: Some("a".into()),
                transition: Some(0),
                id: name.into(),
                fault,
            }),
            "{name:?}"
        );
    }
    let mut chart = shaped(|a| a.extensions = vec![ext("x"), ext("x")]);
    assert_eq!(
        validate(&chart),
        Err(ScxmlError::UnexpectedAttribute {
            element: "state".into(),
            attribute: "gnomes:x".into(),
            state: Some("a".into()),
        })
    );
    chart.states[0].extensions.clear();
    chart.extensions.push(ext("quorum"));
    assert_eq!(
        validate_all(&chart),
        [ScxmlError::UnexpectedAttribute {
            element: "scxml".into(),
            attribute: "gnomes:quorum".into(),
            state: None,
        }]
    );
}
