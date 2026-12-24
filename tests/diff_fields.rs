//! diff and is_equivalent see every field of the model. Every chart here is
//! built through the model API, so the file needs no feature.

use proptest::prelude::*;
use scxml::Extension;
use scxml::diff::{DiffKind, DiffPath, Difference, diff, is_equivalent};
use scxml::model::{
    Action, ActionKind, Binding, Content, DataItem, DataModel, DataValue, DoneData, ElseIf,
    HistoryKind, Invoke, InvokeData, InvokeSource, Param, ParamValue, SendMessage, State,
    Statechart, Transition, ValueOrExpr,
};

/// A chart with every field of the model set.
fn full_chart() -> Statechart {
    let mut a = State::atomic("a");
    a.on_entry.push(Action {
        kind: ActionKind::If {
            cond: "c".into(),
            actions: vec![Action::log(Some("in".into()), Some("count".into()))],
            else_ifs: vec![ElseIf {
                cond: "d".into(),
                actions: vec![Action::raise("x")],
            }],
            else_actions: None,
        },
    });
    a.on_exit.push(Action::raise("left"));
    a.transitions.push(
        Transition::new("go", "p")
            .with_guard("ready")
            .with_action(Action::send("s"))
            .with_action(Action {
                kind: ActionKind::Send {
                    message: SendMessage::Content(Content::Expr("body".into())),
                    target: None,
                    send_type: None,
                    id: None,
                    delay: None,
                },
            })
            .with_delay("PT1S")
            .with_quorum(2),
    );
    a.invokes.push(Invoke {
        source: Some(InvokeSource::Src(ValueOrExpr::Value("child.scxml".into()))),
        ..Invoke::new()
    });
    let mut p = State::compound("p", "p1", vec![State::atomic("p1"), State::atomic("p2")]);
    p.transitions.push(Transition::new("done", "z"));
    p.initial_actions.push(Action::raise("began"));
    let mut chart = Statechart::new("a", vec![a, p, State::final_state("z")]).with_datamodel(
        DataModel::new()
            .with_item(DataItem::with_expr("count", "0"))
            .with_item(DataItem::new("other")),
    );
    chart.name = Some("full".into());
    chart.binding = Binding::Early;
    chart.version = "1.0".into();
    chart
}

fn state<'a>(chart: &'a mut Statechart, id: &str) -> &'a mut State {
    chart.states.iter_mut().find(|s| s.id == id).unwrap()
}

fn paths(diffs: &[Difference]) -> Vec<String> {
    diffs.iter().map(|d| d.path.to_string()).collect()
}

/// One edit of a chart.
type Edit = Box<dyn Fn(&mut Statechart)>;

/// The first send of the first transition of `a`.
fn first_send(chart: &mut Statechart) -> &mut ActionKind {
    &mut state(chart, "a").transitions[0].actions[0].kind
}

#[test]
fn every_model_field_shows_in_the_diff() {
    let base = full_chart();
    let edits: Vec<(&str, Edit)> = vec![
        (
            "states.a.on_entry[1]",
            Box::new(|c| state(c, "a").on_entry.push(Action::script("x = 1"))),
        ),
        (
            "states.a.invokes[1]",
            Box::new(|c| state(c, "a").invokes.push(Invoke::new())),
        ),
        (
            "states.a.invokes[0].autoforward",
            Box::new(|c| state(c, "a").invokes[0].autoforward = true),
        ),
        (
            "states.a.invokes[0].finalize[0]",
            Box::new(|c| {
                state(c, "a").invokes[0]
                    .finalize
                    .push(Action::raise("done"))
            }),
        ),
        (
            "states.a.on_entry[0].actions[0].expr",
            Box::new(|c| {
                if let ActionKind::If { actions, .. } = &mut state(c, "a").on_entry[0].kind {
                    actions[0] = Action::log(Some("in".into()), None);
                }
            }),
        ),
        (
            "states.a.on_entry[0].else_ifs[0].actions[1]",
            Box::new(|c| {
                if let ActionKind::If { else_ifs, .. } = &mut state(c, "a").on_entry[0].kind {
                    else_ifs[0].actions.push(Action::raise("y"));
                }
            }),
        ),
        (
            "states.a.on_exit[0].event",
            Box::new(|c| state(c, "a").on_exit[0] = Action::raise("gone")),
        ),
        (
            "states.a.transitions[0].transition_type",
            Box::new(|c| {
                let t = &mut state(c, "a").transitions[0];
                *t = t.clone().internal();
            }),
        ),
        (
            "states.p.transitions[0].children_before",
            Box::new(|c| state(c, "p").transitions[0].children_before = 2),
        ),
        (
            "states.a.transitions[0].actions[0]",
            Box::new(|c| state(c, "a").transitions[0].actions[0] = Action::custom("warn")),
        ),
        (
            "states.a.transitions[0].actions[2]",
            Box::new(|c| {
                state(c, "a").transitions[0]
                    .actions
                    .push(Action::cancel("t1"))
            }),
        ),
        (
            "states.a.transitions[0].actions[0].id",
            Box::new(|c| {
                if let ActionKind::Send { id, .. } = first_send(c) {
                    *id = Some(ValueOrExpr::Value("t1".into()));
                }
            }),
        ),
        (
            "states.a.transitions[0].actions[0].send_type",
            Box::new(|c| {
                if let ActionKind::Send { send_type, .. } = first_send(c) {
                    *send_type = Some(ValueOrExpr::Expr("kind".into()));
                }
            }),
        ),
        (
            "states.a.transitions[0].actions[0].params[0]",
            Box::new(|c| {
                if let ActionKind::Send {
                    message: SendMessage::Event { params, .. },
                    ..
                } = first_send(c)
                {
                    params.push(Param {
                        name: "p".into(),
                        value: ParamValue::Expr("1".into()),
                    });
                }
            }),
        ),
        (
            "states.a.transitions[0].actions[1].content",
            Box::new(|c| {
                if let ActionKind::Send { message, .. } =
                    &mut state(c, "a").transitions[0].actions[1].kind
                {
                    *message = SendMessage::Content(Content::Inline("<x/>".into()));
                }
            }),
        ),
        (
            "states.a.transitions[0].actions[0].message",
            Box::new(|c| {
                if let ActionKind::Send { message, .. } = first_send(c) {
                    *message = SendMessage::Content(Content::Expr("body".into()));
                }
            }),
        ),
        (
            "states.p.initial[0]",
            Box::new(|c| state(c, "p").initial = vec!["p2".into()]),
        ),
        (
            "states.p.initial[1]",
            Box::new(|c| state(c, "p").initial.push("p2".into())),
        ),
        (
            "states.p.initial_actions[0].event",
            Box::new(|c| state(c, "p").initial_actions[0] = Action::raise("begun")),
        ),
        (
            "states.p.initial_actions[1]",
            Box::new(|c| state(c, "p").initial_actions.push(Action::raise("more"))),
        ),
        (
            "datamodel.count.value",
            Box::new(|c| c.datamodel.items[0].value = Some(DataValue::Expr("1".into()))),
        ),
        (
            "datamodel.other.value",
            Box::new(|c| c.datamodel.items[1].value = Some(DataValue::Src("data.json".into()))),
        ),
        (
            "states.p.datamodel.local",
            Box::new(|c| state(c, "p").datamodel.items.push(DataItem::new("local"))),
        ),
        (
            "datamodel.added",
            Box::new(|c| c.datamodel.items.push(DataItem::new("added"))),
        ),
        ("binding", Box::new(|c| c.binding = Binding::Late)),
        ("version", Box::new(|c| c.version = "1.1".into())),
        ("xmlns", Box::new(|c| c.xmlns = "urn:other".into())),
        ("name", Box::new(|c| c.name = None)),
        ("script", Box::new(|c| c.script = Some("var x = 0;".into()))),
        (
            "datamodel_language",
            Box::new(|c| c.datamodel_language = Some("ecmascript".into())),
        ),
        (
            "states.z.donedata",
            Box::new(|c| {
                state(c, "z").donedata = DoneData::Content(Content::Expr("result".into()))
            }),
        ),
        (
            "states.z.donedata.params[0]",
            Box::new(|c| {
                state(c, "z").donedata = DoneData::Params(vec![Param {
                    name: "r".into(),
                    value: ParamValue::Location("result".into()),
                }])
            }),
        ),
    ];
    for (path, edit) in edits {
        let mut changed = base.clone();
        edit(&mut changed);
        assert_ne!(changed, base, "the edit for {path} changes nothing");
        let diffs = diff(&base, &changed);
        assert!(
            paths(&diffs).iter().any(|held| held == path),
            "no difference at {path}: {diffs:#?}"
        );
        assert!(!is_equivalent(&base, &changed), "{path}");
        let back = diff(&changed, &base);
        assert!(
            paths(&back).iter().any(|held| held == path),
            "no difference at {path} the other way: {back:#?}"
        );
    }
}

#[test]
fn a_nested_difference_is_reported_once_at_its_deepest_path() {
    // An else-if tree 30 levels deep, around a raise of `leaf`.
    let tree = |leaf: &str| {
        let mut action = Action::raise(leaf);
        for _ in 0..30 {
            action = Action {
                kind: ActionKind::If {
                    cond: "c".into(),
                    actions: Vec::new(),
                    else_ifs: vec![ElseIf {
                        cond: "d".into(),
                        actions: vec![action],
                    }],
                    else_actions: None,
                },
            };
        }
        action
    };
    let chart = |leaf: &str| {
        let mut s = State::final_state("f");
        s.on_entry.push(tree(leaf));
        Statechart::new("f", vec![s])
    };
    let diffs = diff(&chart("one"), &chart("two"));
    let mut expected = String::from("states.f.on_entry[0]");
    for _ in 0..30 {
        expected.push_str(".else_ifs[0].actions[0]");
    }
    expected.push_str(".event");
    assert_eq!(paths(&diffs), [expected.as_str()], "{diffs:#?}");
}

#[test]
fn action_contents_show_in_the_diff() {
    let base = full_chart();
    let nested = |cond: &str, actions: Vec<Action>, else_ifs: Vec<ElseIf>, else_actions| Action {
        kind: scxml::model::ActionKind::If {
            cond: cond.into(),
            actions,
            else_ifs,
            else_actions,
        },
    };
    let with_if = |action: Action| {
        let mut chart = base.clone();
        state(&mut chart, "a").on_entry.push(action);
        chart
    };
    let one = with_if(nested("x", vec![Action::raise("e")], vec![], None));
    let other = with_if(nested("y", vec![Action::raise("e")], vec![], None));
    let third = with_if(nested("x", vec![Action::raise("f")], vec![], None));
    let fourth = with_if(nested(
        "x",
        vec![Action::raise("e")],
        vec![ElseIf {
            cond: "z".into(),
            actions: vec![],
        }],
        None,
    ));
    let fifth = with_if(nested("x", vec![Action::raise("e")], vec![], Some(vec![])));

    for (changed, path) in [
        (&other, "states.a.on_entry[1].cond"),
        (&third, "states.a.on_entry[1].actions[0].event"),
        (&fourth, "states.a.on_entry[1].else_ifs[0]"),
        (&fifth, "states.a.on_entry[1].else_actions"),
    ] {
        let diffs = diff(&one, changed);
        assert_eq!(paths(&diffs), [path], "{diffs:#?}");
    }
    let mut history = base.clone();
    let p = state(&mut history, "p");
    p.children.push(State::history("h", HistoryKind::Shallow));
    let mut deep = history.clone();
    state(&mut deep, "p").children[2] = State::history("h", HistoryKind::Deep);
    assert!(
        paths(&diff(&history, &deep))
            .iter()
            .any(|held| held == "states.p.children.h.kind")
    );
}

#[test]
fn added_and_removed_transitions_are_reported_by_content() {
    let base = full_chart();
    let mut more = base.clone();
    state(&mut more, "p")
        .transitions
        .push(Transition::new("back", "a").with_guard("allowed"));

    let diffs = diff(&base, &more);
    let added: Vec<&Difference> = diffs
        .iter()
        .filter(|d| matches!(d.kind, DiffKind::Added { .. }))
        .collect();
    assert_eq!(added.len(), 1, "{diffs:#?}");
    assert_eq!(added[0].path.to_string(), "states.p.transitions.new[1]");
    let DiffKind::Added { value } = &added[0].kind else {
        unreachable!()
    };
    assert!(
        value.contains("back") && value.contains("allowed") && value.contains("\"a\""),
        "{value}"
    );
    assert!(
        !diffs
            .iter()
            .any(|d| d.path.to_string().ends_with("transitions.len")),
        "{diffs:#?}"
    );

    let removed = diff(&more, &base);
    assert!(
        removed
            .iter()
            .any(|d| d.path.to_string() == "states.p.transitions.old[1]"
                && matches!(&d.kind, DiffKind::Removed { value } if value.contains("back"))),
        "{removed:#?}"
    );

    // A transition put in front of another is one added transition, not a
    // change to every transition after it.
    let mut front = base.clone();
    state(&mut front, "p")
        .transitions
        .insert(0, Transition::new("first", "z"));
    let diffs = diff(&base, &front);
    assert_eq!(diffs.len(), 1, "{diffs:#?}");
    assert!(matches!(&diffs[0].kind, DiffKind::Added { value } if value.contains("first")));
}

/// A transition is paired with its equal whatever its actions hold, so one added beside it is the
/// only difference.
#[test]
fn a_transition_with_nested_actions_is_paired_with_its_equal() {
    let branch = |cond: &str, event: &str| ElseIf {
        cond: cond.into(),
        actions: vec![Action::raise(event)],
    };
    let choice = |else_actions| Action {
        kind: ActionKind::If {
            cond: "c".into(),
            actions: vec![Action::raise("first")],
            else_ifs: vec![branch("d", "second"), branch("e", "third")],
            else_actions,
        },
    };
    let each = Action {
        kind: ActionKind::Foreach {
            array: "list".into(),
            item: "x".into(),
            index: Some("i".into()),
            actions: vec![choice(None), Action::script("x = 1")],
        },
    };
    let mut go = Transition::new("go", "z");
    go.actions = vec![choice(Some(vec![Action::cancel("one")])), each];
    let chart = |transitions: Vec<Transition>| {
        let mut s = State::atomic("s");
        s.transitions = transitions;
        Statechart::new("s", vec![s, State::final_state("z")])
    };
    let one = chart(vec![go.clone()]);
    let two = chart(vec![Transition::new("more", "z"), go]);
    assert_eq!(paths(&diff(&one, &two)), ["states.s.transitions.new[0]"]);
    assert_eq!(paths(&diff(&two, &one)), ["states.s.transitions.old[0]"]);
}

#[test]
fn a_transitions_place_is_compared_where_it_stands() {
    // `p` has two children. A count past them places a transition after the
    // last, as 2 does, and a transition stands no earlier than the one
    // written before it, so these counts place the transitions alike.
    let placed = |counts: &[u32]| {
        let mut chart = full_chart();
        let p = state(&mut chart, "p");
        p.transitions.push(Transition::new("again", "z"));
        for (t, &count) in p.transitions.iter_mut().zip(counts) {
            t.children_before = count;
        }
        chart
    };
    for (a, b) in [([5, 0], [2, 0]), ([2, 0], [2, 2]), ([1, 0], [1, 1])] {
        assert_eq!(diff(&placed(&a), &placed(&b)), vec![], "{a:?} and {b:?}");
        assert!(is_equivalent(&placed(&a), &placed(&b)), "{a:?} and {b:?}");
    }
    // A move is reported with the places, not the counts.
    let moved = diff(&placed(&[0, 0]), &placed(&[0, 9]));
    assert_eq!(paths(&moved), ["states.p.transitions[1].children_before"]);
    assert_eq!(
        moved[0].kind,
        DiffKind::Changed {
            old: "0".into(),
            new: "2".into()
        }
    );
    // Transitions paired by content when one is added keep the same rule.
    let mut longer = placed(&[5, 0]);
    state(&mut longer, "p")
        .transitions
        .push(Transition::new("more", "z"));
    assert_eq!(
        paths(&diff(&placed(&[2, 2]), &longer)),
        ["states.p.transitions.new[2]"]
    );
}

/// The place of a transition is compared by the children before it whether or not the two states
/// have as many transitions.
#[test]
fn a_transition_that_crosses_a_child_is_reported_when_another_is_added() {
    let chart = |children: [&str; 2], more: bool| {
        let children = children.map(State::atomic).to_vec();
        let mut p = State::compound("p", "c1", children);
        p.transitions = vec![
            Transition::new("first", "z"),
            Transition::new("go", "z").with_children_before(1),
        ];
        if more {
            let last = Transition::new("more", "z").with_children_before(2);
            p.transitions.push(last);
        }
        Statechart::new("p", vec![p, State::final_state("z")])
    };
    let described = |event: &str, place: &str| {
        format!(
            "event=Some({event:?}) guard=None targets=[\"z\"] type=External actions=[] \
             delay=None quorum=None{place}"
        )
    };
    let more = described("more", " children_before=2");
    let after = described("go", " children_before=1, after \"c1\"");
    let before = described("go", " children_before=1, before \"c1\"");
    let at = |last: &str| format!("states.p.transitions.{last}");
    let (short, long) = (chart(["c1", "c2"], false), chart(["c2", "c1"], true));
    let added = |value: &str| DiffKind::Added {
        value: value.into(),
    };
    let removed = |value: &str| DiffKind::Removed {
        value: value.into(),
    };
    assert_eq!(
        texts(diff(&short, &long)),
        [
            (at("old[1]"), removed(&after)),
            (at("new[1]"), added(&before)),
            (at("new[2]"), added(&more)),
        ]
    );
    assert_eq!(
        texts(diff(&long, &short)),
        [
            (at("old[1]"), removed(&before)),
            (at("old[2]"), removed(&more)),
            (at("new[1]"), added(&after)),
        ]
    );
    // With the children in one order, the transition keeps its place.
    let same = chart(["c1", "c2"], true);
    assert_eq!(texts(diff(&short, &same)), [(at("new[2]"), added(&more))]);
}

#[test]
fn child_order_matters_only_without_an_explicit_initial() {
    let children = || vec![State::atomic("c1"), State::atomic("c2")];
    let reversed = || vec![State::atomic("c2"), State::atomic("c1")];

    let with_initial = Statechart::new("p", vec![State::compound("p", "c1", children())]);
    let reordered = Statechart::new("p", vec![State::compound("p", "c1", reversed())]);
    assert_eq!(diff(&with_initial, &reordered), vec![]);

    let without = |c: Vec<State>| {
        let mut p = State::compound("p", "c1", c);
        p.initial.clear();
        Statechart::new("p", vec![p])
    };
    let diffs = diff(&without(children()), &without(reversed()));
    assert!(!diffs.is_empty());
    assert!(
        diffs
            .iter()
            .all(|d| d.path.to_string().starts_with("states.p.children")),
        "{diffs:#?}"
    );
}

/// A chart of the one state `s`, as `edit` leaves it.
fn one_state(edit: impl FnOnce(&mut State)) -> Statechart {
    let mut s = State::final_state("s");
    edit(&mut s);
    Statechart::new("s", vec![s])
}

fn param(name: &str, expr: &str) -> Param {
    Param {
        name: name.into(),
        value: ParamValue::Expr(expr.into()),
    }
}

/// Each pair differs in one value alone, and `diff` gives that value on both sides at its own
/// path, not the element that holds it.
#[test]
fn a_changed_value_is_reported_at_its_own_path() {
    let entry = |action: Action| one_state(|s| s.on_entry = vec![action]);
    let invoke = |data: InvokeData| {
        one_state(|s| {
            s.invokes = vec![Invoke {
                data,
                ..Invoke::new()
            }];
        })
    };
    let names = |list: &[&str]| {
        let names = list.iter().map(|&name| name.into()).collect();
        invoke(InvokeData::Namelist(names))
    };
    let params = |expr| invoke(InvokeData::Params(vec![param("p", "0"), param("q", expr)]));
    let done =
        |expr: &str| one_state(|s| s.donedata = DoneData::Content(Content::Expr(expr.into())));
    let cases = [
        (
            entry(Action::cancel("one")),
            entry(Action::cancel("two")),
            "on_entry[0].sendid",
            [r#"Value("one")"#, r#"Value("two")"#],
        ),
        (
            entry(Action::script("x = 1")),
            entry(Action::script("x = 2")),
            "on_entry[0].content",
            [r#""x = 1""#, r#""x = 2""#],
        ),
        (
            done("one"),
            done("two"),
            "donedata.content",
            [r#"Expr("one")"#, r#"Expr("two")"#],
        ),
        (
            names(&["x", "y"]),
            names(&["x", "z"]),
            "invokes[0].data.namelist",
            [r#"["x", "y"]"#, r#"["x", "z"]"#],
        ),
        (
            params("1"),
            params("2"),
            "invokes[0].data.params[1]",
            [
                r#"Param { name: "q", value: Expr("1") }"#,
                r#"Param { name: "q", value: Expr("2") }"#,
            ],
        ),
    ];
    for (one, other, path, [old, new]) in cases {
        let changed = |old: &str, new: &str| {
            let (old, new) = (old.into(), new.into());
            [(format!("states.s.{path}"), DiffKind::Changed { old, new })]
        };
        assert_eq!(texts(diff(&one, &other)), changed(old, new));
        assert_eq!(texts(diff(&other, &one)), changed(new, old));
        for chart in [&one, &other] {
            assert_eq!(diff(chart, chart), vec![], "{path}");
        }
    }
}

/// An `<elseif>` and an invocation only one chart has are reported with what they hold.
#[test]
fn an_added_branch_or_invocation_is_reported_by_content() {
    let branches = |else_ifs: Vec<ElseIf>| {
        let kind = ActionKind::If {
            cond: "c".into(),
            actions: Vec::new(),
            else_ifs,
            else_actions: None,
        };
        one_state(|s| s.on_entry = vec![Action { kind }])
    };
    let branch = ElseIf {
        cond: "d".into(),
        actions: vec![Action::raise("inner")],
    };
    let invokes = |invokes: Vec<Invoke>| one_state(|s| s.invokes = invokes);
    let invocation = Invoke {
        id: Some(ValueOrExpr::Value("child".into())),
        data: InvokeData::Params(vec![param("p", "1")]),
        finalize: vec![Action::raise("ended")],
        ..Invoke::new()
    };
    let cases = [
        (
            branches(Vec::new()),
            branches(vec![branch]),
            "states.s.on_entry[0].else_ifs[0]",
            vec!["elseif", "\"d\"", "inner"],
        ),
        (
            invokes(Vec::new()),
            invokes(vec![invocation]),
            "states.s.invokes[0]",
            vec!["invoke", "child", "\"p\"", "ended"],
        ),
    ];
    for (without, with, path, held) in cases {
        let (added, removed) = (diff(&without, &with), diff(&with, &without));
        assert_eq!(paths(&added), [path]);
        assert_eq!(paths(&removed), [path]);
        let DiffKind::Added { value } = &added[0].kind else {
            panic!("{added:#?}")
        };
        for text in held {
            assert!(value.contains(text), "{text} in {value}");
        }
        let value = value.clone();
        assert_eq!(removed[0].kind, DiffKind::Removed { value });
    }
}

/// The text of an added action names every field, whatever its kind, and so does the text of a
/// transition that holds it.
#[test]
fn an_added_action_is_described_by_every_field() {
    let send = Action {
        kind: ActionKind::Send {
            message: SendMessage::Content(Content::Inline("m".into())),
            target: Some(ValueOrExpr::Value("t".into())),
            send_type: Some(ValueOrExpr::Expr("k".into())),
            id: None,
            delay: Some(ValueOrExpr::Value("1s".into())),
        },
    };
    let mut custom = Action::custom("own");
    if let ActionKind::Custom { params, .. } = &mut custom.kind {
        params.push(("p".into(), "1".into()));
    }
    let branch = |cond: &str, actions: Vec<Action>| ElseIf {
        cond: cond.into(),
        actions,
    };
    let choice = |else_ifs, else_actions| Action {
        kind: ActionKind::If {
            cond: "c".into(),
            actions: vec![Action::raise("a"), Action::raise("b")],
            else_ifs,
            else_actions,
        },
    };
    let each = Action {
        kind: ActionKind::Foreach {
            array: "list".into(),
            item: "x".into(),
            index: Some("i".into()),
            actions: vec![Action::script("x")],
        },
    };
    let cases = [
        (Action::raise("e"), r#"raise event="e""#),
        (
            send,
            r#"send message=Content(Inline("m")) target=Some(Value("t")) type=Some(Expr("k")) id=None delay=Some(Value("1s"))"#,
        ),
        (
            Action::assign("x", "1"),
            r#"assign location="x" value=Expr("1")"#,
        ),
        (
            Action::log(Some("l".into()), None),
            r#"log label=Some("l") expr=None"#,
        ),
        (Action::cancel("t"), r#"cancel sendid=Value("t")"#),
        (Action::script("x = 1"), r#"script content="x = 1""#),
        (custom, r#"custom name="own" params=[("p", "1")]"#),
        (
            choice(Vec::new(), None),
            r#"if cond="c" actions=[raise event="a", raise event="b"] else_ifs=[] else=none"#,
        ),
        (
            choice(
                vec![
                    branch("d", vec![Action::raise("e")]),
                    branch("f", Vec::new()),
                ],
                Some(vec![Action::raise("g")]),
            ),
            r#"if cond="c" actions=[raise event="a", raise event="b"] else_ifs=[elseif cond="d" actions=[raise event="e"], elseif cond="f" actions=[]] else=[raise event="g"]"#,
        ),
        (
            each,
            r#"foreach array="list" item="x" index=Some("i") actions=[script content="x"]"#,
        ),
    ];
    let none = one_state(|_| {});
    for (action, text) in cases {
        let entry = one_state(|s| s.on_entry = vec![action.clone()]);
        let value = text.to_string();
        assert_eq!(
            texts(diff(&none, &entry)),
            [("states.s.on_entry[0]".into(), DiffKind::Added { value })]
        );

        let mut t = Transition::new("go", "s");
        t.actions = vec![action];
        let extension = |name: &str| Extension {
            name: name.into(),
            value: "v".into(),
        };
        t.extensions = vec![extension("one"), extension("two")];
        let held = one_state(|s| s.transitions = vec![t]);
        let value = format!(
            "event=Some(\"go\") guard=None targets=[\"s\"] type=External actions=[{text}] \
             delay=None quorum=None extensions=[gnomes:one=\"v\", gnomes:two=\"v\"]"
        );
        assert_eq!(
            texts(diff(&none, &held)),
            [(
                "states.s.transitions.new[0]".into(),
                DiffKind::Added { value }
            )]
        );
    }
}

// ── Order ───────────────────────────────────────────────────────────────

fn with_data(items: Vec<DataItem>) -> Statechart {
    Statechart::new("s", vec![State::final_state("s")]).with_datamodel(DataModel { items })
}

#[test]
fn data_item_order_shows_in_the_diff() {
    let a = with_data(vec![
        DataItem::with_expr("x", "1"),
        DataItem::with_expr("y", "x + 1"),
    ]);
    let b = with_data(vec![
        DataItem::with_expr("y", "x + 1"),
        DataItem::with_expr("x", "1"),
    ]);
    assert!(!is_equivalent(&a, &b));
    assert_eq!(
        texts(diff(&a, &b)),
        [(
            "datamodel".to_string(),
            DiffKind::Changed {
                old: "\"x\", \"y\"".into(),
                new: "\"y\", \"x\"".into(),
            },
        )]
    );

    // An item added at the end keeps the order of the others.
    let mut more = a.clone();
    more.datamodel.items.push(DataItem::new("z"));
    assert_eq!(paths(&diff(&a, &more)), ["datamodel.z"]);
}

#[test]
fn an_added_or_renamed_data_item_names_its_position() {
    let a = with_data(vec![DataItem::with_expr("x", "1")]);
    let after = with_data(vec![
        DataItem::with_expr("x", "1"),
        DataItem::with_expr("z", "x * 2"),
    ]);
    let before = with_data(vec![
        DataItem::with_expr("z", "x * 2"),
        DataItem::with_expr("x", "1"),
    ]);
    assert_ne!(diff(&a, &after), diff(&a, &before));
    assert!(
        matches!(&diff(&a, &before)[..], [Difference { kind: DiffKind::Added { value }, .. }] if value.contains(" at 0 ")),
        "{:#?}",
        diff(&a, &before)
    );
    // The removal of an item names where it stood.
    assert_ne!(diff(&after, &a), diff(&before, &a));

    // A rename, placed before or after the other item.
    let a = with_data(vec![
        DataItem::with_expr("x", "1"),
        DataItem::with_expr("y", "x + 1"),
    ]);
    let first = with_data(vec![
        DataItem::with_expr("w", "1"),
        DataItem::with_expr("y", "w + 1"),
    ]);
    let second = with_data(vec![
        DataItem::with_expr("y", "w + 1"),
        DataItem::with_expr("w", "1"),
    ]);
    assert_ne!(diff(&a, &first), diff(&a, &second));
}

#[test]
fn repeated_data_ids_are_matched_by_position() {
    let c = with_data(vec![
        DataItem::with_expr("x", "1"),
        DataItem::with_expr("y", "x + 1"),
        DataItem::with_expr("x", "5"),
    ]);
    let d = with_data(vec![
        DataItem::with_expr("y", "x + 1"),
        DataItem::with_expr("x", "5"),
    ]);
    assert!(!is_equivalent(&c, &d));
    let diffs = diff(&c, &d);
    assert!(
        diffs.iter().any(|e| e.path.to_string() == "datamodel.x[1]"
            && matches!(&e.kind, DiffKind::Removed { value } if value.contains("\"5\""))),
        "{diffs:#?}"
    );
    assert!(
        paths(&diffs).iter().any(|held| held == "datamodel.x.value"),
        "{diffs:#?}"
    );

    // Only the count of a repeated id differs.
    let once = with_data(vec![DataItem::with_expr("x", "1")]);
    let twice = with_data(vec![
        DataItem::with_expr("x", "1"),
        DataItem::with_expr("x", "1"),
    ]);
    assert_eq!(paths(&diff(&once, &twice)), ["datamodel.x[1]"]);
    assert_eq!(paths(&diff(&twice, &once)), ["datamodel.x[1]"]);
}

#[test]
fn parallel_region_order_shows_in_the_diff() {
    let region = |id: &str, to: &str| {
        let mut r = State::atomic(id);
        r.transitions.push(Transition::new("e", to));
        r
    };
    let chart = |regions: Vec<State>| {
        Statechart::new(
            "p",
            vec![
                State::parallel("p", regions),
                State::final_state("x"),
                State::final_state("y"),
            ],
        )
    };
    let a = chart(vec![region("r1", "x"), region("r2", "y")]);
    let b = chart(vec![region("r2", "y"), region("r1", "x")]);
    assert!(!is_equivalent(&a, &b));
    assert_eq!(
        texts(diff(&a, &b)),
        [(
            "states.p.children".to_string(),
            DiffKind::Changed {
                old: "\"r1\", \"r2\"".into(),
                new: "\"r2\", \"r1\"".into(),
            },
        )]
    );

    // A history state among the regions is not a region: its place is not
    // compared.
    let with_history = |at: usize| {
        let mut regions = vec![region("r1", "x"), region("r2", "y")];
        regions.insert(at, State::history("h", HistoryKind::Deep));
        chart(regions)
    };
    assert_eq!(diff(&with_history(0), &with_history(2)), vec![]);
}

#[test]
fn transition_order_shows_when_a_transition_is_also_added() {
    let mk = |ts: Vec<Transition>| {
        let mut s = State::atomic("s");
        s.transitions = ts;
        Statechart::new(
            "s",
            vec![
                s,
                State::final_state("x"),
                State::final_state("y"),
                State::final_state("z"),
            ],
        )
    };
    let g1 = || Transition::new("go", "x").with_guard("g1");
    let g2 = || Transition::new("go", "y").with_guard("g2");
    let a = mk(vec![g1(), g2()]);
    let b = mk(vec![g2(), g1(), Transition::new("stop", "z")]);
    let order = (
        "states.s.transitions".to_string(),
        DiffKind::Changed {
            old: "0, 1".into(),
            new: "1, 0".into(),
        },
    );
    let diffs = diff(&a, &b);
    assert!(texts(diffs.clone()).contains(&order), "{diffs:#?}");
    assert!(
        diffs
            .iter()
            .any(|d| d.path.to_string() == "states.s.transitions.new[2]"
                && matches!(&d.kind, DiffKind::Added { value } if value.contains("stop"))),
        "{diffs:#?}"
    );
    assert_eq!(diffs.len(), 2, "{diffs:#?}");

    // The same when a transition is removed.
    let c = mk(vec![g1(), g2(), Transition::new("stop", "z")]);
    let d = mk(vec![g2(), g1()]);
    let diffs = diff(&c, &d);
    assert!(texts(diffs.clone()).contains(&order), "{diffs:#?}");
    assert_eq!(diffs.len(), 2, "{diffs:#?}");
}

#[test]
fn repeated_equal_transitions_pair_in_order() {
    let mk = |ts: Vec<Transition>| {
        let mut s = State::atomic("s");
        s.transitions = ts;
        Statechart::new("s", vec![s, State::final_state("x")])
    };
    let t = || Transition::new("go", "x");
    let u = || Transition::new("go", "x").with_guard("g");
    // a: t u t; b: t u t t. The first three pair in order, the last is added.
    let diffs = diff(&mk(vec![t(), u(), t()]), &mk(vec![t(), u(), t(), t()]));
    assert_eq!(paths(&diffs), ["states.s.transitions.new[3]"], "{diffs:#?}");
    // a: t u; b: u t t. t pairs with b[1], u with b[0]: the order changed.
    let diffs = diff(&mk(vec![t(), u()]), &mk(vec![u(), t(), t()]));
    assert!(
        paths(&diffs)
            .iter()
            .any(|held| held == "states.s.transitions"),
        "{diffs:#?}"
    );
}

#[test]
fn sibling_states_with_one_id_are_all_compared() {
    let mut first = State::atomic("x");
    first.transitions.push(Transition::new("go", "y"));
    let a = Statechart::new(
        "x",
        vec![first.clone(), State::atomic("x"), State::final_state("y")],
    );
    let b = Statechart::new("x", vec![State::atomic("x"), State::final_state("y")]);
    assert!(!is_equivalent(&a, &b));
    let diffs = diff(&a, &b);
    assert!(
        diffs
            .iter()
            .any(|d| d.path.to_string() == "states.x[1]"
                && matches!(d.kind, DiffKind::Removed { .. })),
        "{diffs:#?}"
    );
    // The transition of the first x is compared with the first x of b.
    assert!(
        diffs
            .iter()
            .any(|d| d.path.to_string().starts_with("states.x.transitions")
                && matches!(&d.kind, DiffKind::Removed { value } if value.contains("go"))),
        "{diffs:#?}"
    );

    // One level down, inside a compound state with an explicit initial.
    let nest = |children: Vec<State>| {
        Statechart::new(
            "p",
            vec![State::compound("p", "x", children), State::final_state("y")],
        )
    };
    let a = nest(vec![first, State::atomic("x")]);
    let b = nest(vec![State::atomic("x")]);
    assert!(!is_equivalent(&a, &b));
    assert!(
        paths(&diff(&a, &b))
            .iter()
            .any(|held| held == "states.p.children.x[1]"),
        "{:#?}",
        diff(&a, &b)
    );
    assert!(is_equivalent(&a, &a.clone()));
}

// ── Paths ───────────────────────────────────────────────────────────────

/// A state `a` with the child `b`, and a top-level state whose id is the
/// path text of that child, `a.children.b`.
fn dotted_ids() -> Statechart {
    let mut b = State::atomic("b");
    b.transitions.push(Transition::new("go", "a.children.b"));
    let mut top = State::atomic("a.children.b");
    top.transitions.push(Transition::new("back", "a"));
    Statechart::new("a", vec![State::compound("a", "b", vec![b]), top])
}

#[test]
fn ids_with_dots_give_distinct_paths() {
    let base = dotted_ids();
    let mut nested = base.clone();
    nested.states[0].children[0].transitions[0].guard = Some("ok".into());
    let mut top = base.clone();
    top.states[1].transitions[0].guard = Some("ok".into());
    let (one, other) = (diff(&base, &nested), diff(&base, &top));
    assert_eq!(paths(&one), ["states.a.children.b.transitions[0].guard"]);
    assert_eq!(
        paths(&other),
        ["states[\"a.children.b\"].transitions[0].guard"]
    );

    let data = |items: Vec<DataItem>| {
        Statechart::new("s", vec![State::final_state("s")]).with_datamodel(DataModel { items })
    };
    let base = data(vec![
        DataItem::with_expr("x", "1"),
        DataItem::with_expr("x.expr", "1"),
    ]);
    let changed = data(vec![
        DataItem::with_expr("x", "2"),
        DataItem::with_expr("x.expr", "1"),
    ]);
    let removed = data(vec![DataItem::with_expr("x", "1")]);
    assert_eq!(paths(&diff(&base, &changed)), ["datamodel.x.value"]);
    assert_eq!(paths(&diff(&base, &removed)), ["datamodel[\"x.expr\"]"]);
}

#[test]
fn a_removed_and_an_added_transition_never_share_a_path() {
    let mk = |ts: Vec<Transition>| {
        let mut s = State::atomic("s");
        s.transitions = ts;
        Statechart::new(
            "s",
            vec![
                s,
                State::final_state("x"),
                State::final_state("y"),
                State::final_state("z"),
            ],
        )
    };
    let a = mk(vec![
        Transition::new("go", "x"),
        Transition::new("back", "y"),
    ]);
    let b = mk(vec![
        Transition::new("go", "x"),
        Transition::new("stop", "z"),
        Transition::new("halt", "z"),
    ]);
    let diffs = diff(&a, &b);
    // No two differences share a path, as a value or as text.
    let values: std::collections::HashSet<&DiffPath> = diffs.iter().map(|d| &d.path).collect();
    assert_eq!(values.len(), diffs.len(), "{diffs:#?}");
    let by_path: std::collections::BTreeMap<String, &DiffKind> = diffs
        .iter()
        .map(|d| (d.path.to_string(), &d.kind))
        .collect();
    assert_eq!(by_path.len(), diffs.len(), "{diffs:#?}");
    assert!(
        matches!(by_path.get("states.s.transitions.old[1]"), Some(DiffKind::Removed { value }) if value.contains("back")),
        "{diffs:#?}"
    );
    assert!(
        matches!(by_path.get("states.s.transitions.new[1]"), Some(DiffKind::Added { value }) if value.contains("stop")),
        "{diffs:#?}"
    );
}

#[test]
fn every_id_gives_its_own_path() {
    let ids = [
        "a",
        "a.b",
        "a[0]",
        "[0]",
        "a]",
        "\"",
        "a\"]",
        "\\",
        "a\\\"",
        "",
        " ",
        ".",
        "children",
        "a.kind",
        "a.initial",
        "x\u{1}",
    ];
    let base = Statechart::new("s", vec![State::final_state("s")]);
    let with = |id: &str| {
        let mut chart = base.clone();
        chart.states.push(State::atomic(id));
        chart
    };
    // The path of each state, as a value and as text.
    let mut states = std::collections::HashMap::new();
    let mut texts = std::collections::HashMap::new();
    for id in ids {
        let diffs = diff(&base, &with(id));
        assert_eq!(diffs.len(), 1, "{id:?}: {diffs:#?}");
        let path = diffs[0].path.clone();
        if let Some(other) = texts.insert(path.to_string(), id) {
            panic!("{id:?} and {other:?} share the path {path}");
        }
        if let Some(other) = states.insert(path, id) {
            panic!("{id:?} and {other:?} share the path {:?}", diffs[0].path);
        }
    }
    // The path of a field of a state is never the path of a state.
    for id in ids {
        let added = with(id);
        let mut changed = added.clone();
        changed.states[1].initial = vec!["z".into()];
        changed.states[1].kind = scxml::model::StateKind::Final;
        for d in diff(&added, &changed) {
            if let Some(other) = states.get(&d.path) {
                panic!("a field of {id:?} has the path of the state {other:?}: {d:?}");
            }
            if let Some(other) = texts.get(&d.path.to_string()) {
                panic!("a field of {id:?} has the text of the path of {other:?}: {d:?}");
            }
        }
    }
}

#[test]
fn child_order_is_reported_at_the_children_list() {
    let without = |c: Vec<State>| {
        let mut p = State::compound("p", "c1", c);
        p.initial.clear();
        Statechart::new("p", vec![p])
    };
    let one = without(vec![State::atomic("c1"), State::atomic("c2")]);
    let mut other = without(vec![State::atomic("c2"), State::atomic("c1")]);
    assert_eq!(paths(&diff(&one, &other)), ["states.p.children"]);
    // A child named `order` is a child, not the order of the list.
    other.states[0].children.push(State::atomic("order"));
    let diffs = diff(&one, &other);
    assert!(
        diffs
            .iter()
            .any(|d| d.path.to_string() == "states.p.children.order"
                && matches!(d.kind, DiffKind::Added { .. })),
        "{diffs:#?}"
    );
    assert!(
        diffs
            .iter()
            .all(|d| d.path.to_string() != "states.p.children.order"
                || matches!(d.kind, DiffKind::Added { .. })),
        "{diffs:#?}"
    );
}

/// The order of the children is compared only where it decides a run, so children in another
/// order are no difference of their own in any of these.
#[test]
fn child_order_that_decides_nothing_is_not_reported() {
    let history = |id: &str, actions: Vec<Action>| {
        let mut default = Transition::eventless("c1");
        default.actions = actions;
        let mut h = State::history(id, HistoryKind::Shallow);
        h.transitions = vec![default];
        h
    };
    let acting = |id: &str| {
        let mut state = State::atomic(id);
        let mut t = Transition::new("e", "c1");
        t.actions = vec![Action::raise("x")];
        state.transitions = vec![t];
        state
    };
    let chart = |initial: &str, children| {
        Statechart::new("p", vec![State::compound("p", initial, children)])
    };
    let reversed = |initial: &str, mut children: Vec<State>| {
        children.reverse();
        chart(initial, children)
    };
    let atoms = || vec![State::atomic("c1"), State::atomic("c2")];
    for (what, initial, children) in [
        (
            "the initial names a history state that has a default",
            "h",
            [vec![history("h", vec![])], atoms()].concat(),
        ),
        (
            "history states whose defaults run nothing",
            "c1",
            [atoms(), vec![history("h1", vec![]), history("h2", vec![])]].concat(),
        ),
        (
            "children whose own transitions run actions",
            "c1",
            vec![acting("c1"), acting("c2")],
        ),
    ] {
        let (one, other) = (
            chart(initial, children.clone()),
            reversed(initial, children),
        );
        assert_eq!(diff(&one, &other), vec![], "{what}");
        assert!(is_equivalent(&one, &other), "{what}");
    }

    // Where one chart alone reads the order, what makes it do so is the difference.
    let explicit = chart("c1", atoms());
    let mut without = reversed("c1", atoms());
    without.states[0].initial.clear();
    assert_eq!(paths(&diff(&explicit, &without)), ["states.p.initial[0]"]);
    assert_eq!(paths(&diff(&without, &explicit)), ["states.p.initial[0]"]);

    // A history state that is added is one difference, not a change of the order too.
    let runs = |ids: &[&str]| {
        let histories = ids.iter().map(|id| history(id, vec![Action::raise("x")]));
        chart("c1", atoms().into_iter().chain(histories).collect())
    };
    let (one, two) = (runs(&["h1"]), runs(&["h1", "h2"]));
    assert_eq!(paths(&diff(&one, &two)), ["states.p.children.h2"]);
    assert_eq!(paths(&diff(&two, &one)), ["states.p.children.h2"]);
}

/// A transition crosses a child only where both charts have the child and the transition.
#[test]
fn a_child_or_a_transition_of_one_chart_alone_crosses_nothing() {
    let chart = |children: [&str; 2], transitions: Vec<Transition>| {
        let children = children.map(State::atomic).to_vec();
        let mut p = State::compound("p", "c2", children);
        p.transitions = transitions;
        Statechart::new("p", vec![p])
    };
    let go = || vec![Transition::new("go", "c2").with_children_before(1)];
    // `c1` before the transition gives way to `c3`.
    let (one, other) = (chart(["c1", "c2"], go()), chart(["c3", "c2"], go()));
    assert_eq!(
        paths(&diff(&one, &other)),
        ["states.p.children.c1", "states.p.children.c3"]
    );
    // The transitions are all added: a place is told by the number alone, and one before every
    // child is not told.
    let both = [vec![Transition::new("first", "c2")], go()].concat();
    let (none, added) = (chart(["c1", "c2"], vec![]), chart(["c2", "c1"], both));
    let described = |event: &str, place: &str| DiffKind::Added {
        value: format!(
            "event=Some({event:?}) guard=None targets=[\"c2\"] type=External actions=[] \
             delay=None quorum=None{place}"
        ),
    };
    let at = |k: usize| format!("states.p.transitions.new[{k}]");
    assert_eq!(
        texts(diff(&none, &added)),
        [
            (at(0), described("first", "")),
            (at(1), described("go", " children_before=1")),
        ]
    );
}

// ── Equal charts ────────────────────────────────────────────────────────

/// (target index, guard, delay, action kind) of one generated transition.
type TransitionSpec = (usize, bool, bool, Option<u8>);
/// (kind, transitions, children, explicit initial) of one generated state.
type StateSpec = (u8, Vec<TransitionSpec>, usize, bool);

fn transition_spec() -> impl Strategy<Value = TransitionSpec> {
    (
        0usize..8,
        any::<bool>(),
        any::<bool>(),
        proptest::option::of(0u8..4),
    )
}

fn state_spec() -> impl Strategy<Value = StateSpec> {
    (
        0u8..5,
        proptest::collection::vec(transition_spec(), 0..3),
        1usize..4,
        any::<bool>(),
    )
}

fn action(kind: u8, i: usize) -> Action {
    match kind {
        0 => Action::raise(format!("e{i}")),
        1 => Action::custom(format!("act{i}")),
        2 => Action::assign(format!("v{i}"), "1"),
        _ => Action::log(Some(format!("l{i}").into()), None),
    }
}

fn build(specs: &[StateSpec]) -> Statechart {
    let ids: Vec<String> = (0..specs.len()).map(|i| format!("s{i}")).collect();
    let transitions = |list: &[TransitionSpec]| -> Vec<Transition> {
        list.iter()
            .enumerate()
            .map(|(i, (target, guard, delay, act))| {
                let mut t = Transition::new(format!("ev{i}"), ids[target % ids.len()].clone());
                if *guard {
                    t = t.with_guard(format!("g{i}"));
                }
                if *delay {
                    t = t.with_delay("PT1S");
                }
                if let Some(kind) = act {
                    t = t.with_action(action(*kind, i));
                }
                t
            })
            .collect()
    };
    let states = specs
        .iter()
        .enumerate()
        .map(|(i, (kind, list, children, explicit))| {
            let id = &ids[i];
            let child_ids: Vec<String> = (0..*children).map(|j| format!("{id}_{j}")).collect();
            let mut s = match kind {
                0 => State::atomic(id.as_str()),
                1 => State::final_state(id.as_str()),
                2 => {
                    let mut c: Vec<State> = child_ids
                        .iter()
                        .map(|c| State::atomic(c.as_str()))
                        .collect();
                    c.insert(0, State::history(format!("{id}_h"), HistoryKind::Deep));
                    let mut s = State::compound(id.as_str(), child_ids[0].as_str(), c);
                    if !explicit {
                        s.initial.clear();
                    }
                    s
                }
                3 => State::parallel(
                    id.as_str(),
                    child_ids
                        .iter()
                        .map(|c| State::atomic(c.as_str()))
                        .collect(),
                ),
                _ => {
                    let mut s = State::atomic(id.as_str());
                    s.on_entry.push(action(i as u8 % 4, i));
                    s.on_exit.push(action((i as u8 + 1) % 4, i));
                    // An `if` with every branch, and an invocation with its
                    // data and `finalize`.
                    s.on_entry.push(Action {
                        kind: ActionKind::If {
                            cond: format!("c{i}").into(),
                            actions: vec![action(i as u8 % 4, i)],
                            else_ifs: vec![ElseIf {
                                cond: format!("d{i}").into(),
                                actions: vec![action((i as u8 + 2) % 4, i)],
                            }],
                            else_actions: explicit.then(|| vec![action(3, i)]),
                        },
                    });
                    s.invokes.push(Invoke {
                        id: Some(ValueOrExpr::Value(format!("inv{i}").into())),
                        data: scxml::model::InvokeData::Params(vec![Param {
                            name: "p".into(),
                            value: ParamValue::Expr(format!("x{i}").into()),
                        }]),
                        finalize: vec![action(i as u8 % 4, i)],
                        ..Invoke::new()
                    });
                    s
                }
            };
            if *kind == 1 {
                s.donedata = DoneData::Params(vec![Param {
                    name: "r".into(),
                    value: ParamValue::Location(format!("r{i}").into()),
                }]);
            }
            if *kind == 2 && *explicit {
                // An initial list of two ids.
                s.initial = vec![child_ids[0].as_str().into(), child_ids[0].as_str().into()];
                s.initial_actions.push(action(i as u8 % 4, i));
            }
            if *kind != 1 {
                s.transitions = transitions(list);
            }
            s
        })
        .collect();
    Statechart::new(ids[0].as_str(), states)
}

proptest! {
    #[test]
    fn equal_charts_have_an_empty_diff(specs in proptest::collection::vec(state_spec(), 1..5)) {
        let chart = build(&specs);
        prop_assert_eq!(diff(&chart, &chart.clone()), vec![]);
        prop_assert!(is_equivalent(&chart, &chart.clone()));
    }
}

/// The factor of `Depth::CEILING` at which the ceiling chart is built: the
/// variable `SCXML_CEILING_FACTOR`, 4 when it is unset. A factor below 4,
/// the margin the ceiling keeps, fails the test.
fn ceiling_factor() -> usize {
    let factor = std::env::var("SCXML_CEILING_FACTOR").map_or(4, |text| {
        text.parse()
            .expect("SCXML_CEILING_FACTOR is a whole number")
    });
    assert!(factor >= 4, "SCXML_CEILING_FACTOR is {factor}, below 4");
    factor
}

/// `MAX_ACTION_DEPTH` levels of `<if>`, each holding the next in an
/// `<elseif>` branch, around a raise of `leaf`.
fn else_if_tree(leaf: &str) -> Action {
    let mut action = Action::raise(leaf);
    for _ in 0..scxml::MAX_ACTION_DEPTH {
        action = Action {
            kind: scxml::model::ActionKind::If {
                cond: "c".into(),
                actions: Vec::new(),
                else_ifs: vec![ElseIf {
                    cond: "d".into(),
                    actions: vec![action],
                }],
                else_actions: None,
            },
        };
    }
    action
}

/// States `s0` to `s{levels}`, each the child of the one before. The state
/// at `DEFAULT_MAX_DEPTH` holds an else-if tree in its entry actions, and the
/// deepest holds one around a raise of `deepest_leaf`. Built from the
/// deepest state out, so building it takes no stack in proportion to its
/// depth.
fn deep_ceiling_chart(levels: usize, deepest_leaf: &str) -> Statechart {
    let mut state = State::atomic(format!("s{levels}"));
    state.on_entry.push(else_if_tree(deepest_leaf));
    for depth in (0..levels).rev() {
        let child = state.id.clone();
        let mut parent = State::compound(format!("s{depth}"), child, vec![state]);
        if depth == scxml::DEFAULT_MAX_DEPTH {
            parent.on_entry.push(else_if_tree("shallow"));
        }
        state = parent;
    }
    Statechart::new("s0", vec![state])
}

#[test]
fn diff_and_stats_reach_the_deepest_state_of_the_ceiling_chart() {
    let levels = ceiling_factor() * scxml::Depth::CEILING;
    // The debug profile on a thread with a 2 MiB stack, the default of a
    // spawned thread. The second chart is built again rather than cloned, so
    // that only `diff` and `stats` walk the chart on this stack.
    let measured = std::thread::Builder::new()
        .name("ceiling-diff-stats".into())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let chart = deep_ceiling_chart(levels, "deepest");
            let same = deep_ceiling_chart(levels, "deepest");
            assert!(diff(&chart, &same).is_empty());
            let changed = deep_ceiling_chart(levels, "changed");
            let diffs = diff(&chart, &changed);
            assert_eq!(diffs.len(), 1, "{:?}", diffs.first());
            let deepest = format!(".s{levels}.on_entry[0]");
            let path = diffs[0].path.to_string();
            assert!(
                path.contains(&deepest),
                "the path names the deepest state: {}",
                &path[path.len().saturating_sub(80)..]
            );
            let stats = scxml::stats(&chart);
            assert_eq!(stats.total_actions, 2 * (scxml::MAX_ACTION_DEPTH + 1));
            assert_eq!(stats.max_depth, levels);
            assert_eq!(stats.total_states, levels + 1);
        })
        .expect("a thread")
        .join();
    assert!(measured.is_ok(), "a measurement failed on a 2 MiB stack");
}

// ── Extension data in every place ──────────────────────────────────────

/// Each difference as the text of its path and its kind.
fn texts(diffs: Vec<Difference>) -> Vec<(String, DiffKind)> {
    diffs
        .into_iter()
        .map(|d| (d.path.to_string(), d.kind))
        .collect()
}

/// The extension attributes of the chart (place 0), of its state `a`
/// (place 1) or of the first transition of `a` (place 2).
fn extensions_at(
    chart: &mut Statechart,
    place: usize,
) -> &mut Vec<scxml::model::statechart::Extension> {
    match place {
        0 => &mut chart.extensions,
        1 => &mut chart.states[0].extensions,
        _ => &mut chart.states[0].transitions[0].extensions,
    }
}

#[test]
fn diff_reports_extension_data_by_position_in_every_place() {
    use scxml::model::statechart::Extension;
    let extension = |name: &str, value: &str| Extension {
        name: name.into(),
        value: value.into(),
    };
    let base = || {
        let mut a = State::atomic("a");
        a.transitions.push(Transition::new("go", "b"));
        let mut chart = Statechart::new("a", vec![a, State::final_state("b")]);
        for place in 0..3 {
            *extensions_at(&mut chart, place) = vec![extension("n0", "v0"), extension("n1", "v1")];
        }
        chart
    };
    let show = |name: &str, value: &str| format!("gnomes:{name}={value:?}");
    for (place, path) in [
        "extensions",
        "states.a.extensions",
        "states.a.transitions[0].extensions",
    ]
    .into_iter()
    .enumerate()
    {
        let mut changed = base();
        extensions_at(&mut changed, place)[1].value = "w1".into();
        assert_eq!(
            texts(diff(&base(), &changed)),
            [(
                format!("{path}[1]"),
                DiffKind::Changed {
                    old: show("n1", "v1"),
                    new: show("n1", "w1"),
                },
            )],
            "{path}"
        );
        let mut added = base();
        extensions_at(&mut added, place).push(extension("n2", "v2"));
        assert_eq!(
            texts(diff(&base(), &added)),
            [(
                format!("{path}[2]"),
                DiffKind::Added {
                    value: show("n2", "v2"),
                },
            )],
            "{path}"
        );
        let mut removed = base();
        extensions_at(&mut removed, place).pop();
        assert_eq!(
            texts(diff(&base(), &removed)),
            [(
                format!("{path}[1]"),
                DiffKind::Removed {
                    value: show("n1", "v1"),
                },
            )],
            "{path}"
        );
    }
}

// ── Transitions whose actions nest deep ────────────────────────────────

#[test]
fn diff_pairs_transitions_whose_actions_nest_a_hundred_thousand_levels_on_a_small_stack() {
    // Two transitions on one side and three on the other, so `diff` pairs
    // them by content, each holding an `if` nested 100,000 levels: the
    // pairing walks the actions on a stack of its own, or the thread of
    // 256 KiB overflows. The charts are built on that thread and never
    // cloned, so only `diff` walks them there.
    const LEVELS: usize = 100_000;
    let (sender, receiver) = std::sync::mpsc::channel();
    let thread = std::thread::Builder::new()
        .name("deep-pairing".into())
        .stack_size(256 * 1024)
        .spawn(move || {
            let transition = |guard: &str| {
                let mut action = Action::raise("x");
                for _ in 0..LEVELS {
                    action = Action {
                        kind: ActionKind::If {
                            cond: "c".into(),
                            actions: vec![action],
                            else_ifs: Vec::new(),
                            else_actions: None,
                        },
                    };
                }
                Transition::new("go", "b")
                    .with_guard(guard)
                    .with_action(action)
            };
            let chart = |guards: &[&str]| {
                let mut s = State::atomic("s");
                s.transitions = guards.iter().map(|&g| transition(g)).collect();
                Statechart::new("s", vec![s, State::final_state("b")])
            };
            let (a, b) = (chart(&["g0", "g1"]), chart(&["g0", "g1", "g2"]));
            let started = std::time::Instant::now();
            let found = texts(diff(&a, &b));
            let elapsed = started.elapsed();
            let summary: Vec<(String, bool)> = found
                .into_iter()
                .map(|(path, kind)| (path, matches!(kind, DiffKind::Added { .. })))
                .collect();
            sender.send((summary, elapsed)).expect("the test waits");
        })
        .expect("a thread");
    let (summary, elapsed) = receiver
        .recv_timeout(std::time::Duration::from_secs(60))
        .expect("diff returns within a minute");
    println!("diff paired {LEVELS} levels of actions in {elapsed:?}");
    thread.join().expect("the thread ends");
    assert_eq!(summary, [("states.s.transitions.new[2]".to_string(), true)]);
}

// ── Paths as segments ──────────────────────────────────────────────────

#[test]
fn a_path_is_a_list_of_segments() {
    use scxml::diff::Segment;
    // A removed transition of a state whose id is written quoted.
    let mk = |ts: Vec<Transition>| {
        let mut s = State::atomic("a.b");
        s.transitions = ts;
        Statechart::new("a.b", vec![s, State::final_state("z")])
    };
    let a = mk(vec![
        Transition::new("go", "z"),
        Transition::new("stop", "z"),
    ]);
    let b = mk(vec![Transition::new("go", "z")]);
    let diffs = diff(&a, &b);
    assert_eq!(diffs.len(), 1, "{diffs:#?}");
    assert_eq!(
        diffs[0].path.segments(),
        [
            Segment::Field("states"),
            Segment::Id("a.b".into()),
            Segment::Field("transitions"),
            Segment::Old(1),
        ]
    );
    assert_eq!(
        diffs[0].path.to_string(),
        "states[\"a.b\"].transitions.old[1]"
    );
    // An added transition.
    let diffs = diff(&b, &a);
    assert_eq!(diffs.len(), 1, "{diffs:#?}");
    assert_eq!(
        diffs[0].path.segments(),
        [
            Segment::Field("states"),
            Segment::Id("a.b".into()),
            Segment::Field("transitions"),
            Segment::New(1),
        ]
    );
    assert_eq!(
        diffs[0].path.to_string(),
        "states[\"a.b\"].transitions.new[1]"
    );
    // The second data item with one id.
    let c = with_data(vec![
        DataItem::with_expr("x", "1"),
        DataItem::with_expr("x", "5"),
    ]);
    let d = with_data(vec![DataItem::with_expr("x", "1")]);
    let diffs = diff(&c, &d);
    assert_eq!(diffs.len(), 1, "{diffs:#?}");
    assert_eq!(
        diffs[0].path.segments(),
        [Segment::Field("datamodel"), Segment::Nth("x".into(), 1)]
    );
    assert_eq!(diffs[0].path.to_string(), "datamodel.x[1]");
    // A field below a position.
    let mut e = full_chart();
    state(&mut e, "a").on_exit[0] = Action::raise("gone");
    let diffs = diff(&full_chart(), &e);
    assert_eq!(diffs.len(), 1, "{diffs:#?}");
    assert_eq!(
        diffs[0].path.segments(),
        [
            Segment::Field("states"),
            Segment::Id("a".into()),
            Segment::Field("on_exit"),
            Segment::Index(0),
            Segment::Field("event"),
        ]
    );
    assert_eq!(diffs[0].path.to_string(), "states.a.on_exit[0].event");
}

#[test]
fn the_second_state_of_a_repeated_id_is_an_nth_segment() {
    use scxml::diff::Segment;
    let mut first = State::atomic("x");
    first.transitions.push(Transition::new("go", "y"));
    let a = Statechart::new(
        "x",
        vec![first, State::atomic("x"), State::final_state("y")],
    );
    let b = Statechart::new("x", vec![State::atomic("x"), State::final_state("y")]);
    let diffs = diff(&a, &b);
    let segments: Vec<&[Segment]> = diffs.iter().map(|d| d.path.segments()).collect();
    // The second x, removed.
    assert!(
        diffs.iter().any(|d| d.path.segments()
            == [Segment::Field("states"), Segment::Nth("x".into(), 1)]
            && matches!(d.kind, DiffKind::Removed { .. })),
        "{segments:#?}"
    );
    // The transition of the first x, compared with the first x of b.
    assert!(
        segments.contains(
            &&[
                Segment::Field("states"),
                Segment::Id("x".into()),
                Segment::Field("transitions"),
                Segment::Old(0),
            ][..]
        ),
        "{segments:#?}"
    );
    assert_eq!(diffs.len(), 2, "{segments:#?}");
}
