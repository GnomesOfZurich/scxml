//! The example charts of `examples/`, listed when a test runs, so that a test
//! driven by the examples covers a new one without an edit.

use std::path::PathBuf;

/// The folder of the examples.
fn folder() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples")
}

/// The name of every example, `examples/<name>.scxml`, in name order.
pub fn names() -> Vec<String> {
    let folder = folder();
    let entries = std::fs::read_dir(&folder)
        .unwrap_or_else(|e| panic!("{} cannot be listed: {e}", folder.display()));
    let mut names: Vec<String> = entries
        .map(|entry| entry.expect("an entry of the examples' folder").path())
        .filter(|path| path.extension().is_some_and(|e| e == "scxml"))
        .map(|path| {
            path.file_stem()
                .expect("an example has a name")
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    assert!(!names.is_empty(), "no example under {}", folder.display());
    names
}

/// The text of the example `name`.
pub fn text(name: &str) -> String {
    let path = folder().join(format!("{name}.scxml"));
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("{} cannot be read: {e}", path.display()))
}

/// The example `name`, parsed.
#[cfg(feature = "xml")]
pub fn chart(name: &str) -> scxml::Statechart {
    scxml::parse_xml(&text(name)).unwrap_or_else(|e| panic!("{name} does not parse: {e}"))
}

/// The example `name`, parsed and resolved.
#[cfg(feature = "xml")]
pub fn resolved(name: &str) -> scxml::ResolvedChart {
    scxml::resolve(&chart(name)).unwrap_or_else(|e| panic!("{name} does not resolve: {e}"))
}

/// Every example by name, parsed and resolved, in name order.
#[cfg(feature = "xml")]
pub fn all_resolved() -> Vec<(String, scxml::ResolvedChart)> {
    names()
        .into_iter()
        .map(|name| {
            let ir = resolved(&name);
            (name, ir)
        })
        .collect()
}

/// A chart, built in code, whose IR holds every field and every form of
/// layout 1: both history kinds, a history state with a transition and one
/// without, defaults that refer to the parent's default entry, ones that
/// refer to the child a compound parent's initial history substitutes, and
/// one that lists its own; a compound state whose initial names the history
/// child of a parallel state, entered by default and by a transition; a
/// compound state whose declared initial lies two levels down,
/// one entered by the first-child rule, and one whose initial list names a
/// state in each region of a parallel state; a parallel state; an internal
/// transition, a transition through history, a delay with a fraction, a
/// quorum, a guard and a transition to two targets; every action kind with
/// every arm, a raise and a send to the chart itself at the top of a list
/// and inside an `<if>`; a state that can complete; invocations, one with
/// `<finalize>`; data at the chart and in a state; done data of both kinds;
/// and the chart's script, data model language and late binding.
pub fn every_form() -> scxml::Statechart {
    use scxml::{
        Action, ActionKind, Binding, Content, DataItem, DataModel, DataValue, DoneData, ElseIf,
        HistoryKind, Invoke, InvokeData, InvokeSource, Param, ParamValue, SendMessage, State,
        Statechart, Transition, ValueOrExpr,
    };

    let event_send = |event: ValueOrExpr, delay: Option<ValueOrExpr>| Action {
        kind: ActionKind::Send {
            message: SendMessage::Event {
                event,
                namelist: vec!["n".into()],
                params: vec![Param {
                    name: "p".into(),
                    value: ParamValue::Location("l".into()),
                }],
            },
            target: Some(ValueOrExpr::Expr("t".into())),
            send_type: Some(ValueOrExpr::Value("scxml".into())),
            id: Some(ValueOrExpr::Expr("ids.x".into())),
            delay,
        },
    };
    let content_send = |content: Content| Action {
        kind: ActionKind::Send {
            message: SendMessage::Content(content),
            target: None,
            send_type: None,
            id: None,
            delay: None,
        },
    };
    let branched = Action {
        kind: ActionKind::If {
            cond: " a ".into(),
            actions: vec![
                Action::raise("inside"),
                Action::send_to("inside.sent", "#_internal"),
            ],
            else_ifs: vec![
                ElseIf {
                    cond: "b".into(),
                    actions: vec![Action::raise("y"), Action::raise("z")],
                },
                ElseIf {
                    cond: "c".into(),
                    actions: Vec::new(),
                },
            ],
            else_actions: Some(Vec::new()),
        },
    };

    let mut s = State::atomic("s");
    s.on_entry = vec![
        Action::raise("e"),
        Action::send_to("ping", "#_internal"),
        Action::send_to("e", "#_parent"),
        event_send(
            ValueOrExpr::Expr("name".into()),
            Some(ValueOrExpr::Value("PT1S".into())),
        ),
        event_send(ValueOrExpr::Value("later".into()), None),
        content_send(Content::Inline("<x/>".into())),
        content_send(Content::Expr("doc".into())),
        Action::assign("x", "1"),
        Action {
            kind: ActionKind::Assign {
                location: "y".into(),
                value: Content::Inline("<y a=\"1\"/>".into()),
            },
        },
        Action::log(Some("a:b{[\"\\".into()), Some("]}".into())),
        Action::log(None, None),
        Action::cancel("id"),
        Action {
            kind: ActionKind::Cancel {
                sendid: ValueOrExpr::Expr("ids.x".into()),
            },
        },
        branched,
        Action {
            kind: ActionKind::Foreach {
                array: "xs".into(),
                item: "x".into(),
                index: Some("i".into()),
                actions: vec![Action::raise("inner")],
            },
        },
        Action {
            kind: ActionKind::Foreach {
                array: "ys".into(),
                item: "y".into(),
                index: None,
                actions: Vec::new(),
            },
        },
        Action::script("s()"),
        Action {
            kind: ActionKind::Custom {
                name: "c".into(),
                params: vec![("k".into(), "v".into())],
            },
        },
    ];
    s.on_exit.push(Action::raise("out"));
    s.datamodel = DataModel {
        items: vec![
            DataItem {
                id: "a".into(),
                value: None,
            },
            DataItem {
                id: "b".into(),
                value: Some(DataValue::Expr("1".into())),
            },
            DataItem {
                id: "c".into(),
                value: Some(DataValue::Src("c.json".into())),
            },
            DataItem {
                id: "d".into(),
                value: Some(DataValue::Content("[]".into())),
            },
        ],
    };
    s.invokes.push(Invoke {
        id: Some(ValueOrExpr::Expr("ids.child".into())),
        invoke_type: Some(ValueOrExpr::Value("scxml".into())),
        source: Some(InvokeSource::Src(ValueOrExpr::Value("child.scxml".into()))),
        autoforward: true,
        data: InvokeData::Params(vec![
            Param {
                name: "a".into(),
                value: ParamValue::Expr("1 + 1".into()),
            },
            Param {
                name: "b".into(),
                value: ParamValue::Location("data.b".into()),
            },
        ]),
        finalize: vec![Action::raise("done")],
    });
    s.invokes.push(Invoke {
        id: Some(ValueOrExpr::Value("second".into())),
        invoke_type: Some(ValueOrExpr::Expr("kind".into())),
        source: Some(InvokeSource::Content(Content::Inline("<scxml/>".into()))),
        data: InvokeData::Namelist(vec!["x".into(), "y".into()]),
        ..Invoke::new()
    });
    s.invokes.push(Invoke {
        source: Some(InvokeSource::Content(Content::Expr("doc".into()))),
        ..Invoke::new()
    });
    s.transitions.push(
        Transition::new("go back", "f")
            .with_guard("ok")
            .with_delay("PT0.25S")
            .with_quorum(3)
            .internal(),
    );
    s.transitions.push(Transition::new("restore", "h"));
    s.transitions.push(Transition::new("error.*", "g"));
    let mut h = State::history("h", HistoryKind::Deep);
    h.transitions
        .push(Transition::eventless("s").with_action(Action::raise("restored")));
    let mut p = State::compound("p", "s", vec![s, h]);
    p.initial_actions = vec![Action::raise("start")];
    p.transitions.push(Transition::new("inner", "s").internal());

    let mut queued = State::atomic("queued");
    queued.transitions.push(Transition::new("*", "quiet"));
    let q = State::parallel("q", vec![queued, State::atomic("quiet")]);

    // `m` enters `m2a`, two levels down; `m2` by its first child; `hs`
    // writes no transition; `mf` lets `m` complete.
    let mut m2 = State::compound(
        "m2",
        "m2a",
        vec![State::atomic("m2a"), State::atomic("m2b")],
    );
    m2.initial.clear();
    let mut m1 = State::atomic("m1");
    m1.transitions
        .push(Transition::eventless("m2b").with_guard("ready "));
    let m = State::compound(
        "m",
        "m2a",
        vec![
            m1,
            m2,
            State::history("hs", HistoryKind::Shallow),
            State::final_state("mf"),
        ],
    );

    // `k` enters a state in each region of `kp`.
    let mut k1a = State::atomic("k1a");
    let mut fork = Transition::new("fork", "k1b");
    fork.targets.push("k2a".into());
    k1a.transitions.push(fork);
    // `hk` restores `k1b`, which is not `kp`'s default entry, so its default
    // lists its own entry set.
    let mut hk = State::history("hk", HistoryKind::Deep);
    hk.transitions.push(Transition::eventless("k1b"));
    let kp = State::parallel(
        "kp",
        vec![
            State::compound("k1", "k1a", vec![k1a, State::atomic("k1b")]),
            State::compound("k2", "k2a", vec![State::atomic("k2a")]),
            hk,
        ],
    );
    let mut k = State::compound("k", "k1a", vec![kp]);
    k.initial.push("k2a".into());

    // `w` enters its history child `hw`, which writes no transition, so
    // `hw`'s default is `w1`, the first child that is not a history state.
    let w = State::compound(
        "w",
        "hw",
        vec![
            State::history("hw", HistoryKind::Shallow),
            State::compound("w1", "w1a", vec![State::atomic("w1a")]),
        ],
    );

    // `u` enters its history child `hu`, which writes no transition, so
    // `hu`'s default is `v`, the first child that is not a history state.
    // `v`'s initial names `hv`, the history child of the parallel `vq`, so
    // every set that enters `v` by its default holds `vq` back without its
    // regions, which `hv`'s record or default decides; `vr1` enters `v`
    // again.
    let mut vr1 = State::atomic("vr1");
    vr1.transitions.push(Transition::new("again", "v"));
    let vq = State::parallel(
        "vq",
        vec![
            State::history("hv", HistoryKind::Deep),
            vr1,
            State::atomic("vr2"),
        ],
    );
    let u = State::compound(
        "u",
        "hu",
        vec![
            State::history("hu", HistoryKind::Shallow),
            State::compound("v", "hv", vec![vq]),
        ],
    );

    let mut f = State::final_state("f");
    f.donedata = DoneData::Params(vec![Param {
        name: "r".into(),
        value: ParamValue::Expr("1".into()),
    }]);
    let mut g = State::final_state("g");
    g.donedata = DoneData::Content(Content::Expr("doc".into()));

    let mut chart = Statechart::new("p", vec![p, q, m, k, f, g, w, u])
        .with_name("every form")
        .with_datamodel(DataModel {
            items: vec![DataItem {
                id: "top".into(),
                value: Some(DataValue::Expr("0".into())),
            }],
        });
    chart.script = Some("init()".into());
    chart.datamodel_language = Some("ecmascript".into());
    chart.binding = Binding::Late;
    chart
}
