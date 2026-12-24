//! The shapes of the public types: the traits each one implements, and what a
//! caller can build and match.

// Public, so that the generator's items this file does not use are not dead
// code here; the generator calls `validate`.
#[cfg(feature = "validate")]
#[path = "common/chart_gen.rs"]
pub mod chart_gen;

// Public for the same reason: the validator of the IR's JSON schema, which
// tests/ir_json.rs shares.
#[cfg(feature = "json")]
#[path = "common/json_schema.rs"]
pub mod json_schema;

// Public for the same reason: the examples of `examples/`, listed when a test
// runs.
#[path = "common/examples.rs"]
pub mod examples;

// Public for the same reason: the code generator's harness, which builds and
// drives a generated module.
#[cfg(all(feature = "codegen", feature = "interpret", feature = "xml"))]
#[path = "common/codegen_harness.rs"]
pub mod codegen_harness;

#[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
#[test]
fn input_limits_are_built_through_setters() {
    use scxml::Depth;
    use scxml::parse::sanitize::InputLimits;

    let defaults = InputLimits::default();
    assert_eq!(defaults.max_input_bytes(), 1_048_576);
    assert_eq!(defaults.max_states(), 10_000);
    assert_eq!(defaults.max_depth(), Depth::new(20).unwrap());
    assert_eq!(defaults.max_transitions(), 100_000);
    assert_eq!(defaults.max_actions(), 100_000);
    assert_eq!(defaults.max_targets(), 100_000);
    assert_eq!(defaults.max_targets_per_transition(), 100_000);
    assert_eq!(defaults.max_attribute_bytes(), 1_048_576);
    assert_eq!(defaults.max_history_steps(), 1_000_000);

    let depth = Depth::new(7).unwrap();
    let limits = InputLimits::default()
        .with_max_input_bytes(1)
        .with_max_states(2)
        .with_max_depth(depth)
        .with_max_transitions(3)
        .with_max_actions(4)
        .with_max_targets(5)
        .with_max_targets_per_transition(6)
        .with_max_attribute_bytes(8)
        .with_max_history_steps(9);
    assert_eq!(limits.max_input_bytes(), 1);
    assert_eq!(limits.max_states(), 2);
    assert_eq!(limits.max_depth(), depth);
    assert_eq!(limits.max_transitions(), 3);
    assert_eq!(limits.max_actions(), 4);
    assert_eq!(limits.max_targets(), 5);
    assert_eq!(limits.max_targets_per_transition(), 6);
    assert_eq!(limits.max_attribute_bytes(), 8);
    assert_eq!(limits.max_history_steps(), 9);
    assert_ne!(limits, defaults);
    assert_eq!(defaults, InputLimits::default());
}

#[cfg(feature = "json")]
#[test]
fn initial_lists_round_trip_through_json() {
    use scxml::{State, Statechart, parse_json};

    let p = State::compound("p", "a", vec![State::atomic("a"), State::atomic("b")])
        .with_initial(["a", "b"]);
    let chart = Statechart::new("p", vec![p, State::atomic("q")]).with_initial(["p", "q"]);
    let json = serde_json::to_string(&chart).unwrap();
    let read = parse_json(&json).unwrap();
    assert_eq!(read, chart);
    assert_eq!(read.initial, vec!["p", "q"]);
    assert_eq!(read.states[0].initial, vec!["a", "b"]);

    let string_initial = r#"{"initial": "a", "states": [{"id": "a", "kind": "atomic"}]}"#;
    assert!(matches!(
        parse_json(string_initial),
        Err(scxml::ScxmlError::Json(_))
    ));
    let null_initial =
        r#"{"initial": ["a"], "states": [{"id": "a", "kind": "atomic", "initial": null}]}"#;
    assert!(matches!(
        parse_json(null_initial),
        Err(scxml::ScxmlError::Json(_))
    ));
}

#[cfg(feature = "json")]
#[test]
fn a_chart_json_without_initial_round_trips() {
    use scxml::parse_json;

    let json = r#"{"states": [{"id": "a", "kind": "atomic"}, {"id": "b", "kind": "final"}]}"#;
    let chart = parse_json(json).unwrap();
    assert!(chart.initial.is_empty());
    assert_eq!(
        parse_json(&serde_json::to_string(&chart).unwrap()).unwrap(),
        chart
    );
}

#[test]
fn an_empty_chart_initial_resolves_like_its_first_state() {
    use scxml::{State, Statechart, Transition, resolve};

    let states = || {
        let mut a = State::atomic("a");
        a.transitions.push(Transition::new("go", "b"));
        vec![a, State::final_state("b")]
    };
    let named = Statechart::new("a", states());
    let empty = Statechart::new("a", states()).with_initial(Vec::<&str>::new());
    assert!(empty.initial.is_empty());
    let (named, empty) = (resolve(&named).unwrap(), resolve(&empty).unwrap());
    assert_eq!(empty, named);
    assert_eq!(empty.fingerprint(), named.fingerprint());
}

#[test]
fn a_chart_with_no_state_is_refused() {
    use scxml::{ScxmlError, Statechart, resolve};

    let empty = Statechart::new("a", Vec::new()).with_initial(Vec::<&str>::new());
    let named = Statechart::new("a", Vec::new());
    assert_eq!(
        resolve(&empty),
        Err(ScxmlError::InvalidInitial(String::new()))
    );
    assert_eq!(resolve(&named), Err(ScxmlError::InvalidInitial("a".into())));
    #[cfg(feature = "validate")]
    {
        use scxml::validate;
        assert!(matches!(
            validate(&empty),
            Err(ScxmlError::InvalidInitial(id)) if id.is_empty()
        ));
        assert!(matches!(
            validate(&named),
            Err(ScxmlError::InvalidInitial(id)) if id == "a"
        ));
    }
}

/// A compound state `p` entering `a` by default, which leaves for the final
/// state `b`, with `initial_actions` on `p`.
fn chart_with_initial_actions(initial_actions: Vec<scxml::Action>) -> scxml::Statechart {
    use scxml::{State, Statechart, Transition};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    let mut p = State::compound("p", "a", vec![a, State::final_state("b")]);
    p.initial_actions = initial_actions;
    Statechart::new("p", vec![p])
}

#[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
#[test]
fn initial_actions_are_counted_by_the_limit_pass() {
    use scxml::Action;
    use scxml::sanitize::{InputLimits, check};

    let chart = chart_with_initial_actions((0..101).map(|_| Action::raise("x")).collect());
    let limits = InputLimits::default().with_max_actions(100);
    assert!(check(&chart, &limits).is_err());
}

#[test]
fn every_action_walker_visits_initial_actions() {
    use scxml::{Action, diff, resolve, stats};

    let a = chart_with_initial_actions(vec![Action::raise("x")]);
    let b = chart_with_initial_actions(vec![Action::raise("y")]);

    let resolved = resolve(&a).unwrap();
    let p = resolved.states.iter().find(|s| s.id == "p").unwrap();
    let named: Vec<&Action> = p
        .initial_action_ids
        .iter()
        .map(|id| &resolved.actions[id.index()])
        .collect();
    assert_eq!(
        named,
        a.states[0].initial_actions.iter().collect::<Vec<_>>()
    );
    assert_ne!(resolved.fingerprint(), resolve(&b).unwrap().fingerprint());

    assert!(!diff::diff(&a, &b).is_empty());
    assert_eq!(stats(&a).total_actions, 1);

    #[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
    {
        use scxml::sanitize::{InputLimits, check};

        let limits = InputLimits::default();
        assert!(check(&a, &limits).is_ok());
        let empty = chart_with_initial_actions(vec![Action::raise("")]);
        assert!(check(&empty, &limits).is_err());
    }
}

#[cfg(feature = "json")]
#[test]
fn the_flat_if_shape_is_refused_as_json() {
    let json = r#"{"initial": ["a"], "states": [{"id": "a", "kind": "atomic",
        "on_entry": [{"kind": {"type": "if",
            "branches": [{"guard": "x", "action_count": 1}],
            "actions": [{"kind": {"type": "raise", "event": "e"}}]}}]}]}"#;
    assert!(matches!(
        scxml::parse_json(json),
        Err(scxml::ScxmlError::Json(_))
    ));
}

/// A chart whose state `a` enters with the actions `body`.
#[cfg(feature = "xml")]
fn chart_entering_with(body: &str) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><state id="a"><onentry>{body}</onentry><transition event="go" target="b"/></state><final id="b"/></scxml>"#
    )
}

#[cfg(feature = "xml")]
#[test]
fn an_elseif_after_else_is_refused() {
    use scxml::ScxmlError;

    for (body, late) in [
        (r#"<if cond="a"><else/><elseif cond="b"/></if>"#, "elseif"),
        (r#"<if cond="a"><else/><else/></if>"#, "else"),
    ] {
        let result = scxml::parse_xml(&chart_entering_with(body));
        assert!(
            matches!(
                &result,
                Err(ScxmlError::UnexpectedElement { element, parent: Some(parent), .. })
                    if element == late && parent == "if"
            ),
            "{body}: {result:?}"
        );
    }
}

#[cfg(feature = "xml")]
#[test]
fn an_if_without_cond_is_refused() {
    use scxml::ScxmlError;

    for (body, element) in [
        (r#"<if><raise event="x"/></if>"#, "if"),
        (r#"<if cond="a"><elseif/><raise event="x"/></if>"#, "elseif"),
    ] {
        let result = scxml::parse_xml(&chart_entering_with(body));
        assert!(
            matches!(
                &result,
                Err(ScxmlError::MissingAttribute { element: e, attribute: "cond" }) if *e == element
            ),
            "{body}: {result:?}"
        );
    }
}

/// An `if` with two `elseif` branches and an empty `else`.
#[cfg(any(feature = "json", all(feature = "xml", feature = "export")))]
fn branched_if() -> scxml::Action {
    use scxml::{Action, ActionKind, ElseIf};

    Action {
        kind: ActionKind::If {
            cond: "a".into(),
            actions: vec![Action::raise("x")],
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
    }
}

/// A chart whose state `a` enters with `actions`.
#[cfg(any(feature = "json", all(feature = "xml", feature = "export")))]
fn chart_with_entry(actions: Vec<scxml::Action>) -> scxml::Statechart {
    use scxml::{State, Statechart, Transition};

    let mut a = State::atomic("a");
    a.on_entry = actions;
    a.transitions.push(Transition::new("go", "b"));
    Statechart::new("a", vec![a, State::final_state("b")])
}

#[cfg(feature = "json")]
#[test]
fn if_shape_round_trips_through_json() {
    use scxml::{Action, ActionKind};

    let without_else = Action {
        kind: ActionKind::If {
            cond: "a".into(),
            actions: vec![Action::raise("x")],
            else_ifs: Vec::new(),
            else_actions: None,
        },
    };
    let chart = chart_with_entry(vec![branched_if(), without_else]);
    let read = scxml::parse_json(&serde_json::to_string(&chart).unwrap()).unwrap();
    assert_eq!(read, chart);
    let ActionKind::If { else_actions, .. } = &read.states[0].on_entry[1].kind else {
        panic!("an if");
    };
    assert_eq!(else_actions, &None);
}

#[cfg(all(feature = "xml", feature = "export"))]
#[test]
fn if_shape_round_trips_through_xml() {
    use scxml::{Action, ActionKind};

    let without_else = Action {
        kind: ActionKind::If {
            cond: "a".into(),
            actions: vec![Action::raise("x")],
            else_ifs: Vec::new(),
            else_actions: None,
        },
    };
    let chart = chart_with_entry(vec![branched_if(), without_else]);
    let xml = scxml::export::xml::to_xml(&chart).unwrap();
    assert_eq!(scxml::parse_xml(&xml).unwrap(), chart, "{xml}");
}

/// A state `s` with two invocations: one with a value `src`, an expression
/// id, both kinds of param and a finalize action; one with content and a
/// namelist.
#[cfg(feature = "json")]
fn invoking_state() -> scxml::State {
    use scxml::{
        Action, Content, Invoke, InvokeData, InvokeSource, Param, ParamValue, State, Transition,
        ValueOrExpr,
    };

    let mut s = State::atomic("s");
    s.transitions.push(Transition::new("go", "f"));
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
        invoke_type: Some(ValueOrExpr::Expr("kind".into())),
        source: Some(InvokeSource::Content(Content::Inline("<scxml/>".into()))),
        data: InvokeData::Namelist(vec!["x".into(), "y".into()]),
        ..Invoke::new()
    });
    s
}

#[cfg(feature = "json")]
#[test]
fn send_and_invoke_round_trip_through_json() {
    use scxml::{
        Action, ActionKind, Content, Param, ParamValue, SendMessage, State, Statechart, ValueOrExpr,
    };

    let values = Action {
        kind: ActionKind::Send {
            message: SendMessage::Event {
                event: ValueOrExpr::Value("go".into()),
                namelist: vec!["a".into(), "b".into()],
                params: vec![Param {
                    name: "p".into(),
                    value: ParamValue::Location("data.p".into()),
                }],
            },
            target: Some(ValueOrExpr::Value("#_parent".into())),
            send_type: Some(ValueOrExpr::Value("scxml".into())),
            id: Some(ValueOrExpr::Value("t1".into())),
            delay: Some(ValueOrExpr::Value("PT1S".into())),
        },
    };
    let expressions = Action {
        kind: ActionKind::Send {
            message: SendMessage::Content(Content::Expr("payload".into())),
            target: Some(ValueOrExpr::Expr("where".into())),
            send_type: Some(ValueOrExpr::Expr("how".into())),
            id: Some(ValueOrExpr::Expr("ids.last".into())),
            delay: Some(ValueOrExpr::Expr("wait".into())),
        },
    };
    let inline = Action {
        kind: ActionKind::Send {
            message: SendMessage::Content(Content::Inline("<data/>".into())),
            target: None,
            send_type: None,
            id: None,
            delay: None,
        },
    };
    let cancels = [
        Action::cancel("t1"),
        Action {
            kind: ActionKind::Cancel {
                sendid: ValueOrExpr::Expr("ids.last".into()),
            },
        },
    ];
    let mut s = invoking_state();
    s.on_entry = vec![values, expressions, inline];
    s.on_exit = cancels.to_vec();
    let chart = Statechart::new("s", vec![s, State::final_state("f")]);
    let read = scxml::parse_json(&serde_json::to_string(&chart).unwrap()).unwrap();
    assert_eq!(read, chart);
}

#[cfg(feature = "xml")]
#[test]
fn an_invoke_is_read_into_its_state() {
    use scxml::{Invoke, InvokeSource, ValueOrExpr};

    let chart = scxml::parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s"><state id="s"><invoke id="i" type="scxml" src="x"/><transition event="go" target="f"/></state><final id="f"/></scxml>"#,
    )
    .unwrap();
    let s = &chart.states[0];
    assert_eq!(
        s.invokes,
        [Invoke {
            id: Some(ValueOrExpr::Value("i".into())),
            invoke_type: Some(ValueOrExpr::Value("scxml".into())),
            source: Some(InvokeSource::Src(ValueOrExpr::Value("x".into()))),
            ..Invoke::new()
        }]
    );
    assert!(s.on_entry.is_empty());
}

#[cfg(all(feature = "xml", feature = "export"))]
#[test]
fn an_invoke_is_written_as_a_child_of_its_state() {
    use scxml::{Action, Invoke, InvokeSource, State, Statechart, ValueOrExpr};

    let invoke = |src: &str| Invoke {
        id: Some(ValueOrExpr::Value(format!("{src}-id").into())),
        invoke_type: Some(ValueOrExpr::Value("scxml".into())),
        source: Some(InvokeSource::Src(ValueOrExpr::Value(src.into()))),
        ..Invoke::new()
    };
    let mut s = State::atomic("s");
    s.on_entry.push(Action::raise("in"));
    s.on_exit.push(Action::raise("out"));
    s.invokes = vec![invoke("a"), invoke("b")];
    s.transitions.push(scxml::Transition::new("go", "f"));
    let chart = Statechart::new("s", vec![s, State::final_state("f")]);
    let xml = scxml::export::xml::to_xml(&chart).unwrap();
    let onexit = xml.find("</onexit>").expect("an onexit");
    let first = xml.find("<invoke").expect("an invoke");
    assert!(onexit < first, "{xml}");
    let read = scxml::parse_xml(&xml).unwrap();
    assert_eq!(read.states[0].invokes, chart.states[0].invokes, "{xml}");
    assert_eq!(read, chart, "{xml}");
}

#[cfg(feature = "xml")]
#[test]
fn an_invoke_inside_executable_content_is_refused() {
    use scxml::ScxmlError;

    let result = scxml::parse_xml(&chart_entering_with(r#"<invoke type="x"/>"#));
    assert!(
        matches!(
            &result,
            Err(ScxmlError::UnexpectedElement { element, parent: Some(parent), .. })
                if element == "invoke" && parent == "onentry"
        ),
        "{result:?}"
    );
}

#[cfg(feature = "xml")]
#[test]
fn a_send_without_an_event_is_refused() {
    use scxml::ScxmlError;

    let result = scxml::parse_xml(&chart_entering_with(r#"<send target="t"/>"#));
    assert!(
        matches!(
            &result,
            Err(ScxmlError::MissingAttribute {
                element: "send",
                attribute: "event"
            })
        ),
        "{result:?}"
    );
}

#[cfg(feature = "xstate")]
#[test]
fn a_reserved_invoke_is_read_from_the_entry_list_only() {
    use scxml::{Action, Invoke, InvokeSource, ValueOrExpr};

    let invoke = r#"{"type":"scxml.invoke","params":{"type":"scxml","src":"c","id":"i"}}"#;
    let raise = r#"{"type":"scxml.raise","params":{"event":"e"}}"#;
    let expected = Invoke {
        id: Some(ValueOrExpr::Value("i".into())),
        invoke_type: Some(ValueOrExpr::Value("scxml".into())),
        source: Some(InvokeSource::Src(ValueOrExpr::Value("c".into()))),
        ..Invoke::new()
    };
    for entry in [format!("[{invoke},{raise}]"), format!("[{raise},{invoke}]")] {
        let json = format!(
            r#"{{"id":"m","initial":"s","states":{{"s":{{"entry":{entry},"on":{{"GO":"f"}}}},"f":{{"type":"final"}}}}}}"#
        );
        // An action after an invocation would be written back before it.
        if entry.starts_with(&format!("[{invoke}")) {
            let err = scxml::xstate::parse_xstate(&json).unwrap_err();
            assert!(
                matches!(&err, scxml::ScxmlError::InvalidValue { pointer, .. } if pointer == "/states/s/entry/1"),
                "{err:?}"
            );
            continue;
        }
        let chart = scxml::xstate::parse_xstate(&json).unwrap();
        let s = &chart.states[0];
        assert_eq!(s.invokes, std::slice::from_ref(&expected), "{json}");
        assert_eq!(s.on_entry, [Action::raise("e")], "{json}");
    }
    let json = format!(
        r#"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"GO":{{"target":"f","actions":[{invoke}]}}}}}},"f":{{"type":"final"}}}}}}"#
    );
    assert!(scxml::xstate::parse_xstate(&json).is_err());
}

#[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
#[test]
fn the_limit_pass_walks_finalize_and_else_branches() {
    use scxml::sanitize::{InputLimits, check};
    use scxml::{Action, ActionKind, ElseIf, Invoke, State, Statechart, Transition};

    let chart_with = |finalize: Vec<Action>| {
        let mut s = State::atomic("s");
        s.transitions.push(Transition::new("go", "f"));
        s.invokes.push(Invoke {
            finalize,
            ..Invoke::new()
        });
        Statechart::new("s", vec![s, State::final_state("f")])
    };
    let nested = |levels: usize, in_else: bool| {
        let mut action = Action::raise("x");
        for _ in 0..levels {
            let inner = vec![action];
            action = Action {
                kind: if in_else {
                    ActionKind::If {
                        cond: "c".into(),
                        actions: Vec::new(),
                        else_ifs: Vec::new(),
                        else_actions: Some(inner),
                    }
                } else {
                    ActionKind::If {
                        cond: "c".into(),
                        actions: Vec::new(),
                        else_ifs: vec![ElseIf {
                            cond: "d".into(),
                            actions: inner,
                        }],
                        else_actions: None,
                    }
                },
            };
        }
        action
    };
    let limits = InputLimits::default().with_max_actions(100);
    let many = chart_with((0..101).map(|_| Action::raise("x")).collect());
    assert!(check(&many, &limits).is_err());
    // The action nesting bound of the limit pass: 32 levels below the top.
    let deep = scxml::MAX_ACTION_DEPTH + 1;
    for in_else in [false, true] {
        let chart = chart_with(vec![nested(deep, in_else)]);
        assert!(check(&chart, &InputLimits::default()).is_err(), "{in_else}");
    }
}

/// A chart whose compound state `p` declares `items` in its own data model,
/// beside the chart's item `top`.
fn chart_with_state_data(items: Vec<scxml::DataItem>) -> scxml::Statechart {
    use scxml::{DataItem, DataModel, State, Statechart, Transition};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    let mut p = State::compound("p", "a", vec![a, State::final_state("b")]);
    p.datamodel = DataModel { items };
    Statechart::new("p", vec![p]).with_datamodel(DataModel {
        items: vec![DataItem::with_expr("top", "0")],
    })
}

#[cfg(feature = "json")]
#[test]
fn state_data_round_trips_through_json() {
    use scxml::{DataItem, DataValue};

    let chart = chart_with_state_data(vec![
        DataItem::with_expr("e", "1 + 1"),
        DataItem {
            id: "s".into(),
            value: Some(DataValue::Src("data.json".into())),
        },
        DataItem {
            id: "c".into(),
            value: Some(DataValue::Content("{\"k\": 1}".into())),
        },
        DataItem::new("n"),
    ]);
    let read = scxml::parse_json(&serde_json::to_string(&chart).unwrap()).unwrap();
    assert_eq!(read, chart);
}

#[test]
fn every_data_walker_visits_state_data() {
    use scxml::{DataItem, diff, resolve, stats};

    let a = chart_with_state_data(vec![DataItem::with_expr("x", "1")]);
    let b = chart_with_state_data(vec![DataItem::with_expr("x", "2")]);
    assert_ne!(
        resolve(&a).unwrap().fingerprint(),
        resolve(&b).unwrap().fingerprint()
    );
    assert!(!diff::diff(&a, &b).is_empty());
    assert_eq!(stats(&a).data_items, 2);

    #[cfg(feature = "validate")]
    {
        assert!(scxml::validate(&a).is_ok());
        let twice = chart_with_state_data(vec![DataItem::with_expr("top", "1")]);
        assert!(scxml::validate(&twice).is_err());
    }
    #[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
    {
        use scxml::sanitize::{InputLimits, check};

        let limits = InputLimits::default();
        assert!(check(&a, &limits).is_ok());
        let empty = chart_with_state_data(vec![DataItem::new("")]);
        assert!(check(&empty, &limits).is_err());
    }
    #[cfg(feature = "xstate")]
    {
        let err = scxml::xstate::to_xstate(&a).unwrap_err();
        assert!(
            matches!(
                &err,
                scxml::ScxmlError::XStateMismatch {
                    gap: scxml::XStateGap::StateData { .. },
                    ..
                }
            ),
            "{err:?}"
        );
    }
}

#[cfg(feature = "json")]
#[test]
fn unknown_keys_are_refused_at_every_level() {
    /// A chart whose state `a` holds `entry` as its one entry action and
    /// `row` as its first transition, with `chart`, `state`, `data` and
    /// `invoke` spliced into the chart, the state, a data item and an
    /// invocation.
    fn text(chart: &str, state: &str, data: &str, invoke: &str, entry: &str, row: &str) -> String {
        format!(
            r#"{{"initial": ["a"]{chart}, "datamodel": {{"items": [{{"id": "d"{data}}}]}},
              "states": [{{"id": "a", "kind": "atomic"{state},
                "invokes": [{{"id": {{"value": "i"}}{invoke}}}],
                "on_entry": [{entry}],
                "transitions": [{row}, {{"event": "go", "targets": ["b"]}}]}},
                {{"id": "b", "kind": "final"}}]}}"#
        )
    }
    let raise = r#"{"kind": {"type": "raise", "event": "e"}}"#;
    let row = r#"{"event": "x", "targets": ["b"]}"#;
    let plain = text("", "", "", "", raise, row);
    scxml::parse_json(&plain).unwrap_or_else(|e| panic!("{e}: {plain}"));

    let actions = [
        r#"{"kind": {"type": "raise", "event": "e", "extra": 1}}"#,
        r#"{"kind": {"type": "assign", "location": "l", "expr": "1", "extra": 1}}"#,
        r#"{"kind": {"type": "log", "extra": 1}}"#,
        r#"{"kind": {"type": "cancel", "sendid": {"value": "s"}, "extra": 1}}"#,
        r#"{"kind": {"type": "script", "content": "c", "extra": 1}}"#,
        r#"{"kind": {"type": "custom", "name": "n", "extra": 1}}"#,
        r#"{"kind": {"type": "foreach", "array": "a", "item": "i", "actions": [], "extra": 1}}"#,
        r#"{"kind": {"type": "if", "cond": "c", "actions": [], "extra": 1}}"#,
        r#"{"kind": {"type": "if", "cond": "c", "actions": [], "else_ifs": [{"cond": "d", "actions": [], "extra": 1}]}}"#,
        r#"{"kind": {"type": "send", "message": {"event": {"event": {"value": "e"}}}, "extra": 1}}"#,
        r#"{"kind": {"type": "send", "message": {"event": {"event": {"value": "e"}, "extra": 1}}}}"#,
        r#"{"kind": {"type": "send", "message": {"event": {"event": {"value": "e"}, "params": [{"name": "p", "value": {"expr": "1"}, "extra": 1}]}}}}"#,
        r#"{"kind": {"type": "raise", "event": "e"}, "extra": 1}"#,
    ];
    let mut texts: Vec<String> = actions
        .iter()
        .map(|action| text("", "", "", "", action, row))
        .collect();
    for row in [
        r#"{"event": "x", "targets": ["b"], "quorom": 2}"#,
        r#"{"event": "x", "targets": ["b"], "cond": "g"}"#,
        r#"{"event": "x", "targets": ["b"], "type": "internal"}"#,
    ] {
        texts.push(text("", "", "", "", raise, row));
    }
    texts.push(text(r#", "extra": 1"#, "", "", "", raise, row));
    texts.push(text("", r#", "extra": 1"#, "", "", raise, row));
    texts.push(text("", "", r#", "extra": 1"#, "", raise, row));
    texts.push(text("", "", "", r#", "extra": 1"#, raise, row));
    for json in texts {
        assert!(
            matches!(scxml::parse_json(&json), Err(scxml::ScxmlError::Json(_))),
            "{json}"
        );
    }
}

#[cfg(all(feature = "json", feature = "xml", feature = "export"))]
#[test]
fn own_json_output_still_parses() {
    let folder = format!("{}/examples", env!("CARGO_MANIFEST_DIR"));
    let mut read = 0;
    for entry in std::fs::read_dir(&folder).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_none_or(|e| e != "scxml") {
            continue;
        }
        let Ok(chart) = scxml::parse_xml(&std::fs::read_to_string(&path).unwrap()) else {
            continue;
        };
        let json = scxml::export::json::to_json_string(&chart).unwrap();
        assert_eq!(
            scxml::parse_json(&json).unwrap(),
            chart,
            "{}",
            path.display()
        );
        read += 1;
    }
    assert!(read > 0, "no example under {folder}");
}

#[cfg(all(feature = "json", feature = "export"))]
#[test]
fn the_untrusted_json_entry_reads_what_to_json_writes() {
    use scxml::sanitize::{InputLimits, parse_json_untrusted};
    use scxml::{
        Action, ActionKind, Content, DataItem, DataModel, DataValue, ElseIf, Invoke, InvokeData,
        InvokeSource, Param, ParamValue, SendMessage, State, Statechart, Transition, ValueOrExpr,
    };

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    a.on_entry = vec![
        Action {
            kind: ActionKind::If {
                cond: "c".into(),
                actions: vec![Action::raise("then")],
                else_ifs: vec![ElseIf {
                    cond: "d".into(),
                    actions: vec![Action::raise("other")],
                }],
                else_actions: Some(vec![Action::raise("last")]),
            },
        },
        Action {
            kind: ActionKind::Send {
                message: SendMessage::Event {
                    event: ValueOrExpr::Value("ping".into()),
                    namelist: vec!["n".into()],
                    params: vec![Param {
                        name: "p".into(),
                        value: ParamValue::Location("loc".into()),
                    }],
                },
                target: Some(ValueOrExpr::Value("#_parent".into())),
                send_type: Some(ValueOrExpr::Value("scxml".into())),
                id: Some(ValueOrExpr::Value("s1".into())),
                delay: Some(ValueOrExpr::Value("PT1S".into())),
            },
        },
        Action {
            kind: ActionKind::Send {
                message: SendMessage::Content(Content::Expr("payload".into())),
                target: Some(ValueOrExpr::Expr("where".into())),
                send_type: None,
                id: Some(ValueOrExpr::Expr("ids.last".into())),
                delay: Some(ValueOrExpr::Expr("wait".into())),
            },
        },
        Action::cancel("s1"),
    ];
    a.invokes.push(Invoke {
        id: Some(ValueOrExpr::Value("child".into())),
        invoke_type: Some(ValueOrExpr::Value("scxml".into())),
        source: Some(InvokeSource::Src(ValueOrExpr::Value("child.scxml".into()))),
        autoforward: true,
        data: InvokeData::Params(vec![Param {
            name: "q".into(),
            value: ParamValue::Expr("1".into()),
        }]),
        finalize: vec![Action::raise("finalized")],
    });
    let mut b = State::final_state("b");
    b.donedata = scxml::DoneData::Content(scxml::Content::Expr("result".into()));
    let mut p = State::compound("p", "a", vec![a, b]);
    p.initial_actions.push(Action::raise("began"));
    p.on_entry.push(Action {
        kind: scxml::ActionKind::Assign {
            location: "x".into(),
            value: scxml::Content::Inline("1".into()),
        },
    });
    p.datamodel = DataModel {
        items: vec![DataItem {
            id: "local".into(),
            value: Some(DataValue::Src("data.json".into())),
        }],
    };
    let mut chart = Statechart::new("p", vec![p])
        .with_initial(["p"])
        .with_datamodel(DataModel {
            items: vec![DataItem::with_expr("top", "0")],
        });
    chart.script = Some("var started = true;".into());
    chart.datamodel_language = Some("ecmascript".into());
    let json = scxml::export::json::to_json_string(&chart).unwrap();
    assert_eq!(
        parse_json_untrusted(&json, &InputLimits::default()).unwrap(),
        chart,
        "{json}"
    );
}

#[cfg(feature = "json")]
#[test]
fn fingerprint_serialises_as_hex() {
    use scxml::{Fingerprint, State, Statechart, resolve};

    let fingerprint = resolve(&Statechart::new("a", vec![State::final_state("a")]))
        .unwrap()
        .fingerprint();
    let json = serde_json::to_string(&fingerprint).unwrap();
    assert_eq!(json, format!("\"{}\"", fingerprint.to_hex()));
    assert_eq!(
        serde_json::from_str::<Fingerprint>(&json).unwrap(),
        fingerprint
    );
    let upper = json.to_uppercase();
    assert!(serde_json::from_str::<Fingerprint>(&upper).is_err());
    assert!(serde_json::from_str::<Fingerprint>("\"00\"").is_err());
}

#[test]
fn resolved_and_model_types_are_eq_and_hash() {
    fn eq_and_hash<T: Eq + std::hash::Hash>() {}
    eq_and_hash::<scxml::Statechart>();
    eq_and_hash::<scxml::State>();
    eq_and_hash::<scxml::Transition>();
    eq_and_hash::<scxml::Action>();
    eq_and_hash::<scxml::ActionKind>();
    eq_and_hash::<scxml::ElseIf>();
    eq_and_hash::<scxml::SendMessage>();
    eq_and_hash::<scxml::Invoke>();
    eq_and_hash::<scxml::DataModel>();
    eq_and_hash::<scxml::DataItem>();
    eq_and_hash::<scxml::Binding>();
    eq_and_hash::<scxml::ResolvedChart>();
    eq_and_hash::<scxml::ResolvedState>();
    eq_and_hash::<scxml::ResolvedTransition>();
    eq_and_hash::<scxml::ResolvedInvoke>();
    eq_and_hash::<scxml::ExitEntry>();
    eq_and_hash::<scxml::Domain>();
    eq_and_hash::<scxml::HistoryTarget>();
    eq_and_hash::<scxml::IsoDuration>();
    eq_and_hash::<scxml::Fingerprint>();
    eq_and_hash::<scxml::ParseFingerprintError>();

    use std::collections::HashSet;
    let chart = scxml::Statechart::new("a", vec![scxml::State::final_state("a")]);
    let resolved = scxml::resolve(&chart).unwrap();
    let charts: HashSet<scxml::Statechart> = [chart.clone(), chart].into_iter().collect();
    assert_eq!(charts.len(), 1);
    let irs: HashSet<scxml::ResolvedChart> = [resolved.clone(), resolved].into_iter().collect();
    assert_eq!(irs.len(), 1);
}

#[test]
fn the_crate_version_is_exported() {
    assert_eq!(scxml::VERSION, env!("CARGO_PKG_VERSION"));
}

#[test]
fn resolve_stores_each_descriptor_list_canonical() {
    use scxml::resolve::EventDescriptor;
    use scxml::{State, Statechart, Transition, resolve};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("b.* a. *\tb", "a"));
    a.transitions.push(Transition::new("b.* a. b.c", "a"));
    a.transitions.push(Transition::eventless("a"));
    let ir = resolve(&Statechart::new("a", vec![a])).unwrap();
    let prefix = |name: &str| EventDescriptor::Prefix(name.into());
    let rows = &ir.transitions;
    // Whatever the order written, each list is stored canonical.
    assert_eq!(rows[0].descriptors, [EventDescriptor::Any]);
    assert_eq!(rows[1].descriptors, [prefix("a"), prefix("b")]);
    assert!(rows[2].descriptors.is_empty());
    // The catalogue holds the names the lists keep.
    assert_eq!(ir.events, ["a", "b"]);
}

#[test]
fn each_transition_is_stored_once() {
    use scxml::{State, StateId, Statechart, Transition, TransitionId, resolve};

    // A compound state with 9,999 children and 22,000 transitions of its own.
    let children: Vec<State> = (0..9_999).map(|i| State::atomic(format!("c{i}"))).collect();
    let mut compound = State::compound("p", "c0", children);
    compound.transitions = (0..22_000)
        .map(|k| Transition::new(format!("e{k}"), format!("c{}", k % 9_999)))
        .collect();
    let ir = resolve(&Statechart::new("p", vec![compound])).unwrap();

    assert_eq!(ir.transitions.len(), 22_000);
    assert_eq!(ir.states.len(), 10_000);
    let all: Vec<TransitionId> = (0..22_000).map(TransitionId::new).collect();
    assert_eq!(ir.states[0].transitions, all);
    assert!(ir.states[1..].iter().all(|s| s.transitions.is_empty()));
    for child in [1, 5_000, 9_999] {
        let effective: Vec<TransitionId> = ir.effective_transitions(StateId::new(child)).collect();
        assert_eq!(effective, all, "child at {child}");
    }
}

#[cfg(feature = "xml")]
#[test]
fn transition_ids_run_in_document_order() {
    use scxml::{StateId, TransitionId, parse_xml, resolve};

    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
        <state id="a" initial="a1">
            <transition event="one" target="b"/>
            <state id="a1"><transition event="two" target="a2"/><transition event="three" target="b"/></state>
            <state id="a2"/>
            <transition event="four" target="a1"/>
        </state>
        <state id="b"><transition event="five" target="a"/></state>
    </scxml>"#;
    let ir = resolve(&parse_xml(xml).unwrap()).unwrap();
    let sources: Vec<(u32, String)> = ir
        .transitions
        .iter()
        .map(|t| (t.source.index() as u32, t.descriptors[0].to_string()))
        .collect();
    assert_eq!(
        sources,
        [
            (0, "one".to_string()),
            (1, "two".to_string()),
            (1, "three".to_string()),
            (0, "four".to_string()),
            (3, "five".to_string()),
        ],
        "the rows in the document order of the transitions: `four` is written after a's children"
    );
    for (i, s) in ir.states.iter().enumerate() {
        let ids: Vec<TransitionId> = (0..ir.transitions.len() as u32)
            .map(TransitionId::new)
            .filter(|t| ir.transitions[t.index()].source.index() == i)
            .collect();
        assert_eq!(s.transitions, ids, "{}", s.id);
    }
    assert_eq!(ir.states[3].id, "b");
    assert_eq!(ir.transitions[4].targets, [StateId::new(0)]);
    // The ids are the same across two parses.
    assert_eq!(ir, resolve(&parse_xml(xml).unwrap()).unwrap());
}

#[cfg(feature = "xml")]
#[test]
fn states_refer_to_each_other_by_position() {
    use scxml::{Domain, StateId, parse_xml, resolve};

    let path = format!(
        "{}/examples/parallel_checks.scxml",
        env!("CARGO_MANIFEST_DIR")
    );
    let ir = resolve(&parse_xml(&std::fs::read_to_string(path).unwrap()).unwrap()).unwrap();
    let n = ir.states.len();
    let in_range = |id: &StateId| id.index() < n;
    for (index, s) in ir.states.iter().enumerate() {
        if let Some(parent) = s.parent {
            assert!(parent.index() < index, "{}: the parent comes first", s.id);
            assert!(
                ir.states[parent.index()]
                    .children
                    .iter()
                    .any(|c| c.index() == index),
                "{}: its parent lists it",
                s.id
            );
        }
        for child in &s.children {
            assert_eq!(
                ir.states[child.index()].parent.map(StateId::index),
                Some(index)
            );
        }
    }
    let mut targets = 0;
    for t in &ir.transitions {
        assert!(in_range(&t.source));
        assert!(t.targets.iter().all(in_range));
        targets += t.targets.len();
        let ee = &t.exit_entry;
        assert!(ee.entry.iter().all(in_range));
        assert!(ee.history.iter().all(|h| in_range(&h.state)));
        if let Domain::State(d) = &ee.domain {
            assert!(in_range(d));
        }
    }
    assert!(targets > 0, "population: the example has targets");
}

#[test]
fn finalize_content_is_interned() {
    use scxml::{Action, ActionKind, ElseIf, Invoke, State, Statechart, Transition, resolve};

    let check = Action {
        kind: ActionKind::If {
            cond: " done ".into(),
            actions: vec![Action::raise("finished")],
            else_ifs: vec![ElseIf {
                cond: "failed".into(),
                actions: vec![Action::raise("broken")],
            }],
            else_actions: None,
        },
    };
    let mut s = State::atomic("s");
    s.transitions.push(Transition::new("go", "f"));
    s.invokes.push(Invoke {
        finalize: vec![check, Action::raise("after")],
        ..Invoke::new()
    });
    let ir = resolve(&Statechart::new("s", vec![s, State::final_state("f")])).unwrap();

    assert_eq!(ir.invokes.len(), 1);
    assert_eq!(ir.states[0].invoke_ids, [scxml::InvokeId::new(0)]);
    let finalize: Vec<&Action> = ir.invokes[0]
        .finalize_ids
        .iter()
        .map(|id| &ir.actions[id.index()])
        .collect();
    let trimmed = Action {
        kind: ActionKind::If {
            cond: "done".into(),
            actions: vec![Action::raise("finished")],
            else_ifs: vec![ElseIf {
                cond: "failed".into(),
                actions: vec![Action::raise("broken")],
            }],
            else_actions: None,
        },
    };
    assert_eq!(finalize, [&trimmed, &Action::raise("after")]);
    assert!(ir.guards.iter().any(|g| g == "done"));
    assert!(ir.guards.iter().any(|g| g == "failed"));
}

#[cfg(feature = "json")]
#[test]
fn the_ir_carries_one_copy_of_each_guard_and_action() {
    use scxml::{Action, State, Statechart, Transition, resolve};

    let mut a = State::atomic("a");
    a.on_entry.push(Action::raise("in"));
    a.on_exit.push(Action::raise("out"));
    let mut go = Transition::new("go", "b");
    go.guard = Some(" ready ".into());
    go.actions.push(Action::raise("in"));
    a.transitions.push(go);
    let ir = resolve(&Statechart::new("a", vec![a, State::final_state("b")])).unwrap();
    let doc = ir.to_json().unwrap();
    let json = &doc["chart"];

    for state in json["states"].as_array().unwrap() {
        for key in ["on_entry", "on_exit"] {
            assert!(state.get(key).is_none(), "a state carries {key}: {state}");
        }
    }
    for transition in json["transitions"].as_array().unwrap() {
        for key in ["guard", "actions"] {
            assert!(
                transition.get(key).is_none(),
                "a transition carries {key}: {transition}"
            );
        }
    }
    // The tables hold each guard and each action once.
    assert_eq!(json["guards"], serde_json::json!(["ready"]));
    assert_eq!(json["actions"].as_array().unwrap().len(), 2);
}

#[cfg(all(feature = "json", feature = "xml"))]
#[test]
fn the_ir_has_no_exit_lists() {
    use scxml::{ResolvedChart, ScxmlError};

    for (name, ir) in examples::all_resolved() {
        let json = ir.to_json().unwrap();
        let transitions = json["chart"]["transitions"].as_array().unwrap();
        assert!(!transitions.is_empty(), "{name}: population");
        for t in transitions {
            assert!(
                t["exit_entry"].get("exit").is_none(),
                "{name}: an exit list in {t}"
            );
        }
        let mut with_exit = json.clone();
        with_exit["chart"]["transitions"][0]["exit_entry"]["exit"] = serde_json::json!([]);
        let err = ResolvedChart::from_json(&with_exit.to_string()).unwrap_err();
        assert!(matches!(err, ScxmlError::Json(_)), "{name}: {err}");
    }
}

#[cfg(feature = "xml")]
#[test]
fn a_history_default_is_lowered() {
    use scxml::resolve::{HistoryDefaultEntry, HistoryDefaultTargets};
    use scxml::{Domain, HistoryKind, State, StateId, Statechart, parse_xml, resolve};

    let path = format!(
        "{}/examples/history_modes.scxml",
        env!("CARGO_MANIFEST_DIR")
    );
    let ir = resolve(&parse_xml(&std::fs::read_to_string(path).unwrap()).unwrap()).unwrap();
    let at = |id: &str| {
        let index = ir.states.iter().position(|s| s.id == id).unwrap();
        StateId::new(index as u32)
    };
    for history in ["recent", "exact"] {
        let s = &ir.states[at(history).index()];
        assert!(s.transitions.is_empty(), "{history} lists no row");
        let default = s.history_default.as_ref().expect("the default is lowered");
        assert_eq!(
            default.targets,
            HistoryDefaultTargets::Written {
                targets: vec![at("triage")],
                action_ids: Vec::new(),
            },
            "{history}"
        );
        // The targets are `working`'s initial states, so the default refers
        // to `working`'s default entry and lists no state of its own.
        assert_eq!(
            default.entry,
            HistoryDefaultEntry::ParentsDefault,
            "{history}"
        );
    }
    for s in ir
        .states
        .iter()
        .filter(|s| s.id != "recent" && s.id != "exact")
    {
        assert_eq!(s.history_default, None, "{}", s.id);
    }
    // No row of the table belongs to a history state.
    assert!(ir.transitions.iter().all(|t| !matches!(
        ir.states[t.source.index()].kind,
        scxml::StateKind::History(_)
    )));

    // A history state without a transition of its own takes its parent's
    // default entry, which it does not list, below the parent, and refers to
    // it.
    let chart = Statechart::new(
        "p",
        vec![State::compound(
            "p",
            "a",
            vec![
                State::history("h", HistoryKind::Shallow),
                State::atomic("a"),
            ],
        )],
    );
    let ir = resolve(&chart).unwrap();
    let (p, a) = (StateId::new(0), StateId::new(2));
    let default = ir.states[1]
        .history_default
        .as_ref()
        .expect("every history state has a default");
    assert_eq!(default.targets, HistoryDefaultTargets::ParentsDefault);
    assert_eq!(default.entry, HistoryDefaultEntry::ParentsDefault);
    let of_p = ir.states[0].default_entry.as_ref().unwrap();
    assert_eq!(of_p.domain, Domain::State(p));
    assert_eq!(of_p.entry, [a]);
}

/// The default of the history state `h` of `chart`.
fn history_default_of(ir: &scxml::ResolvedChart, h: &str) -> scxml::HistoryDefault {
    ir.states
        .iter()
        .find(|s| s.id == h)
        .and_then(|s| s.history_default.clone())
        .unwrap_or_else(|| panic!("{h} has no default"))
}

/// The targets and actions a history default writes, `None` for the
/// parent's default.
fn written(default: &scxml::HistoryDefault) -> Option<(&[scxml::StateId], &[scxml::ActionId])> {
    match &default.targets {
        scxml::resolve::HistoryDefaultTargets::Written {
            targets,
            action_ids,
        } => Some((targets, action_ids)),
        scxml::resolve::HistoryDefaultTargets::ParentsDefault => None,
    }
}

/// The ids of the states at `ids`.
fn ids_of<'a>(ir: &'a scxml::ResolvedChart, ids: &[scxml::StateId]) -> Vec<&'a str> {
    ids.iter()
        .map(|s| ir.states[s.index()].id.as_str())
        .collect()
}

/// The entry set a history default stores, `None` for one that refers to a
/// default entry.
fn stored_entry(default: &scxml::HistoryDefault) -> Option<&scxml::ExitEntry> {
    match &default.entry {
        scxml::resolve::HistoryDefaultEntry::Stored(stored) => Some(stored),
        scxml::resolve::HistoryDefaultEntry::ParentsDefault
        | scxml::resolve::HistoryDefaultEntry::SubstitutedChild => None,
    }
}

/// The entry set of the default of the history state at `h` below its
/// parent, with a reference read as the IR holds it: the parent's default
/// entry, or the parent's first child that is not a history state and that
/// child's default entry.
fn read_entry(ir: &scxml::ResolvedChart, h: scxml::StateId) -> scxml::ExitEntry {
    use scxml::resolve::HistoryDefaultEntry;
    use scxml::{Domain, ExitEntry, StateKind};

    let state = &ir.states[h.index()];
    let default = state.history_default.as_ref().expect("a history default");
    let parent = state.parent.expect("a history state has a parent");
    match &default.entry {
        HistoryDefaultEntry::Stored(stored) => stored.clone(),
        HistoryDefaultEntry::ParentsDefault => ir.states[parent.index()]
            .default_entry
            .clone()
            .expect("the parent has a default entry"),
        HistoryDefaultEntry::SubstitutedChild => {
            let child = *ir.states[parent.index()]
                .children
                .iter()
                .find(|c| !matches!(ir.states[c.index()].kind, StateKind::History(_)))
                .expect("the parent has a child that is not a history state");
            let mut entry = vec![child];
            let mut history = Vec::new();
            if let Some(of_child) = &ir.states[child.index()].default_entry {
                entry.extend(of_child.entry.iter().copied());
                history.extend(of_child.history.iter().cloned());
            }
            ExitEntry {
                domain: Domain::State(parent),
                entry,
                history,
            }
        }
    }
}

#[test]
fn a_history_without_a_transition_takes_its_parents_default_entry() {
    use scxml::resolve::HistoryDefaultEntry;
    use scxml::{Domain, HistoryKind, State, StateId, Statechart, resolve};

    // A compound parent with a declared initial: that list, the parent's
    // default, which the default does not list; its entry set is the
    // parent's default entry, to which the default refers.
    let p = State::compound(
        "p",
        "b",
        vec![
            State::atomic("a"),
            State::history("h", HistoryKind::Shallow),
            State::atomic("b"),
        ],
    );
    let ir = resolve(&Statechart::new("p", vec![p])).unwrap();
    let default = history_default_of(&ir, "h");
    assert_eq!(written(&default), None);
    assert_eq!(default.entry, HistoryDefaultEntry::ParentsDefault);
    let of_p = ir.states[0].default_entry.as_ref().unwrap();
    assert_eq!(of_p.domain, Domain::State(StateId::new(0)));
    assert_eq!(ids_of(&ir, &of_p.entry), ["b"]);

    // A compound parent whose initial names the history state: its first
    // child that is not a history state, so that the default never names a
    // history state. The parent's default entry enters the history state,
    // so the default refers to that child and its default entry.
    let c = State::compound(
        "c",
        "h",
        vec![
            State::history("h", HistoryKind::Shallow),
            State::atomic("x"),
        ],
    );
    let ir = resolve(&Statechart::new("c", vec![c])).unwrap();
    let default = history_default_of(&ir, "h");
    assert_eq!(written(&default), None);
    assert_eq!(default.entry, HistoryDefaultEntry::SubstitutedChild);
    let read = read_entry(&ir, StateId::new(1));
    assert_eq!(read.domain, Domain::State(StateId::new(0)));
    assert_eq!(ids_of(&ir, &read.entry), ["x"]);
    // The same with a written default to that child, and with a child that
    // enters states of its own and a history state of its own.
    let mut h = State::history("h", HistoryKind::Shallow);
    h.transitions.push(scxml::Transition::eventless("x"));
    let x = State::compound(
        "x",
        "hx",
        vec![
            State::history("hx", HistoryKind::Deep),
            State::compound("x1", "x1a", vec![State::atomic("x1a")]),
        ],
    );
    let c = State::compound("c", "h", vec![h, x]);
    let ir = resolve(&Statechart::new("c", vec![c])).unwrap();
    let default = history_default_of(&ir, "h");
    assert!(written(&default).is_some());
    assert_eq!(default.entry, HistoryDefaultEntry::SubstitutedChild);
    let read = read_entry(&ir, StateId::new(1));
    assert_eq!(ids_of(&ir, &read.entry), ["x", "hx"]);
    assert_eq!(read.history.len(), 1);
    assert_eq!(ir.check(), Ok(()));

    // A parallel parent: every region, each entered by its own default, as
    // the parent's default entry enters them.
    let q = State::parallel(
        "q",
        vec![
            State::compound("r1", "r1a", vec![State::atomic("r1a")]),
            State::compound("r2", "r2a", vec![State::atomic("r2a")]),
            State::history("h", HistoryKind::Deep),
        ],
    );
    let ir = resolve(&Statechart::new("q", vec![q])).unwrap();
    let default = history_default_of(&ir, "h");
    assert_eq!(written(&default), None);
    assert_eq!(default.entry, HistoryDefaultEntry::ParentsDefault);
    let of_q = ir.states[0].default_entry.as_ref().unwrap();
    assert_eq!(of_q.domain, Domain::State(StateId::new(0)));
    assert_eq!(ids_of(&ir, &of_q.entry), ["r1", "r1a", "r2", "r2a"]);

    // A transition written to the parent's default targets, with actions,
    // refers to the same entry and keeps its actions.
    let mut h = State::history("h", HistoryKind::Shallow);
    h.transitions
        .push(scxml::Transition::eventless("b").with_action(scxml::Action::raise("back")));
    let p = State::compound("p", "b", vec![State::atomic("a"), h, State::atomic("b")]);
    let ir = resolve(&Statechart::new("p", vec![p])).unwrap();
    let default = history_default_of(&ir, "h");
    let (targets, actions) = written(&default).expect("the default is written");
    assert_eq!(ids_of(&ir, targets), ["b"]);
    assert_eq!(actions.len(), 1);
    assert_eq!(default.entry, HistoryDefaultEntry::ParentsDefault);
}

/// A parallel state of 2,000 regions, each holding a final state, with 3,000
/// history children that write no transition: 7,001 states and no
/// transition, read by `parse_untrusted` within every default limit.
#[cfg(feature = "xml")]
fn shared_history_chart() -> String {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><parallel id="p">"#,
    );
    for i in 0..3_000 {
        xml.push_str(&format!(r#"<history id="h{i}"/>"#));
    }
    for i in 0..2_000 {
        xml.push_str(&format!(r#"<state id="r{i}"><final id="f{i}"/></state>"#));
    }
    xml.push_str("</parallel></scxml>");
    xml
}

/// The chart of [`shared_history_chart`], read at the default limits and
/// resolved.
#[cfg(all(feature = "xml", feature = "json"))]
fn shared_history_ir() -> scxml::ResolvedChart {
    use scxml::sanitize::{InputLimits, parse_untrusted};

    let chart =
        parse_untrusted(&shared_history_chart(), &InputLimits::default()).expect("the chart reads");
    scxml::resolve(&chart).expect("the chart resolves")
}

#[cfg(feature = "xml")]
#[test]
fn history_defaults_that_share_their_parents_default_entry_are_not_counted() {
    use scxml::resolve::HistoryDefaultEntry;
    use scxml::sanitize::{InputLimits, parse_untrusted};

    // Each default of the chart enters every region and its final state,
    // 4,000 states below the parallel state; stored as copies they would
    // list 12,000,000 states against a limit of 100,000.
    let xml = shared_history_chart();
    let limits = InputLimits::default();
    assert!(
        xml.len() < limits.max_input_bytes(),
        "population: within the byte limit"
    );
    let chart = parse_untrusted(&xml, &limits).expect("the chart reads");
    let ir = scxml::resolve(&chart).unwrap();
    assert_eq!(ir.states.len(), 7_001);
    let shared = ir
        .states
        .iter()
        .filter_map(|s| s.history_default.as_ref())
        .inspect(|d| {
            assert_eq!(d.entry, HistoryDefaultEntry::ParentsDefault);
            assert_eq!(written(d), None);
        })
        .count();
    assert_eq!(shared, 3_000);
    assert_eq!(
        ir.states[0].default_entry.as_ref().unwrap().entry.len(),
        4_000
    );
    assert_eq!(ir.check(), Ok(()));
}

/// The target ids the history states of `chart` write, each history
/// state's first transition counting its targets without repeats.
#[cfg(feature = "xml")]
fn written_history_targets(chart: &scxml::Statechart) -> usize {
    chart
        .iter_all_states()
        .filter(|s| matches!(s.kind, scxml::StateKind::History(_)))
        .filter_map(|s| s.transitions.first())
        .map(|t| {
            let mut targets = t.targets.clone();
            targets.sort();
            targets.dedup();
            targets.len()
        })
        .sum()
}

#[cfg(feature = "xml")]
#[test]
fn a_history_default_stores_only_the_targets_it_writes() {
    use scxml::sanitize::{InputLimits, parse_untrusted};

    let path = format!(
        "{}/examples/history_modes.scxml",
        env!("CARGO_MANIFEST_DIR")
    );
    let charts = [
        ("the shared history chart", shared_history_chart()),
        ("history_modes", std::fs::read_to_string(path).unwrap()),
    ];
    for (name, xml) in charts {
        let chart = parse_untrusted(&xml, &InputLimits::default()).expect("the chart reads");
        let ir = scxml::resolve(&chart).expect("the chart resolves");
        let stored: usize = ir
            .states
            .iter()
            .filter_map(|s| s.history_default.as_ref())
            .filter_map(written)
            .map(|(targets, _)| targets.len())
            .sum();
        let written = written_history_targets(&chart);
        eprintln!("{name}: {stored} history target ids stored, {written} written");
        assert_eq!(stored, written, "{name}");
    }
}

#[cfg(all(feature = "xml", feature = "json"))]
#[test]
fn the_shared_history_chart_reads_back_from_its_json_at_the_default_limits() {
    use scxml::ResolvedChart;
    use scxml::resolve::ResolveLimits;

    let ir = shared_history_ir();
    let text = ir.to_json_string().expect("the IR writes");
    let limit = ResolveLimits::default().max_json_bytes();
    eprintln!("the IR's JSON: {} bytes of {limit}", text.len());
    assert!(text.len() <= limit, "{} bytes of {limit}", text.len());
    let back = ResolvedChart::from_json(&text).expect("the IR reads back");
    assert_eq!(back, ir);
}

/// The compound state `p`, whose initial names the first of its
/// `histories` history children, none of which writes a transition, beside
/// the parallel state `a` of 2,000 regions, each holding a final state: each
/// history default enters `a`, the first child of `p` that is not a history
/// state, and its 4,000 states below. With `reach`, `p` writes a transition
/// to `a`.
#[cfg(feature = "xml")]
fn substituted_history_chart(histories: usize, reach: bool) -> String {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><state id="p" initial="h0">"#,
    );
    if reach {
        xml.push_str(r#"<transition event="go" target="a"/>"#);
    }
    for i in 0..histories {
        xml.push_str(&format!(r#"<history id="h{i}"/>"#));
    }
    xml.push_str(r#"<parallel id="a">"#);
    for i in 0..2_000 {
        xml.push_str(&format!(r#"<state id="r{i}"><final id="f{i}"/></state>"#));
    }
    xml.push_str("</parallel></state></scxml>");
    xml
}

/// The state ids the entries of the history defaults of `ir` store,
/// together.
#[cfg(feature = "xml")]
fn stored_history_entry_ids(ir: &scxml::ResolvedChart) -> usize {
    ir.states
        .iter()
        .filter_map(|s| s.history_default.as_ref())
        .filter_map(stored_entry)
        .map(|stored| stored.entry.len())
        .sum()
}

#[cfg(feature = "xml")]
#[test]
fn a_compound_parent_whose_initial_names_a_history_state_reads_at_the_default_limits() {
    use scxml::sanitize::{InputLimits, parse_untrusted};

    for histories in [24, 3_000] {
        let xml = substituted_history_chart(histories, true);
        let limits = InputLimits::default();
        assert!(
            xml.len() < limits.max_input_bytes(),
            "population: within the byte limit"
        );
        let chart = parse_untrusted(&xml, &limits)
            .unwrap_or_else(|e| panic!("{histories} history children: {e:?}"));
        let ir = scxml::resolve(&chart).expect("the chart resolves");
        let stored = stored_history_entry_ids(&ir);
        eprintln!(
            "{histories} history children, {} input bytes: {stored} history entry ids stored",
            xml.len()
        );
        assert_eq!(stored, 0, "{histories} history children");
        assert_eq!(ir.check(), Ok(()), "{histories} history children");
    }
}

#[cfg(feature = "xml")]
#[test]
fn every_default_below_the_substituting_parent_refers_to_the_childs_default_entry() {
    use scxml::resolve::HistoryDefaultEntry;
    use scxml::{Domain, StateId};

    let ir = scxml::resolve(
        &scxml::parse_xml(&substituted_history_chart(3_000, true)).expect("the chart parses"),
    )
    .expect("the chart resolves");
    let substituted: Vec<StateId> = ir
        .states
        .iter()
        .enumerate()
        .filter(|(_, s)| {
            s.history_default
                .as_ref()
                .is_some_and(|d| d.entry == HistoryDefaultEntry::SubstitutedChild)
        })
        .map(|(i, _)| StateId::new(u32::try_from(i).unwrap()))
        .collect();
    assert_eq!(substituted.len(), 3_000);
    // `a`, then each region and its final state: what the stored set held.
    let mut expected = vec!["a".to_string()];
    for i in 0..2_000 {
        expected.push(format!("r{i}"));
        expected.push(format!("f{i}"));
    }
    for h in [substituted[0], substituted[2_999]] {
        let read = read_entry(&ir, h);
        assert_eq!(read.domain, Domain::State(StateId::new(0)));
        assert_eq!(ids_of(&ir, &read.entry), expected);
        assert!(read.history.is_empty());
    }
    // `p`'s own default entry enters `h0`, so no default can share it.
    let of_p = ir.states[0].default_entry.as_ref().unwrap();
    assert_eq!(ids_of(&ir, &of_p.entry), ["h0"]);
}

#[cfg(all(feature = "xml", feature = "json"))]
#[test]
fn the_substituted_history_chart_reads_back_from_its_json_at_the_default_limits() {
    use scxml::ResolvedChart;
    use scxml::resolve::ResolveLimits;
    use scxml::sanitize::{InputLimits, parse_untrusted};

    let chart = parse_untrusted(
        &substituted_history_chart(3_000, true),
        &InputLimits::default(),
    )
    .expect("the chart reads");
    let ir = scxml::resolve(&chart).expect("the chart resolves");
    let text = ir.to_json_string().expect("the IR writes");
    let limit = ResolveLimits::default().max_json_bytes();
    eprintln!("the IR's JSON: {} bytes of {limit}", text.len());
    assert!(text.len() <= limit, "{} bytes of {limit}", text.len());
    let back = ResolvedChart::from_json(&text).expect("the IR reads back");
    assert_eq!(back, ir);
}

/// `p`, whose initial names its history child `hp`, which writes no
/// transition, so that `hp`'s default is `c`, the first child of `p` that is
/// not a history state; `c`, whose initial names `ph`, the history child of
/// the parallel state `q` of `regions` atomic regions `r0`, `r1`, ..; and
/// `s`, which goes to `c` on `go`, so that the entry set of its row is the
/// one the rule of `ExitEntry` gives for the target `c` below `p`.
fn initial_history_below_a_substituted_child(regions: usize) -> scxml::Statechart {
    use scxml::{HistoryKind, State, Statechart, Transition};

    let mut kids = vec![State::history("ph", HistoryKind::Shallow)];
    kids.extend((0..regions).map(|i| State::atomic(format!("r{i}"))));
    let c = State::compound("c", "ph", vec![State::parallel("q", kids)]);
    let mut s = State::atomic("s");
    s.transitions.push(Transition::new("go", "c"));
    let p = State::compound(
        "p",
        "hp",
        vec![State::history("hp", HistoryKind::Shallow), c, s],
    );
    Statechart::new("p", vec![p])
}

/// On [`initial_history_below_a_substituted_child`] of `regions` regions:
/// the set `hp`'s default refers to, `c` and `c`'s default entry, against
/// the entry set of `s`'s row, the set the rule gives for `c` below `p`.
fn substituted_child_against_the_rule(regions: usize) {
    use scxml::Domain;
    use scxml::resolve::HistoryDefaultEntry;

    let ir = scxml::resolve(&initial_history_below_a_substituted_child(regions))
        .expect("the chart resolves");
    let at = |id: &str| ir.state_id(id).unwrap_or_else(|| panic!("no state {id}"));
    let default = history_default_of(&ir, "hp");
    assert_eq!(written(&default), None);
    assert_eq!(default.entry, HistoryDefaultEntry::SubstitutedChild);
    let by_reference = read_entry(&ir, at("hp"));
    let by_rule = &ir
        .transitions
        .iter()
        .find(|t| t.source == at("s"))
        .expect("the row of s")
        .exit_entry;
    assert_eq!(by_rule.domain, Domain::State(at("p")));
    eprintln!(
        "{regions} regions: {} ids by reference, {} by the rule",
        by_reference.entry.len(),
        by_rule.entry.len()
    );
    assert_eq!(
        (by_reference.entry.len(), by_rule.entry.len()),
        (3, 3),
        "{regions} regions: ids by reference and by the rule"
    );
    assert_eq!(&by_reference, by_rule, "{regions} regions");
    assert_eq!(ids_of(&ir, &by_rule.entry), ["c", "q", "ph"]);
    assert_eq!(ir.check(), Ok(()), "{regions} regions");
}

#[test]
fn a_substituted_child_names_the_rules_set_at_two_regions() {
    substituted_child_against_the_rule(2);
}

#[test]
fn a_substituted_child_names_the_rules_set_at_two_thousand_regions() {
    substituted_child_against_the_rule(2_000);
}

/// The id of the state [`rule_set_below`] adds at the top of a chart. Every
/// id the generator draws holds a digit, and no example or chart of every
/// form has a state of this id.
#[cfg(feature = "xml")]
const PROBE: &str = "probe";

/// The targets of the default of the history state at `h`, by id: those it
/// writes, or its parent's default as a reader of the IR takes it, a
/// compound parent's initial states, or its first child that is not a
/// history state when they name a history state, and every child of a
/// parallel parent that is not a history state.
#[cfg(feature = "xml")]
fn default_target_ids(ir: &scxml::ResolvedChart, h: scxml::StateId) -> Vec<String> {
    use scxml::{StateId, StateKind};

    let state = &ir.states[h.index()];
    let default = state.history_default.as_ref().expect("a history default");
    let targets: Vec<StateId> = match written(default) {
        Some((targets, _)) => targets.to_vec(),
        None => {
            let parent = &ir.states[state.parent.expect("a parent").index()];
            let history = |s: &StateId| matches!(ir.states[s.index()].kind, StateKind::History(_));
            let plain = parent.children.iter().copied().filter(|c| !history(c));
            match parent.kind {
                StateKind::Parallel => plain.collect(),
                _ if parent.initial.iter().any(&history) => plain.take(1).collect(),
                _ => parent.initial.clone(),
            }
        }
    };
    ids_of(ir, &targets)
        .into_iter()
        .map(str::to_owned)
        .collect()
}

/// The entry set the rule of `ExitEntry` gives for the states `targets` of
/// `chart` below its state `parent`, by id, with the ids of its history
/// targets. `resolve` stores the rule's set for a transition into `targets`
/// from a state added at the top of the chart, [`PROBE`], whose domain is
/// the root; its states inside `parent` are the set below `parent`. On the
/// way up from `parent` the rule enters `parent`, its ancestors and the
/// regions those complete, all outside `parent`, and the regions of a
/// parallel `parent` that no target covers; the targets of a default that
/// refers to a default entry cover every region of a parallel parent, so for
/// them the two sets agree.
#[cfg(feature = "xml")]
fn rule_set_below(
    chart: &scxml::Statechart,
    parent: &str,
    targets: &[String],
) -> (Vec<String>, Vec<String>) {
    use scxml::{State, StateId, Transition};

    let (first, rest) = targets.split_first().expect("a default has a target");
    let mut into = Transition::new("probe", first.as_str());
    into.targets.extend(rest.iter().map(|t| t.as_str().into()));
    let mut probe = State::atomic(PROBE);
    probe.transitions.push(into);
    let mut variant = chart.clone();
    variant.states.push(probe);
    let ir = scxml::resolve(&variant).expect("the chart with the probe resolves");
    let index = ir.index();
    let parent = index.state_id(parent).expect("the parent");
    let probe = index.state_id(PROBE).expect("the probe");
    let row = &ir
        .transitions
        .iter()
        .find(|t| t.source == probe)
        .expect("the row of the probe")
        .exit_entry;
    let inside = |s: &StateId| index.is_descendant(*s, parent);
    let named = |ids: Vec<StateId>| -> Vec<String> {
        ids_of(&ir, &ids).into_iter().map(str::to_owned).collect()
    };
    (
        named(row.entry.iter().copied().filter(inside).collect()),
        named(row.history.iter().map(|t| t.state).filter(inside).collect()),
    )
}

/// For every history default of `chart` whose entry refers to a default
/// entry, the set the reference names against the set the rule of
/// `ExitEntry` gives for the default's targets below the parent
/// ([`rule_set_below`]): how many were compared, or the first that differs.
/// A chart `resolve` refuses holds none.
#[cfg(feature = "xml")]
fn references_against_the_rule(chart: &scxml::Statechart) -> Result<usize, String> {
    use scxml::resolve::HistoryDefaultEntry;
    use scxml::{Domain, StateId};

    assert!(
        chart.find_state(PROBE).is_none(),
        "the chart has no state {PROBE}"
    );
    let Ok(ir) = scxml::resolve(chart) else {
        return Ok(0);
    };
    let mut compared = 0;
    for (i, s) in ir.states.iter().enumerate() {
        let Some(default) = &s.history_default else {
            continue;
        };
        if matches!(default.entry, HistoryDefaultEntry::Stored(_)) {
            continue;
        }
        let h = StateId::new(u32::try_from(i).expect("a chart of fewer states"));
        let parent = s.parent.expect("a history state has a parent");
        let read = read_entry(&ir, h);
        if read.domain != Domain::State(parent) {
            return Err(format!("{}: the domain {:?}", s.id, read.domain));
        }
        let named = |ids: Vec<StateId>| -> Vec<String> {
            ids_of(&ir, &ids).into_iter().map(str::to_owned).collect()
        };
        let by_reference = (
            named(read.entry.clone()),
            named(read.history.iter().map(|t| t.state).collect()),
        );
        let by_rule = rule_set_below(
            chart,
            &ir.states[parent.index()].id,
            &default_target_ids(&ir, h),
        );
        if by_reference != by_rule {
            return Err(format!(
                "{} ({:?}): by reference {by_reference:?}, by the rule {by_rule:?}",
                s.id, default.entry
            ));
        }
        compared += 1;
    }
    Ok(compared)
}

#[cfg(feature = "xml")]
#[test]
fn every_history_default_refers_only_to_the_rules_set() {
    use proptest::test_runner::{Config, TestCaseError, TestRunner};
    use std::sync::atomic::{AtomicUsize, Ordering};

    let mut compared = 0;
    for name in examples::names() {
        compared += references_against_the_rule(&examples::chart(&name))
            .unwrap_or_else(|e| panic!("{name}: {e}"));
    }
    assert_eq!(compared, 2, "the two defaults of history_modes");
    let every_form = references_against_the_rule(&examples::every_form())
        .unwrap_or_else(|e| panic!("the chart of every form: {e}"));
    assert_eq!(every_form, 5, "h, hs, hw, hu and hv");
    let generated = AtomicUsize::new(0);
    let mut runner = TestRunner::new(Config {
        max_global_rejects: 10_000,
        ..Config::default()
    });
    runner
        .run(&chart_gen::arb_chart(), |chart| {
            let compared = references_against_the_rule(&chart).map_err(TestCaseError::fail)?;
            generated.fetch_add(compared, Ordering::Relaxed);
            Ok(())
        })
        .unwrap();
    let generated = generated.into_inner();
    eprintln!("{generated} generated defaults that refer to a default entry");
    assert!(generated > 0, "population: a generated default refers");
}

#[test]
fn a_history_default_below_a_parallel_state_enters_below_it() {
    use scxml::{Domain, HistoryKind, State, StateId, Statechart, Transition, resolve};

    let mut h = State::history("h", HistoryKind::Deep);
    h.transitions.push(Transition::eventless("b1"));
    let q = State::parallel(
        "q",
        vec![
            State::compound("r1", "a1", vec![State::atomic("a1"), State::atomic("b1")]),
            State::compound("r2", "a2", vec![State::atomic("a2"), State::atomic("b2")]),
            h,
        ],
    );
    let ir = resolve(&Statechart::new("q", vec![q])).unwrap();
    let default = history_default_of(&ir, "h");
    let (targets, _) = written(&default).expect("the default is written");
    assert_eq!(ids_of(&ir, targets), ["b1"]);
    // Relative to `q`: neither `q` nor its other region, which the engine
    // completes after it substitutes the default.
    let stored = stored_entry(&default).expect("the default stores its set");
    assert_eq!(stored.domain, Domain::State(StateId::new(0)));
    assert_eq!(ids_of(&ir, &stored.entry), ["r1", "b1"]);
}

#[cfg(feature = "xml")]
#[test]
fn every_compound_state_has_an_initial_list() {
    use scxml::{Domain, StateId, StateKind};

    let mut compounds = 0;
    for (name, ir) in examples::all_resolved() {
        assert!(!ir.initial.is_empty(), "{name}: the chart enters a state");
        assert_eq!(ir.initial_entry.domain, Domain::Root);
        for (index, s) in ir.states.iter().enumerate() {
            // A compound and a parallel state have a default entry, relative
            // to the state; no other state has one.
            let entered = matches!(s.kind, StateKind::Compound | StateKind::Parallel);
            assert_eq!(s.default_entry.is_some(), entered, "{name}: {}", s.id);
            if let Some(entry) = &s.default_entry {
                let at = StateId::new(u32::try_from(index).unwrap());
                assert_eq!(entry.domain, Domain::State(at), "{name}: {}", s.id);
            }
            if s.kind != StateKind::Compound {
                assert!(s.initial.is_empty(), "{name}: {} has an initial", s.id);
                continue;
            }
            compounds += 1;
            assert!(!s.initial.is_empty(), "{name}: {} has no initial", s.id);
            for initial in &s.initial {
                // Each state entered by default lies below the state.
                let mut at = ir.states[initial.index()].parent;
                while let Some(p) = at.filter(|p| p.index() != index) {
                    at = ir.states[p.index()].parent;
                }
                assert!(at.is_some(), "{name}: {} enters a state outside it", s.id);
            }
        }
    }
    assert!(
        compounds > 0,
        "population: the examples hold compound states"
    );
}

#[cfg(feature = "xml")]
#[test]
fn state_named_finds_what_a_linear_search_finds() {
    use scxml::{StateId, TransitionId, parse_xml, resolve};

    let mut states = 0;
    for name in [
        "document_lifecycle",
        "history_modes",
        "new_product_approval",
        "onboarding_approval",
        "parallel_checks",
        "settlement",
    ] {
        let path = format!("{}/examples/{name}.scxml", env!("CARGO_MANIFEST_DIR"));
        let ir = resolve(&parse_xml(&std::fs::read_to_string(path).unwrap()).unwrap()).unwrap();
        let index = ir.index();
        for (i, s) in ir.states.iter().enumerate() {
            states += 1;
            let at = StateId::new(i as u32);
            let found = ir.states.iter().find(|x| x.id == s.id);
            assert_eq!(ir.state_named(&s.id), found, "{name}: {}", s.id);
            assert_eq!(ir.state_id(&s.id), Some(at), "{name}: {}", s.id);
            assert_eq!(index.state_id(&s.id), Some(at));
            assert_eq!(ir.state(at), Some(s));
            assert_eq!(index.parent(at), s.parent);
            assert_eq!(index.children(at), s.children.as_slice());
            // The ancestors are the parent chain, and each is an ancestor.
            let mut chain = Vec::new();
            let mut up = s.parent;
            while let Some(p) = up {
                chain.push(p);
                up = ir.states[p.index()].parent;
            }
            assert_eq!(index.ancestors(at).collect::<Vec<_>>(), chain);
            for a in &chain {
                assert!(index.is_descendant(at, *a));
                assert!(!index.is_descendant(*a, at));
            }
        }
        for (i, t) in ir.transitions.iter().enumerate() {
            assert_eq!(ir.transition(TransitionId::new(i as u32)), Some(t));
        }
        // Out of range: an empty answer.
        let past = StateId::new(ir.states.len() as u32);
        assert_eq!(ir.state(past), None);
        assert_eq!(index.parent(past), None);
        assert!(index.children(past).is_empty());
        assert_eq!(index.ancestors(past).count(), 0);
        assert_eq!(
            ir.transition(TransitionId::new(ir.transitions.len() as u32)),
            None
        );
        assert_eq!(ir.state_named("no such state"), None);
        assert_eq!(index.state_id("no such state"), None);
    }
    assert!(states > 0, "population");
}

/// The proper ancestors of `state` by the parent links alone, nearest first.
/// The walk takes at most one step per state, so a loop cannot hang it.
#[cfg(feature = "validate")]
fn naive_ancestors(ir: &scxml::ResolvedChart, state: scxml::StateId) -> Vec<scxml::StateId> {
    let mut chain = Vec::new();
    let mut at = ir.states.get(state.index()).and_then(|s| s.parent);
    while let Some(p) = at {
        if chain.len() == ir.states.len() {
            break;
        }
        chain.push(p);
        at = ir.states.get(p.index()).and_then(|s| s.parent);
    }
    chain
}

/// Assert that the index of `ir` answers `ancestors`, `is_descendant` and
/// `children` as a naive walk over the parent links does, for every state
/// and every pair of states.
#[cfg(feature = "validate")]
fn assert_the_index_is_naive(ir: &scxml::ResolvedChart) {
    use scxml::StateId;

    let index = ir.index();
    let ids: Vec<StateId> = (0..ir.states.len())
        .map(|i| StateId::new(i as u32))
        .collect();
    for &s in &ids {
        let up = naive_ancestors(ir, s);
        assert_eq!(
            index.ancestors(s).collect::<Vec<_>>(),
            up,
            "ancestors of {s}"
        );
        let kids: Vec<StateId> = ids
            .iter()
            .copied()
            .filter(|c| ir.states[c.index()].parent == Some(s))
            .collect();
        assert_eq!(index.children(s), kids.as_slice(), "children of {s}");
        for &a in &ids {
            assert_eq!(index.is_descendant(s, a), up.contains(&a), "{s} below {a}");
        }
    }
}

#[cfg(feature = "validate")]
#[test]
fn the_index_answers_like_a_naive_walk() {
    use proptest::prelude::*;
    use proptest::test_runner::{Config, TestRunner};
    use std::sync::atomic::{AtomicUsize, Ordering};

    // The charts the generator builds through the model API, where they
    // resolve.
    let resolved = AtomicUsize::new(0);
    let mut runner = TestRunner::new(Config {
        max_global_rejects: 10_000,
        ..Config::default()
    });
    runner
        .run(&chart_gen::arb_chart(), |chart| {
            if let Ok(ir) = scxml::resolve(&chart) {
                resolved.fetch_add(1, Ordering::Relaxed);
                assert_the_index_is_naive(&ir);
            }
            Ok(())
        })
        .unwrap();
    assert!(resolved.into_inner() > 0, "population: some charts resolve");

    // IRs drawn directly as parent arrays: each state's parent among the
    // states before it, or none, with depth, children and kinds filled in to
    // agree, where `check` accepts them.
    let accepted = AtomicUsize::new(0);
    let mut runner = TestRunner::new(Config::default());
    let parents = (1usize..=10).prop_flat_map(|n| {
        (
            prop::collection::vec(any::<prop::sample::Index>(), n),
            prop::collection::vec(any::<bool>(), n),
        )
    });
    runner
        .run(
            &parents
                .prop_map(|(parents, kinds)| chart_of_parents(&parents, &kinds))
                .prop_filter("check accepts the chart", |ir| ir.check().is_ok()),
            |ir| {
                accepted.fetch_add(1, Ordering::Relaxed);
                assert_the_index_is_naive(&ir);
                Ok(())
            },
        )
        .unwrap();
    assert!(accepted.into_inner() > 0, "population: check accepts some");
}

/// A resolved chart whose states have the parents `parents` draws: state
/// `i`'s parent is the position `parents[i]` picks among `0..=i`, where `i`
/// itself means none. Depths and children follow from the parents; a state
/// with children is compound or parallel and a leaf atomic or final, as
/// `kinds[i]` says. The chart and each compound state enter their first
/// state.
#[cfg(feature = "validate")]
fn chart_of_parents(parents: &[proptest::sample::Index], kinds: &[bool]) -> scxml::ResolvedChart {
    use scxml::{State, StateId, StateKind, Statechart, resolve};

    let mut ir = resolve(&Statechart::new("s0", vec![State::atomic("s0")])).unwrap();
    let template = ir.states[0].clone();
    let n = parents.len();
    let parent: Vec<Option<usize>> = parents
        .iter()
        .enumerate()
        .map(|(i, pick)| Some(pick.index(i + 1)).filter(|&p| p < i))
        .collect();
    let mut states: Vec<scxml::ResolvedState> = (0..n)
        .map(|i| scxml::ResolvedState {
            id: format!("s{i}").into(),
            parent: parent[i].map(|p| StateId::new(p as u32)),
            ..template.clone()
        })
        .collect();
    for (i, p) in parent.iter().enumerate() {
        if let Some(p) = *p {
            states[i].depth = states[p].depth + 1;
            states[p].children.push(StateId::new(i as u32));
        }
    }
    for (s, &flag) in states.iter_mut().zip(kinds) {
        s.kind = match (s.children.first(), flag) {
            (Some(&first), false) => {
                s.initial = vec![first];
                StateKind::Compound
            }
            (Some(_), true) => StateKind::Parallel,
            (None, false) => StateKind::Atomic,
            (None, true) => StateKind::Final,
        };
    }
    ir.states = states;
    ir.initial = vec![StateId::new(0)];
    ir
}

#[test]
fn the_index_ends_on_a_parent_cycle() {
    use scxml::{State, StateId, Statechart, resolve};

    let chart = Statechart::new(
        "p",
        vec![
            State::compound(
                "p",
                "a",
                vec![
                    State::atomic("a"),
                    State::compound("q", "b", vec![State::atomic("b")]),
                ],
            ),
            State::final_state("f"),
        ],
    );
    let mut ir = resolve(&chart).unwrap();
    // `a` and `q` become each other's parent.
    let (a, q) = (StateId::new(1), StateId::new(2));
    assert_eq!(
        (ir.states[1].id.as_str(), ir.states[2].id.as_str()),
        ("a", "q")
    );
    ir.states[a.index()].parent = Some(q);
    ir.states[q.index()].parent = Some(a);
    let n = ir.states.len();
    let index = ir.index();
    for i in 0..=n {
        let s = StateId::new(i as u32);
        assert!(index.ancestors(s).take(n + 1).count() <= n, "{s}");
    }
}

#[cfg(feature = "xml")]
#[test]
fn every_resolved_example_passes_the_check() {
    let charts = examples::all_resolved();
    assert!(!charts.is_empty(), "population: the examples");
    for (name, ir) in charts {
        assert_eq!(ir.check(), Ok(()), "{name}");
    }
}

/// Run `f` on its own thread and wait at most 60 seconds for its answer,
/// printing the time the call took.
///
/// This turns a call that never returns into a failure; it asserts nothing
/// about the call's cost. It cannot fail a call that returns: every chart
/// given to it holds at most a few hundred states or transitions, a debug
/// build answers each in milliseconds, and 60 seconds is more than a
/// thousand times that, which no loaded runner reaches.
fn answers<T: Send + 'static>(what: &str, f: impl FnOnce() -> T + Send + 'static) -> T {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let start = std::time::Instant::now();
        let answer = f();
        let _ = tx.send((answer, start.elapsed()));
    });
    match rx.recv_timeout(std::time::Duration::from_secs(60)) {
        Ok((answer, took)) => {
            eprintln!("{what}: answered in {took:?}");
            answer
        }
        Err(e) => panic!("{what}: no answer within 60 seconds ({e})"),
    }
}

#[test]
fn resolve_refuses_by_name() {
    use scxml::{
        Depth, Limit, ResolveLimits, ScxmlError, State, Statechart, Transition, resolve_with,
    };

    let go = |id: &str, target: &str| {
        let mut s = State::atomic(id);
        s.transitions.push(Transition::new("go", target));
        s
    };
    // a -> b -> c, three states, two transitions, each entering one state.
    let line = || {
        Statechart::new(
            "a",
            vec![go("a", "b"), go("b", "c"), State::final_state("c")],
        )
    };
    // A chain of compound states whose deepest state, `s{depth}`, is final.
    let chain = |depth: usize| {
        let mut state = State::final_state(format!("s{depth}"));
        for i in (0..depth).rev() {
            let child = state.id.clone();
            state = State::compound(format!("s{i}"), child, vec![state]);
        }
        Statechart::new("s0", vec![state])
    };
    let defaults = ResolveLimits::default();
    assert_eq!(defaults.max_depth(), Depth::DEFAULT);
    assert_eq!(defaults.max_states(), 100_000);
    assert_eq!(defaults.max_rows(), 1_000_000);
    assert_eq!(defaults.max_entry_ids(), 10_000_000);
    assert_eq!(defaults.max_json_bytes(), 67_108_864);
    assert_eq!(defaults.max_history_steps(), 1_000_000);
    let shallow = defaults
        .clone()
        .with_max_depth(Depth::new(3).expect("within the ceiling"));

    let mut lost = go("a", "b");
    lost.transitions.push(Transition::new("lost", "nowhere"));
    let mut late = go("a", "b");
    late.transitions.push({
        let mut t = Transition::new("later", "b");
        t.delay = Some("soon".into());
        t
    });
    let cases: Vec<(&str, Statechart, ResolveLimits, ScxmlError)> = vec![
        (
            "a repeated id",
            Statechart::new(
                "a",
                vec![go("a", "b"), State::atomic("a"), State::final_state("b")],
            ),
            defaults.clone(),
            ScxmlError::DuplicateStateId {
                id: "a".into(),
                index: 1,
            },
        ),
        (
            "an unknown target",
            Statechart::new("a", vec![lost, State::final_state("b")]),
            defaults.clone(),
            ScxmlError::UnknownTarget {
                state: "a".into(),
                transition: 1,
                target: "nowhere".into(),
            },
        ),
        (
            "an initial that names no state",
            Statechart::new("missing", vec![go("a", "b"), State::final_state("b")]),
            defaults.clone(),
            ScxmlError::InvalidInitial("missing".into()),
        ),
        (
            "a state one past the depth limit",
            chain(4),
            shallow.clone(),
            ScxmlError::DepthLimitExceeded {
                state: "s4".into(),
                limit: 3,
            },
        ),
        (
            "a delay that does not parse",
            Statechart::new("a", vec![late, State::final_state("b")]),
            defaults.clone(),
            ScxmlError::InvalidDelay {
                state: "a".into(),
                transition: Some(1),
                delay: "soon".into(),
            },
        ),
        (
            "too many states",
            line(),
            defaults.clone().with_max_states(2),
            ScxmlError::LimitExceeded {
                what: Limit::States,
                limit: 2,
                actual: 3,
            },
        ),
        (
            "too many transitions",
            line(),
            defaults.clone().with_max_rows(1),
            ScxmlError::LimitExceeded {
                what: Limit::Transitions,
                limit: 1,
                actual: 2,
            },
        ),
        (
            "too many entered states",
            line(),
            defaults.clone().with_max_entry_ids(1),
            ScxmlError::LimitExceeded {
                what: Limit::EntryIds,
                limit: 1,
                actual: 2,
            },
        ),
    ];
    for (what, chart, limits, expected) in cases {
        let answer = answers(what, move || resolve_with(&chart, &limits));
        assert_eq!(answer, Err(expected), "{what}");
    }

    // At the limits each refusal is a step past, the charts resolve.
    let at = [
        (chain(3), shallow),
        (line(), defaults.clone().with_max_states(3)),
        (line(), defaults.clone().with_max_rows(2)),
        // Two transitions entering one state each, and the initial entry.
        (line(), defaults.with_max_entry_ids(3)),
    ];
    for (chart, limits) in at {
        assert!(
            answers("a chart at the limits", move || resolve_with(
                &chart, &limits
            ))
            .is_ok()
        );
    }

    // Actions nested one level past the bound are refused, in every list
    // and through every path, and at the bound they resolve. A chart 33
    // levels deep cannot keep resolve from returning, so these calls need no
    // thread.
    let limits = ResolveLimits::default();
    for list in NestedIn::ALL {
        for path in NestedThrough::ALL {
            let deep = |levels| chart_with_nested(list, action_nested(levels, path));
            assert_eq!(
                resolve_with(&deep(scxml::MAX_ACTION_DEPTH + 1), &limits),
                Err(ScxmlError::LimitExceeded {
                    what: Limit::ActionNesting,
                    limit: scxml::MAX_ACTION_DEPTH,
                    actual: scxml::MAX_ACTION_DEPTH + 1,
                }),
                "{list:?} through {path:?}"
            );
            assert!(
                resolve_with(&deep(scxml::MAX_ACTION_DEPTH), &limits).is_ok(),
                "{list:?} through {path:?}"
            );
        }
    }
}

/// The way an action holds the action nested in it.
#[derive(Debug, Clone, Copy)]
enum NestedThrough {
    If,
    ElseIf,
    Else,
    Foreach,
}

impl NestedThrough {
    const ALL: [Self; 4] = [Self::If, Self::ElseIf, Self::Else, Self::Foreach];
}

/// An action whose innermost action lies `levels` levels below it, each level
/// through `path`, built from the inside out.
fn action_nested(levels: usize, path: NestedThrough) -> scxml::Action {
    nest(scxml::Action::raise("deep"), levels, path)
}

/// `action` nested `levels` levels deep, each level through `path`.
fn nest(action: scxml::Action, levels: usize, path: NestedThrough) -> scxml::Action {
    use scxml::{Action, ActionKind, ElseIf};

    let mut action = action;
    for _ in 0..levels {
        let inner = vec![action];
        let kind = match path {
            NestedThrough::If => ActionKind::If {
                cond: "c".into(),
                actions: inner,
                else_ifs: Vec::new(),
                else_actions: None,
            },
            NestedThrough::ElseIf => ActionKind::If {
                cond: "c".into(),
                actions: Vec::new(),
                else_ifs: vec![ElseIf {
                    cond: "d".into(),
                    actions: inner,
                }],
                else_actions: None,
            },
            NestedThrough::Else => ActionKind::If {
                cond: "c".into(),
                actions: Vec::new(),
                else_ifs: Vec::new(),
                else_actions: Some(inner),
            },
            NestedThrough::Foreach => ActionKind::Foreach {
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

/// The action list of a chart that holds a nested action.
#[derive(Debug, Clone, Copy)]
enum NestedIn {
    Entry,
    Exit,
    Initial,
    Transition,
    Finalize,
}

impl NestedIn {
    const ALL: [Self; 5] = [
        Self::Entry,
        Self::Exit,
        Self::Initial,
        Self::Transition,
        Self::Finalize,
    ];
}

/// The chart `p > (a -> b)`, valid apart from `action`, which it holds in
/// `list`: `a`'s entry or exit actions, `p`'s initial actions, the actions of
/// `a`'s transition, or the `<finalize>` of an invocation of `a`.
fn chart_with_nested(list: NestedIn, action: scxml::Action) -> scxml::Statechart {
    use scxml::{Invoke, State, Statechart, Transition};

    let mut go = Transition::new("go", "b");
    let mut a = State::atomic("a");
    let mut initial = Vec::new();
    match list {
        NestedIn::Entry => a.on_entry.push(action),
        NestedIn::Exit => a.on_exit.push(action),
        NestedIn::Initial => initial.push(action),
        NestedIn::Transition => go.actions.push(action),
        NestedIn::Finalize => {
            let mut invoke = Invoke::new();
            invoke.finalize.push(action);
            a.invokes.push(invoke);
        }
    }
    a.transitions.push(go);
    let mut p = State::compound("p", "a", vec![a, State::final_state("b")]);
    p.initial_actions = initial;
    Statechart::new("p", vec![p])
}

#[test]
fn resolve_refuses_deep_actions_before_interning() {
    use scxml::{Limit, ScxmlError, resolve};

    // 256 KiB of stack and 100,000 levels of `<if>`: interning or hashing the
    // tree would recurse once per level and overflow it.
    let refused = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let chart =
                chart_with_nested(NestedIn::Entry, action_nested(100_000, NestedThrough::If));
            resolve(&chart).err()
        })
        .expect("a thread")
        .join()
        .expect("resolve returns on a small stack");
    assert!(
        matches!(
            refused,
            Some(ScxmlError::LimitExceeded {
                what: Limit::ActionNesting,
                ..
            })
        ),
        "{refused:?}"
    );
}

#[cfg(feature = "validate")]
#[test]
fn validate_and_resolve_refuse_deep_actions_alike() {
    use scxml::{Limit, ScxmlError, resolve, validate};

    let refusal = ScxmlError::LimitExceeded {
        what: Limit::ActionNesting,
        limit: scxml::MAX_ACTION_DEPTH,
        actual: scxml::MAX_ACTION_DEPTH + 1,
    };
    for list in NestedIn::ALL {
        for path in NestedThrough::ALL {
            let at = chart_with_nested(list, action_nested(scxml::MAX_ACTION_DEPTH, path));
            assert_eq!(validate(&at), Ok(()), "{list:?} through {path:?}");
            assert!(resolve(&at).is_ok(), "{list:?} through {path:?}");

            let past = chart_with_nested(list, action_nested(scxml::MAX_ACTION_DEPTH + 1, path));
            assert_eq!(
                validate(&past),
                Err(refusal.clone()),
                "{list:?} through {path:?}"
            );
            assert_eq!(
                resolve(&past).err(),
                validate(&past).err(),
                "{list:?} through {path:?}"
            );
        }
    }
}

#[test]
fn resolve_builds_without_validate() {
    use scxml::{State, Statechart, Transition, resolve};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    let ir = resolve(&Statechart::new("a", vec![a, State::final_state("b")]))
        .expect("the chart resolves");
    assert_eq!(ir.states.len(), 2);
    assert_eq!(ir.transitions.len(), 1);
}

#[test]
fn an_empty_descriptor_is_refused_by_resolve() {
    use scxml::{ScxmlError, State, Statechart, Transition, resolve};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new(".*", "b"));
    assert_eq!(
        resolve(&Statechart::new("a", vec![a, State::final_state("b")])),
        Err(ScxmlError::EmptyEventDescriptor {
            state: "a".into(),
            transition: 0,
            event: ".*".into(),
        })
    );
}

#[cfg(all(feature = "json", feature = "xml"))]
#[test]
fn from_json_with_applies_its_byte_and_count_bounds() {
    use scxml::{
        IR_LAYOUT, Limit, RESOLVED_CHART_SCHEMA, ResolveLimits, ResolvedChart, ScxmlError,
    };

    assert_eq!(IR_LAYOUT, 1);
    let schema: serde_json::Value =
        serde_json::from_str(RESOLVED_CHART_SCHEMA).expect("the schema is JSON");
    assert!(schema.get("properties").is_some());

    let path = format!("{}/examples/settlement.scxml", env!("CARGO_MANIFEST_DIR"));
    let ir = scxml::resolve(&scxml::parse_xml(&std::fs::read_to_string(path).unwrap()).unwrap())
        .unwrap();
    let json = ir.to_json_string().unwrap();
    let defaults = ResolveLimits::default();
    assert_eq!(
        ResolvedChart::from_json_with(&json, &defaults),
        Ok(ir.clone())
    );
    assert_eq!(ResolvedChart::from_json_unchecked(&json), Ok(ir.clone()));
    assert_eq!(ResolvedChart::from_json(&json), Ok(ir.clone()));

    let bytes = defaults.clone().with_max_json_bytes(json.len() - 1);
    assert_eq!(
        ResolvedChart::from_json_with(&json, &bytes),
        Err(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit: json.len() - 1,
            actual: json.len(),
        })
    );
    // The byte bound is applied before the text is read.
    assert!(matches!(
        ResolvedChart::from_json_with("{", &defaults.clone().with_max_json_bytes(0)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            ..
        })
    ));
    let states = ir.states.len();
    assert_eq!(
        ResolvedChart::from_json_with(&json, &defaults.clone().with_max_states(states - 1)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::States,
            limit: states - 1,
            actual: states,
        })
    );
    let rows = ir.transitions.len();
    assert_eq!(
        ResolvedChart::from_json_with(&json, &defaults.with_max_rows(rows - 1)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::Transitions,
            limit: rows - 1,
            actual: rows,
        })
    );
}

/// The resolved chart `p > (a -> b)`: `a`'s transition has a guard, a delay
/// with a fraction, a quorum and an action, and `b` is final.
#[cfg(feature = "json")]
fn envelope_chart() -> scxml::ResolvedChart {
    use scxml::{Action, State, Statechart, Transition, resolve};

    let go = Transition::new("go", "b")
        .with_guard("ready")
        .with_delay("PT1.5S")
        .with_quorum(2)
        .with_action(Action::raise("done"));
    let mut a = State::atomic("a");
    a.transitions.push(go);
    let p = State::compound("p", "a", vec![a, State::final_state("b")]);
    resolve(&Statechart::new("p", vec![p])).unwrap()
}

/// The resolved chart of every form, `examples::every_form`.
#[cfg(feature = "json")]
fn every_form_ir() -> scxml::ResolvedChart {
    scxml::resolve(&examples::every_form()).unwrap()
}

/// The resolved chart whose entry action nests [`scxml::MAX_ACTION_DEPTH`]
/// levels through `else_ifs`, the deepest way one action holds another in
/// the IR's JSON, around a send with a parameter, the deepest form inside an
/// action. The parameter's expression is the only text `"deepest"`.
#[cfg(feature = "json")]
fn deepest_ir() -> scxml::ResolvedChart {
    use scxml::{
        Action, ActionKind, MAX_ACTION_DEPTH, Param, ParamValue, SendMessage, ValueOrExpr, resolve,
    };

    let send = Action {
        kind: ActionKind::Send {
            message: SendMessage::Event {
                event: ValueOrExpr::Value("e".into()),
                namelist: Vec::new(),
                params: vec![Param {
                    name: "p".into(),
                    value: ParamValue::Expr("deepest".into()),
                }],
            },
            target: None,
            send_type: None,
            id: None,
            delay: None,
        },
    };
    let action = nest(send, MAX_ACTION_DEPTH, NestedThrough::ElseIf);
    resolve(&chart_with_nested(NestedIn::Entry, action)).unwrap()
}

/// The deepest nesting of arrays and objects in `v`, the outermost counting
/// one.
#[cfg(feature = "json")]
fn json_nesting(v: &serde_json::Value) -> usize {
    use serde_json::Value;

    match v {
        Value::Array(items) => 1 + items.iter().map(json_nesting).max().unwrap_or(0),
        Value::Object(members) => 1 + members.values().map(json_nesting).max().unwrap_or(0),
        _ => 0,
    }
}

#[cfg(feature = "json")]
#[test]
fn from_json_refuses_by_name() {
    use scxml::resolve::IrError;
    use scxml::{
        Depth, Limit, MAX_ACTION_DEPTH, ResolveLimits, ResolvedChart, ScxmlError, StateId,
    };
    use serde_json::{Value, json};

    let ir = envelope_chart();
    let good = ir.to_json().unwrap();
    let edited = |edit: &dyn Fn(&mut Value)| {
        let mut doc = good.clone();
        edit(&mut doc);
        doc.to_string()
    };
    let is_json = |result: scxml::Result<ResolvedChart>| matches!(result, Err(ScxmlError::Json(_)));
    assert_eq!(ResolvedChart::from_json(&good.to_string()), Ok(ir.clone()));

    // The envelope.
    for bare in [
        good["chart"].to_string(),
        serde_json::to_string(&ir).unwrap(),
    ] {
        assert!(is_json(ResolvedChart::from_json(&bare)), "a bare chart");
    }
    let format = edited(&|d| d["format"] = json!("x"));
    let layout = edited(&|d| d["layout"] = json!(2));
    let version = edited(&|d| d["fingerprint_version"] = json!(9));
    assert_eq!(
        ResolvedChart::from_json(&format),
        Err(ScxmlError::Ir(IrError::UnknownFormat { found: "x".into() }))
    );
    assert_eq!(
        ResolvedChart::from_json(&layout),
        Err(ScxmlError::Ir(IrError::UnknownLayout { found: 2 }))
    );
    assert_eq!(
        ResolvedChart::from_json(&version),
        Err(ScxmlError::Ir(IrError::UnknownFingerprintVersion {
            found: 9
        }))
    );
    let without_version = edited(&|d| {
        d.as_object_mut().unwrap().remove("fingerprint_version");
    });
    let version_as_text = edited(&|d| d["fingerprint_version"] = json!("1"));
    for doc in [&without_version, &version_as_text] {
        assert!(is_json(ResolvedChart::from_json(doc)), "{doc}");
        assert!(is_json(ResolvedChart::from_json_unchecked(doc)), "{doc}");
    }
    // Text inside a string is not nesting: the brackets and the escaped quote
    // of this format are its own.
    let bracketed = format!("\"{}", "[".repeat(1_000));
    assert_eq!(
        ResolvedChart::from_json(&edited(&|d| d["format"] = json!(bracketed))),
        Err(ScxmlError::Ir(IrError::UnknownFormat {
            found: bracketed.clone()
        }))
    );

    // The chart's form. Each object is named by its JSON pointer.
    for at in [
        "",
        "/chart",
        "/chart/states/1",
        "/chart/transitions/0",
        "/chart/actions/0",
        "/chart/actions/0/kind",
    ] {
        let doc = edited(&|d| {
            let members = d.pointer_mut(at).unwrap().as_object_mut().unwrap();
            members.insert("extra".into(), json!(1));
        });
        assert!(
            is_json(ResolvedChart::from_json(&doc)),
            "an extra property at {at:?}"
        );
    }
    for (at, key) in [
        ("/chart", "name"),
        ("/chart/states/1", "parent"),
        ("/chart/states/1", "default_entry"),
        ("/chart/transitions/0", "guard_id"),
        ("/chart/transitions/0", "delay"),
    ] {
        let doc = edited(&|d| {
            let members = d.pointer_mut(at).unwrap().as_object_mut().unwrap();
            assert!(members.remove(key).is_some(), "{at}/{key}");
        });
        assert!(
            is_json(ResolvedChart::from_json(&doc)),
            "the nullable property {at}/{key} left out"
        );
        assert!(
            is_json(ResolvedChart::from_json_unchecked(&doc)),
            "{at}/{key}"
        );
    }
    // A property of a model type that a chart's own JSON may leave out.
    let every = every_form_ir().to_json().unwrap();
    let at_if = every["chart"]["actions"]
        .as_array()
        .unwrap()
        .iter()
        .position(|a| a["kind"]["type"] == "if")
        .unwrap();
    for key in ["else_ifs", "else_actions"] {
        let mut doc = every.clone();
        doc["chart"]["actions"][at_if]["kind"]
            .as_object_mut()
            .unwrap()
            .remove(key);
        assert!(
            is_json(ResolvedChart::from_json(&doc.to_string())),
            "an if without {key}"
        );
    }
    assert!(is_json(ResolvedChart::from_json(&edited(&|d| {
        d["chart"]["states"][1]["depth"] = json!(4_294_967_296u64)
    }))));
    assert!(is_json(ResolvedChart::from_json(&edited(&|d| {
        d["chart"]["transitions"][0]["delay"]["nanos"] = json!(1_000_000_000)
    }))));

    // A unit variant written as an object that holds null, and a null state
    // beside a domain that holds none, are members the chart does not write
    // back. Each is refused alone, and beside a nullable property left out,
    // by both readers and by the schema.
    let schema: Value = serde_json::from_str(scxml::RESOLVED_CHART_SCHEMA).unwrap();
    let place = |doc: &Value, list: &str, test: &dyn Fn(&Value) -> bool| {
        let items = doc["chart"][list].as_array().unwrap();
        format!("/chart/{list}/{}", items.iter().position(test).unwrap())
    };
    let parallel = place(&every, "states", &|s| s["kind"] == "parallel");
    let history = place(&every, "states", &|s| s["kind"].get("history").is_some());
    let internal = place(&every, "transitions", &|t| {
        t["transition_type"] == "internal"
    });
    let restore = place(&every, "transitions", &|t| {
        t["exit_entry"]["history"]
            .as_array()
            .is_some_and(|h| !h.is_empty())
    });
    assert_eq!(
        good["chart"]["initial_entry"]["domain"],
        json!({"kind": "root"})
    );
    let spellings = [
        (
            &good,
            "/chart/states/0/kind".to_owned(),
            json!({"compound": null}),
        ),
        (
            &good,
            "/chart/states/1/kind".to_owned(),
            json!({"atomic": null}),
        ),
        (
            &good,
            "/chart/states/2/kind".to_owned(),
            json!({"final": null}),
        ),
        (&good, "/chart/binding".to_owned(), json!({"early": null})),
        (
            &good,
            "/chart/transitions/0/transition_type".to_owned(),
            json!({"external": null}),
        ),
        (
            &good,
            "/chart/initial_entry/domain".to_owned(),
            json!({"kind": "root", "state": null}),
        ),
        (
            &good,
            "/chart/transitions/0/exit_entry/domain".to_owned(),
            json!({"kind": "targetless", "state": null}),
        ),
        (
            &every,
            format!("{parallel}/kind"),
            json!({"parallel": null}),
        ),
        (
            &every,
            format!("{history}/kind"),
            json!({"history": {"deep": null}}),
        ),
        (
            &every,
            format!("{internal}/transition_type"),
            json!({"internal": null}),
        ),
        (
            &every,
            format!("{restore}/exit_entry/history/0/kind"),
            json!({"deep": null}),
        ),
    ];
    for (base, at, spelled) in spellings {
        let mut alone = base.clone();
        *alone.pointer_mut(&at).unwrap() = spelled;
        let mut beside = alone.clone();
        let row = beside["chart"]["transitions"][0].as_object_mut().unwrap();
        assert!(row.remove("guard_id").is_some(), "{at}");
        for (what, doc) in [("alone", &alone), ("beside a guard left out", &beside)] {
            let text = doc.to_string();
            assert!(is_json(ResolvedChart::from_json(&text)), "{at} {what}");
            assert!(
                is_json(ResolvedChart::from_json_unchecked(&text)),
                "{at} {what}"
            );
            assert!(
                !json_schema::errors(&schema, doc).is_empty(),
                "the schema on {at} {what}"
            );
        }
    }
    // serde refuses a domain without the state its variant holds.
    let stateless = edited(&|d| {
        let domain = &mut d["chart"]["transitions"][0]["exit_entry"]["domain"];
        assert_eq!(domain["kind"], "state");
        domain.as_object_mut().unwrap().remove("state");
    });
    assert!(is_json(ResolvedChart::from_json_unchecked(&stateless)));
    // Members in another order than the writer's, and a member name written
    // with an escape, are read.
    let written = ir.to_json_string().unwrap();
    let sorted = good.to_string();
    assert!(
        written.find("\"name\"") < written.find("\"actions\""),
        "population: the writer's order"
    );
    assert!(
        sorted.find("\"actions\"") < sorted.find("\"name\""),
        "population: another order"
    );
    let escaped = sorted.replacen("\"guard_id\"", "\"g\\u0075ard_id\"", 1);
    assert_ne!(escaped, sorted);
    assert_eq!(ResolvedChart::from_json(&escaped), Ok(ir.clone()));
    assert_eq!(
        json_schema::errors(&schema, &serde_json::from_str(&escaped).unwrap()),
        Vec::<String>::new()
    );

    // The structure and the fingerprint.
    assert_eq!(
        ResolvedChart::from_json(&edited(&|d| d["chart"]["states"][1]["parent"] = json!(1))),
        Err(ScxmlError::Ir(IrError::ParentOrder {
            state: StateId::new(1)
        }))
    );
    let renamed = edited(&|d| d["chart"]["states"][1]["id"] = json!("renamed"));
    match ResolvedChart::from_json(&renamed) {
        Err(ScxmlError::Ir(IrError::FingerprintMismatch { stated, computed })) => {
            assert_eq!(stated, ir.fingerprint());
            assert_ne!(computed, stated);
        }
        other => panic!("an edited chart: {other:?}"),
    }

    // The bounds of `from_json_with`.
    let defaults = ResolveLimits::default();
    let not_json = "x".repeat(100);
    assert_eq!(
        ResolvedChart::from_json_with(&not_json, &defaults.clone().with_max_json_bytes(99)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit: 99,
            actual: 100,
        })
    );
    let text = good.to_string();
    let states = ir.states.len();
    assert_eq!(
        ResolvedChart::from_json_with(&text, &defaults.clone().with_max_states(states - 1)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::States,
            limit: states - 1,
            actual: states,
        })
    );
    let rows = ir.transitions.len();
    assert_eq!(
        ResolvedChart::from_json_with(&text, &defaults.clone().with_max_rows(rows - 1)),
        Err(ScxmlError::LimitExceeded {
            what: Limit::Transitions,
            limit: rows - 1,
            actual: rows,
        })
    );
    assert_eq!(
        ResolvedChart::from_json_with(&text, &defaults.with_max_depth(Depth::new(0).unwrap())),
        Err(ScxmlError::Ir(IrError::TooDeep {
            state: StateId::new(1),
            limit: 0
        }))
    );

    // An action one level past the bound, through an `if`'s own actions.
    let mut deep = scxml::resolve(&chart_with_nested(
        NestedIn::Entry,
        action_nested(MAX_ACTION_DEPTH, NestedThrough::If),
    ))
    .unwrap();
    assert_eq!(deep.actions.len(), 1, "population: the one entry action");
    deep.actions[0] = action_nested(MAX_ACTION_DEPTH + 1, NestedThrough::If);
    let past = deep.to_json_string().unwrap();
    let levels = json_nesting(&deep.to_json().unwrap());
    assert!(
        levels < 128,
        "{levels} levels: within serde_json's own limit"
    );
    let nesting = Err(ScxmlError::LimitExceeded {
        what: Limit::ActionNesting,
        limit: MAX_ACTION_DEPTH,
        actual: MAX_ACTION_DEPTH + 1,
    });
    assert_eq!(ResolvedChart::from_json(&past), nesting);
    assert_eq!(ResolvedChart::from_json_unchecked(&past), nesting);

    // The unchecked reader reads the version and the fingerprint without
    // acting on them, and refuses the format and the layout.
    assert_eq!(ResolvedChart::from_json_unchecked(&version), Ok(ir.clone()));
    let wrong = edited(&|d| d["fingerprint"] = json!("0".repeat(64)));
    assert_eq!(ResolvedChart::from_json_unchecked(&wrong), Ok(ir.clone()));
    assert!(matches!(
        ResolvedChart::from_json(&wrong),
        Err(ScxmlError::Ir(IrError::FingerprintMismatch { .. }))
    ));
    assert_eq!(
        ResolvedChart::from_json_unchecked(&format),
        Err(ScxmlError::Ir(IrError::UnknownFormat { found: "x".into() }))
    );
    assert_eq!(
        ResolvedChart::from_json_unchecked(&layout),
        Err(ScxmlError::Ir(IrError::UnknownLayout { found: 2 }))
    );

    // The nesting of the text: the deepest document of the layout reads, and
    // one level deeper is refused by name, before the text is read.
    let deepest = deepest_ir();
    let deepest_doc = deepest.to_json_string().unwrap();
    let bound = json_nesting(&deepest.to_json().unwrap());
    assert_eq!(ResolvedChart::from_json(&deepest_doc), Ok(deepest.clone()));
    assert_eq!(
        ResolvedChart::from_json_unchecked(&deepest_doc),
        Ok(deepest)
    );
    assert_eq!(deepest_doc.matches("\"deepest\"").count(), 1);
    let deeper = deepest_doc.replace("\"deepest\"", "[\"deepest\"]");
    let too_deep = Err(ScxmlError::LimitExceeded {
        what: Limit::JsonNesting,
        limit: bound,
        actual: bound + 1,
    });
    assert_eq!(ResolvedChart::from_json(&deeper), too_deep);
    assert_eq!(ResolvedChart::from_json_unchecked(&deeper), too_deep);
    assert_eq!(ResolvedChart::from_json(&"[".repeat(bound + 1)), too_deep);
    assert!(is_json(ResolvedChart::from_json(&"[".repeat(bound))));
    // A million open brackets, on a 256 KiB stack: the scan keeps no stack.
    let hostile = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || ResolvedChart::from_json_unchecked(&"[".repeat(1_000_000)))
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(hostile, too_deep);
}

#[cfg(all(feature = "json", feature = "xml"))]
#[test]
fn every_example_round_trips_through_the_envelope() {
    use scxml::{FINGERPRINT_VERSION, IR_LAYOUT, RESOLVED_CHART_SCHEMA, ResolvedChart};

    let schema: serde_json::Value = serde_json::from_str(RESOLVED_CHART_SCHEMA).unwrap();
    let mut charts = examples::all_resolved();
    assert!(charts.len() >= 6, "population: the examples");
    assert!(charts.iter().any(|(name, _)| name == "history_modes"));
    charts.push(("every form".into(), every_form_ir()));
    charts.push(("the action bound through else_ifs".into(), deepest_ir()));
    for (name, ir) in charts {
        let text = ir.to_json_string().unwrap();
        assert_eq!(ResolvedChart::from_json(&text), Ok(ir.clone()), "{name}");
        let doc = ir.to_json().unwrap();
        assert_eq!(doc["format"], "scxml-ir", "{name}");
        assert_eq!(doc["layout"], IR_LAYOUT, "{name}");
        assert_eq!(doc["fingerprint_version"], FINGERPRINT_VERSION, "{name}");
        assert_eq!(doc["fingerprint"], ir.fingerprint().to_hex(), "{name}");
        assert_eq!(doc["chart"], serde_json::to_value(&ir).unwrap(), "{name}");
        assert_eq!(
            json_schema::errors(&schema, &doc),
            Vec::<String>::new(),
            "{name}"
        );
    }
}

#[cfg(all(feature = "json", feature = "validate"))]
#[test]
fn every_generated_chart_round_trips_through_the_envelope() {
    use proptest::prelude::*;
    use proptest::test_runner::{Config, TestRunner};
    use scxml::ResolvedChart;
    use std::sync::atomic::{AtomicUsize, Ordering};

    let schema: serde_json::Value = serde_json::from_str(scxml::RESOLVED_CHART_SCHEMA).unwrap();
    let resolved = AtomicUsize::new(0);
    let mut runner = TestRunner::new(Config {
        max_global_rejects: 10_000,
        ..Config::default()
    });
    runner
        .run(&chart_gen::arb_chart(), |chart| {
            if let Ok(ir) = scxml::resolve(&chart) {
                resolved.fetch_add(1, Ordering::Relaxed);
                prop_assert_eq!(ir.check(), Ok(()));
                let doc = ir.to_json().unwrap();
                prop_assert_eq!(&doc["fingerprint"], &ir.fingerprint().to_hex());
                prop_assert_eq!(json_schema::errors(&schema, &doc), Vec::<String>::new());
                let text = ir.to_json_string().unwrap();
                prop_assert_eq!(ResolvedChart::from_json(&text), Ok(ir));
            }
            Ok(())
        })
        .unwrap();
    assert!(resolved.into_inner() > 0, "population: some charts resolve");
}

#[cfg(feature = "json")]
#[test]
fn schema_and_reader_agree_at_the_boundaries() {
    use scxml::{RESOLVED_CHART_SCHEMA, ResolvedChart, ScxmlError};
    use serde_json::{Value, json};

    let schema: Value = serde_json::from_str(RESOLVED_CHART_SCHEMA).unwrap();
    let good = envelope_chart().to_json().unwrap();
    assert!(!good["chart"]["transitions"][0]["quorum"].is_null());
    assert!(!good["chart"]["transitions"][0]["delay"].is_null());
    // A depth, a quorum, a state id (a transition's source) and a delay's
    // nanoseconds, each by its JSON pointer, with the greatest value the
    // layout allows and the next.
    let cases = [
        ("/chart/states/1/depth", 4_294_967_295u64, 4_294_967_296u64),
        ("/chart/transitions/0/quorum", 4_294_967_295, 4_294_967_296),
        ("/chart/transitions/0/source", 4_294_967_295, 4_294_967_296),
        (
            "/chart/transitions/0/delay/nanos",
            999_999_999,
            1_000_000_000,
        ),
    ];
    for (what, inside, outside) in cases {
        for (value, accepted) in [(inside, true), (outside, false)] {
            let mut doc = good.clone();
            *doc.pointer_mut(what).unwrap() = json!(value);
            let errors = json_schema::errors(&schema, &doc);
            let read = ResolvedChart::from_json_unchecked(&doc.to_string());
            assert_eq!(
                errors.is_empty(),
                accepted,
                "the schema on {what} {value}: {errors:?}"
            );
            assert_eq!(
                read.is_ok(),
                accepted,
                "the reader on {what} {value}: {read:?}"
            );
            if !accepted {
                assert!(matches!(read, Err(ScxmlError::Json(_))), "{what} {value}");
            }
        }
    }
}

#[cfg(feature = "xstate")]
#[test]
fn xstate_value_is_a_json_value() {
    use scxml::{State, Statechart, Transition};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    let chart = Statechart::new("a", vec![a, State::final_state("b")]);
    let value: scxml::Result<serde_json::Value> = scxml::xstate::to_xstate_value(&chart);
    let value = value.unwrap();
    assert_eq!(value["initial"], "a");
    assert_eq!(value["states"]["b"]["type"], "final");
}

#[cfg(feature = "xstate")]
#[test]
fn to_xstate_returns_the_crate_result() {
    use scxml::{ScxmlError, State, Statechart, Transition};

    let chart = |quorum: Option<u32>| {
        let mut go = Transition::new("go", "b");
        go.quorum = quorum;
        let mut a = State::atomic("a");
        a.transitions.push(go);
        Statechart::new("a", vec![a, State::final_state("b")])
    };
    let written: scxml::Result<String> = scxml::to_xstate(&chart(None));
    assert!(written.is_ok_and(|text| text.contains("\"#b\"")));
    let refused: scxml::Result<String> = scxml::xstate::to_xstate(&chart(Some(2)));
    assert!(
        matches!(
            &refused,
            Err(ScxmlError::XStateMismatch {
                gap: scxml::XStateGap::Quorum,
                ..
            })
        ),
        "{refused:?}"
    );
}

#[cfg(feature = "json")]
#[test]
fn a_chart_script_and_done_data_round_trip_through_json() {
    use scxml::{
        Action, ActionKind, Content, DoneData, Param, ParamValue, State, Statechart, Transition,
        parse_json,
    };

    let mut a = State::atomic("a");
    let mut go = Transition::new("go", "b");
    go.actions = vec![
        Action {
            kind: ActionKind::Assign {
                location: "x".into(),
                value: Content::Expr("1".into()),
            },
        },
        Action {
            kind: ActionKind::Assign {
                location: "y".into(),
                value: Content::Inline("<v/>".into()),
            },
        },
    ];
    a.transitions.push(go);
    a.transitions.push(Transition::new("stop", "c"));
    let mut b = State::final_state("b");
    b.donedata = DoneData::Params(vec![Param {
        name: "n".into(),
        value: ParamValue::Expr("1".into()),
    }]);
    let mut c = State::final_state("c");
    c.donedata = DoneData::Content(Content::Inline("done".into()));
    let mut chart = Statechart::new("a", vec![a, b, c]);
    chart.script = Some("var x = 0;".into());
    chart.datamodel_language = Some("ecmascript".into());

    let json = serde_json::to_string(&chart).unwrap();
    assert_eq!(parse_json(&json).unwrap(), chart);
    assert!(json.contains(r#""value":{"expr":"1"}"#), "{json}");
    assert!(json.contains(r#""donedata":{"params":["#), "{json}");
    assert!(
        json.contains(r#""datamodel_language":"ecmascript""#),
        "{json}"
    );
    // The default is no done data.
    assert_eq!(State::final_state("f").donedata, DoneData::default());
    assert_eq!(DoneData::default(), DoneData::Params(Vec::new()));
}

#[test]
fn the_chart_script_and_done_data_reach_the_ir() {
    use scxml::{ActionKind, Content, DoneData, State, Statechart, Transition, resolve};

    let chart = || {
        let mut a = State::atomic("a");
        a.transitions.push(Transition::new("go", "b"));
        Statechart::new("a", vec![a, State::final_state("b")])
    };
    let mut full = chart();
    full.script = Some("var x = 0;".into());
    full.datamodel_language = Some("ecmascript".into());
    full.states[1].donedata = DoneData::Content(Content::Expr("x".into()));
    let ir = resolve(&full).unwrap();
    let script = ir.script_id.and_then(|id| ir.action(id)).map(|a| &a.kind);
    assert_eq!(
        script,
        Some(&ActionKind::Script {
            content: "var x = 0;".into()
        })
    );
    assert_eq!(ir.datamodel_language.as_deref(), Some("ecmascript"));
    assert_eq!(
        ir.states[1].donedata,
        DoneData::Content(Content::Expr("x".into()))
    );

    let plain = resolve(&chart()).unwrap();
    assert_eq!(plain.script_id, None);
    assert_eq!(plain.datamodel_language, None);
    assert_eq!(plain.states[1].donedata, DoneData::default());

    // Charts that differ only in done data, only in the data model language
    // or only in the script fingerprint apart.
    let base = plain.fingerprint();
    let mut done = chart();
    done.states[1].donedata = DoneData::Content(Content::Expr("x".into()));
    let mut language = chart();
    language.datamodel_language = Some("ecmascript".into());
    let mut script = chart();
    script.script = Some("x".into());
    for other in [done, language, script] {
        assert_ne!(resolve(&other).unwrap().fingerprint(), base);
    }
}

#[cfg(feature = "xstate")]
#[test]
fn the_exporter_refuses_the_script_the_language_done_data_and_assign_content() {
    use scxml::{Action, ActionKind, Content, DoneData, State, Statechart, Transition};

    let chart = |assign: Content| {
        let mut a = State::atomic("a");
        a.transitions
            .push(Transition::new("go", "b").with_action(Action {
                kind: ActionKind::Assign {
                    location: "x".into(),
                    value: assign,
                },
            }));
        Statechart::new("a", vec![a, State::final_state("b")])
    };
    let expr = || chart(Content::Expr("1".into()));
    assert!(scxml::to_xstate(&expr()).is_ok());
    let mut script = expr();
    script.script = Some("x".into());
    let mut language = expr();
    language.datamodel_language = Some("ecmascript".into());
    let mut done = expr();
    done.states[1].donedata = DoneData::Content(Content::Expr("x".into()));
    let inline = chart(Content::Inline("1".into()));
    for (chart, gap) in [
        (script, scxml::XStateGap::ChartScript),
        (language, scxml::XStateGap::DatamodelLanguage),
        (done, scxml::XStateGap::DoneData { state: "b".into() }),
    ] {
        let err = scxml::to_xstate(&chart).unwrap_err();
        assert!(
            matches!(&err, scxml::ScxmlError::XStateMismatch { gap: g, .. } if *g == gap),
            "{err:?}"
        );
    }
    // The inline content of an assign is carried.
    let text = scxml::to_xstate(&inline).unwrap();
    assert_eq!(scxml::xstate::parse_xstate(&text).unwrap(), inline);
}

#[cfg(feature = "xstate")]
#[test]
fn an_imported_fractional_delay_resolves_exactly() {
    use scxml::{IsoDuration, IsoDurationParts, parse_xstate, resolve};

    let chart = parse_xstate(
        r#"{"id":"m","initial":"w","states":{"w":{"after":{"1500":"x"}},"x":{"type":"final"}}}"#,
    )
    .unwrap();
    let w = chart.find_state("w").unwrap();
    assert_eq!(w.transitions[0].delay.as_deref(), Some("PT1.500S"));
    let ir = resolve(&chart).unwrap();
    let delays: Vec<IsoDuration> = ir.transitions.iter().filter_map(|t| t.delay).collect();
    let exact = IsoDuration::try_from(IsoDurationParts {
        seconds: 1,
        nanos: 500_000_000,
        ..IsoDurationParts::default()
    })
    .unwrap();
    assert_eq!(delays, [exact]);
    assert_eq!(exact.to_string(), "PT1.5S");
}

#[cfg(feature = "validate")]
#[test]
fn every_generated_delay_parses() {
    for delay in chart_gen::DELAYS {
        assert!(scxml::IsoDuration::parse(delay).is_ok(), "{delay}");
    }
}

#[cfg(feature = "xml")]
#[test]
fn the_catalogue_holds_concrete_names() {
    let chart = scxml::parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a">
            <state id="a">
                <transition event="stop other.event" target="b"/>
                <transition event="*" target="b"/>
                <transition event="error.*" target="b"/>
                <transition event="error" target="b"/>
            </state>
            <final id="b"/>
        </scxml>"#,
    )
    .unwrap();
    let ir = scxml::resolve(&chart).unwrap();
    assert_eq!(ir.events, ["error", "other.event", "stop"]);
}

#[test]
fn reordered_event_tokens_resolve_alike() {
    use scxml::{State, Statechart, Transition, resolve};

    let chart = |event: &str| {
        let mut a = State::atomic("a");
        a.transitions.push(Transition::new(event, "b"));
        Statechart::new("a", vec![a, State::final_state("b")])
    };
    for (one, other) in [("b a", "a b"), ("a a.b", "a")] {
        let x = resolve(&chart(one)).unwrap();
        let y = resolve(&chart(other)).unwrap();
        assert_eq!(x, y, "{one:?} against {other:?}");
        assert_eq!(
            x.fingerprint(),
            y.fingerprint(),
            "{one:?} against {other:?}"
        );
    }
}

/// The factor of `Depth::CEILING` at which the ceiling is measured: the
/// variable `SCXML_CEILING_FACTOR`, 4 when it is unset. A factor below 4, the
/// margin the ceiling keeps, fails the test.
fn ceiling_factor() -> usize {
    let factor = std::env::var("SCXML_CEILING_FACTOR").map_or(4, |text| {
        text.parse()
            .expect("SCXML_CEILING_FACTOR is a whole number")
    });
    assert!(factor >= 4, "SCXML_CEILING_FACTOR is {factor}, below 4");
    factor
}

/// `MAX_ACTION_DEPTH` levels of `<if>`, each holding the next in an
/// `<elseif>` branch (the path with the most frames per level), around a
/// raise of `leaf`.
fn else_if_tree(leaf: &str) -> scxml::Action {
    use scxml::{Action, ActionKind, ElseIf};

    let mut action = Action::raise(leaf);
    for _ in 0..scxml::MAX_ACTION_DEPTH {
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
}

/// States `s0` to `s{levels}`, each the child of the one before. The deepest
/// holds an else-if tree in its entry actions, and so does the state at
/// `DEFAULT_MAX_DEPTH`, around a raise of `shallow_leaf`. Built from the
/// deepest state out.
fn ceiling_chart(levels: usize, shallow_leaf: &str) -> scxml::Statechart {
    use scxml::{State, Statechart};

    let mut state = State::atomic(format!("s{levels}"));
    state.on_entry.push(else_if_tree("deepest"));
    for depth in (0..levels).rev() {
        let child = state.id.clone();
        let mut parent = State::compound(format!("s{depth}"), child, vec![state]);
        if depth == scxml::DEFAULT_MAX_DEPTH {
            parent.on_entry.push(else_if_tree(shallow_leaf));
        }
        state = parent;
    }
    Statechart::new("s0", vec![state])
}

#[test]
fn the_ceiling_is_safe_for_the_remaining_recursion() {
    use std::hash::{Hash, Hasher};

    use scxml::{Depth, MAX_ACTION_DEPTH};

    const STACK: usize = 2 * 1024 * 1024;
    let factor = ceiling_factor();

    // `resolve_with` recurses once per level of states in its default entry,
    // and its limit holds it at the ceiling, so it is measured at the ceiling
    // on the stack divided by the factor: a fixed cost counts against the
    // smaller stack as many times over, so the margin is the same or more.
    let resolved = std::thread::Builder::new()
        .name("ceiling-resolve".into())
        .stack_size(STACK / factor)
        .spawn(|| {
            let limits = scxml::ResolveLimits::default()
                .with_max_depth(Depth::new(Depth::CEILING).expect("the ceiling"));
            scxml::resolve_with(&ceiling_chart(Depth::CEILING, "shallow"), &limits)
                .map(|ir| ir.states.len())
        })
        .expect("a thread")
        .join();
    assert!(
        matches!(resolved, Ok(Ok(states)) if states == Depth::CEILING + 1),
        "resolve_with at the ceiling on {} KiB: {resolved:?}",
        STACK / factor / 1024
    );

    let levels = factor * Depth::CEILING;
    let measured = std::thread::Builder::new()
        .name("ceiling-derived".into())
        .stack_size(STACK)
        .spawn(move || {
            let chart = ceiling_chart(levels, "shallow");
            let copy = chart.clone();
            assert!(copy == chart, "the clone equals the chart");
            assert!(format!("{chart:?}").contains("deepest"));
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            chart.hash(&mut hasher);
            let _ = hasher.finish();
            let json = serde_json::to_string(&chart).expect("the chart serialises");
            assert!(json.contains("deepest"), "the text holds the deepest state");
            // The derived `Deserialize` is bounded by its reader, not by the
            // ceiling: serde_json refuses the 128th level of nesting, about
            // 63 levels of states, before the read goes deeper.
            let read = serde_json::from_str::<scxml::Statechart>(&json)
                .expect_err("serde_json's recursion limit refuses the text");
            assert!(
                read.to_string().starts_with("recursion limit exceeded"),
                "{read}"
            );

            // `diff` and `stats` visit every level: the two charts differ
            // only in the shallower action tree, and the count holds both.
            assert!(scxml::diff::diff(&chart, &copy).is_empty());
            let changed = ceiling_chart(levels, "changed");
            assert_eq!(scxml::diff::diff(&chart, &changed).len(), 1);
            assert_eq!(
                scxml::stats(&chart).total_actions,
                2 * (MAX_ACTION_DEPTH + 1)
            );
        })
        .expect("a thread")
        .join();
    assert!(measured.is_ok(), "a measurement failed on a 2 MiB stack");
}

#[test]
fn a_duration_with_nanos_of_a_second_or_more_cannot_be_built() {
    use scxml::{IsoDuration, IsoDurationParts};

    // The one constructor refuses a fraction of a second of 1,000,000,000
    // nanoseconds or more, and the parser reads no more than nine digits.
    let parts = |nanos| IsoDurationParts {
        seconds: 1,
        nanos,
        ..IsoDurationParts::default()
    };
    let most = IsoDuration::try_from(parts(999_999_999)).expect("in range");
    assert_eq!((most.seconds(), most.nanos()), (1, 999_999_999));
    assert_eq!(IsoDuration::parse("PT1.999999999S"), Ok(most));
    for nanos in [1_000_000_000, u32::MAX] {
        let refused = IsoDuration::try_from(parts(nanos)).expect_err("out of range");
        assert!(
            refused.to_string().contains("1,000,000,000 or more"),
            "{refused}"
        );
    }
    assert!(IsoDuration::parse("PT1.9999999999S").is_err());

    // serde reads a duration through its constructor, which refuses a
    // fraction of a second of 1,000,000,000 nanoseconds or more.
    let text = |nanos: u64| {
        format!(
            r#"{{"years":0,"months":0,"weeks":0,"days":0,"hours":0,"minutes":0,"seconds":1,"nanos":{nanos}}}"#
        )
    };
    let most = serde_json::from_str::<IsoDuration>(&text(999_999_999)).map(|d| d.to_string());
    assert_eq!(most.ok().as_deref(), Some("PT1.999999999S"));
    for nanos in [1_000_000_000, u64::from(u32::MAX)] {
        let refused = serde_json::from_str::<IsoDuration>(&text(nanos))
            .map(|d| d.to_string())
            .expect_err("serde refuses the duration");
        assert!(
            refused.to_string().contains("1,000,000,000 or more"),
            "{refused}"
        );
    }
    // serde's form is the duration's own: its errors name `IsoDuration`, and
    // the parts struct, the constructor's argument, has no serde form.
    let wrong = serde_json::from_str::<IsoDuration>("1").expect_err("not an object");
    assert!(
        wrong
            .to_string()
            .ends_with("expected struct IsoDuration at line 1 column 1"),
        "{wrong}"
    );

    // The IR's JSON readers refuse it as `Json`, by the constructor's reason.
    #[cfg(feature = "json")]
    {
        use scxml::{ResolvedChart, ScxmlError, State, Statechart, Transition};

        let mut a = State::atomic("a");
        let mut go = Transition::new("go", "b");
        go.delay = Some("PT1S".into());
        a.transitions.push(go);
        let ir = scxml::resolve(&Statechart::new("a", vec![a, State::final_state("b")])).unwrap();
        let mut doc = ir.to_json().unwrap();
        doc["chart"]["transitions"][0]["delay"]["nanos"] = serde_json::json!(1_000_000_000);
        let doc = doc.to_string();
        for read in [
            ResolvedChart::from_json(&doc),
            ResolvedChart::from_json_unchecked(&doc),
        ] {
            match read {
                Err(ScxmlError::Json(text)) => {
                    assert!(text.contains("1,000,000,000 or more"), "{text}")
                }
                other => panic!("expected a refusal as Json: {other:?}"),
            }
        }
    }
}

#[cfg(feature = "validate")]
#[test]
fn resolve_validate_and_check_refuse_a_compound_whose_only_children_are_history_states() {
    use scxml::resolve::IrError;
    use scxml::{HistoryKind, ScxmlError, State, StateKind, Statechart, Transition};

    // The neighbour SCXML admits: `c`'s initial names its history state
    // beside a child that is not one, which the history's default enters.
    // resolve, validate and check accept it.
    let mut h = State::history("h", HistoryKind::Deep);
    h.transitions.push(Transition::eventless("c1"));
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "c"));
    let admitted = Statechart::new(
        "a",
        vec![
            a,
            State::compound("c", "h", vec![h, State::final_state("c1")]),
        ],
    );
    let ir = scxml::resolve(&admitted).expect("resolve accepts the neighbour");
    assert_eq!(scxml::validate(&admitted), Ok(()), "validate");
    assert_eq!(scxml::validate_all(&admitted), Vec::new(), "validate_all");
    assert_eq!(ir.check(), Ok(()), "check");

    // `c` holds history states only, its initial naming one of them or
    // absent: its default entry has no state to rest in.
    let with_initial = |initial: Option<&str>, children: Vec<State>| {
        let mut c = State::compound("c", "", children);
        c.initial = initial.map(Into::into).into_iter().collect();
        Statechart::new("a", vec![State::atomic("a"), c])
    };
    let cases = [
        with_initial(Some("h"), vec![State::history("h", HistoryKind::Deep)]),
        with_initial(
            Some("h2"),
            vec![
                State::history("h1", HistoryKind::Shallow),
                State::history("h2", HistoryKind::Deep),
            ],
        ),
        with_initial(None, vec![State::history("h", HistoryKind::Shallow)]),
    ];
    for chart in cases {
        let refused: Result<(), ScxmlError> = Err(ScxmlError::CompoundNoInitial("c".into()));
        assert_eq!(
            scxml::resolve(&chart).map(|_| ()),
            refused,
            "resolve: {chart:?}"
        );
        assert_eq!(scxml::validate(&chart), refused, "validate: {chart:?}");
        assert!(
            scxml::validate_all(&chart).contains(&ScxmlError::CompoundNoInitial("c".into())),
            "validate_all: {chart:?}"
        );

        // The IR of the same tree: the chart with each history state made
        // atomic resolves, and the kinds put back give the table `check`
        // reads, which it refuses for `c`.
        let mut atomic = chart.clone();
        let kinds: Vec<(String, StateKind)> = atomic.states[1]
            .children
            .iter_mut()
            .map(|h| {
                let kind = h.kind;
                h.kind = StateKind::Atomic;
                (h.id.to_string(), kind)
            })
            .collect();
        let mut ir = scxml::resolve(&atomic).expect("the atomic children resolve");
        for (id, kind) in kinds {
            let at = ir.states.iter().position(|s| s.id == id.as_str()).unwrap();
            ir.states[at].kind = kind;
        }
        let c = ir.states.iter().position(|s| s.id == "c").unwrap();
        assert_eq!(
            ir.check(),
            Err(IrError::Kind {
                state: scxml::StateId::new(u32::try_from(c).unwrap()),
            }),
            "check: {chart:?}"
        );
    }
}

/// A chart whose state `a` enters the parallel state `p` of `children`, and
/// whose `p` leaves for `done`.
#[cfg(feature = "validate")]
fn entering_parallel(children: Vec<scxml::State>) -> scxml::Statechart {
    use scxml::{State, Statechart, Transition};

    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "p"));
    let mut p = State::parallel("p", children);
    p.transitions.push(Transition::new("stop", "done"));
    Statechart::new("a", vec![a, p, State::final_state("done")])
}

#[cfg(feature = "validate")]
#[test]
fn resolve_validate_and_check_refuse_a_parallel_state_whose_children_are_all_history_states() {
    use scxml::resolve::IrError;
    use scxml::{HistoryKind, ScxmlError, State, StateKind, Transition};

    // The neighbour SCXML admits: two regions beside a history state.
    // resolve, validate and check accept it.
    let mut h = State::history("h", HistoryKind::Deep);
    h.transitions.push(Transition::eventless("r1"));
    let admitted = entering_parallel(vec![State::atomic("r1"), State::atomic("r2"), h]);
    let ir = scxml::resolve(&admitted).expect("resolve accepts the neighbour");
    assert_eq!(scxml::validate(&admitted), Ok(()), "validate");
    assert_eq!(scxml::validate_all(&admitted), Vec::new(), "validate_all");
    assert_eq!(ir.check(), Ok(()), "check");

    // `p` holds history states only: it has no region for its entry to
    // rest in.
    let chart = entering_parallel(vec![
        State::history("h1", HistoryKind::Shallow),
        State::history("h2", HistoryKind::Deep),
    ]);
    let refused: Result<(), ScxmlError> = Err(ScxmlError::ParallelWithoutRegion("p".into()));
    assert_eq!(
        (
            scxml::resolve(&chart).map(|_| ()),
            scxml::validate(&chart),
            scxml::validate_all(&chart).contains(&ScxmlError::ParallelWithoutRegion("p".into())),
        ),
        (refused.clone(), refused, true),
        "resolve, validate and validate_all"
    );

    // The IR of the same tree: the chart with each history state made
    // atomic resolves, and the kinds put back give the table `check` reads,
    // which it refuses for `p`.
    let mut atomic = chart.clone();
    let kinds: Vec<(String, StateKind)> = atomic.states[1]
        .children
        .iter_mut()
        .map(|h| {
            let kind = h.kind;
            h.kind = StateKind::Atomic;
            (h.id.to_string(), kind)
        })
        .collect();
    let mut ir = scxml::resolve(&atomic).expect("the atomic children resolve");
    for (id, kind) in kinds {
        let at = ir.states.iter().position(|s| s.id == id.as_str()).unwrap();
        ir.states[at].kind = kind;
    }
    let p = ir.states.iter().position(|s| s.id == "p").unwrap();
    assert_eq!(
        ir.check(),
        Err(IrError::Kind {
            state: scxml::StateId::new(u32::try_from(p).unwrap()),
        }),
        "check"
    );
}

#[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
#[test]
fn a_parallel_state_of_one_region_is_accepted_with_or_without_a_history_state() {
    use scxml::sanitize::{InputLimits, check};
    use scxml::{HistoryKind, State, Transition};

    // A region of a parallel state is a child that is not a history state,
    // and a parallel state needs one. resolve, the check of its IR,
    // validate, validate_all and sanitize::check accept one region alone,
    // and beside a history state written after it or before it.
    let limits = InputLimits::default();
    let history = || {
        let mut h = State::history("h", HistoryKind::Deep);
        h.transitions.push(Transition::eventless("r1"));
        h
    };
    let shapes = [
        vec![State::atomic("r1")],
        vec![State::atomic("r1"), history()],
        vec![history(), State::atomic("r1")],
    ];
    for children in shapes {
        let chart = entering_parallel(children);
        let ir = scxml::resolve(&chart).unwrap_or_else(|e| panic!("{e}: {chart:?}"));
        assert_eq!(
            (
                ir.check(),
                scxml::validate(&chart),
                scxml::validate_all(&chart),
                check(&chart, &limits),
            ),
            (Ok(()), Ok(()), Vec::new(), Ok(())),
            "{chart:?}"
        );
        // The IR's JSON form reads back to the same IR and fingerprint.
        #[cfg(feature = "json")]
        {
            let back = scxml::ResolvedChart::from_json(&ir.to_json_string().unwrap())
                .unwrap_or_else(|e| panic!("{e}: {chart:?}"));
            assert_eq!(back.fingerprint(), ir.fingerprint(), "{chart:?}");
            assert_eq!(back, ir, "{chart:?}");
        }
    }
}

#[test]
fn internal_events_hold_raised_names_and_done_events() {
    use scxml::{Action, ActionKind, State, Statechart, Transition, ValueOrExpr, resolve};

    let mut later = Action::send_to("later", "#_internal");
    if let ActionKind::Send { delay, .. } = &mut later.kind {
        *delay = Some(ValueOrExpr::Value("PT1S".into()));
    }
    let mut start = State::atomic("start");
    start.on_entry = vec![
        Action::raise("go"),
        Action::send_to("ping", "#_internal"),
        Action::send_to("out", "#_parent"),
        later,
        // A raise nested in an `<if>` is not listed.
        Action {
            kind: ActionKind::If {
                cond: "c".into(),
                actions: vec![Action::raise("hidden")],
                else_ifs: Vec::new(),
                else_actions: None,
            },
        },
    ];
    start.transitions.push(Transition::new("go", "c"));
    // `c` completes through its final child; `p` when both of its regions
    // do; `q`, whose regions are atomic, never.
    let c = State::compound(
        "c",
        "c1",
        vec![State::atomic("c1"), State::final_state("c2")],
    );
    let region = |id: &str| {
        State::compound(
            id,
            format!("{id}a"),
            vec![
                State::atomic(format!("{id}a")),
                State::final_state(format!("{id}f")),
            ],
        )
    };
    let p = State::parallel("p", vec![region("r1"), region("r2")]);
    let q = State::parallel("q", vec![State::atomic("qa"), State::atomic("qb")]);
    let ir = resolve(&Statechart::new("start", vec![start, c, p, q])).unwrap();
    assert_eq!(
        ir.internal_events,
        [
            "done.state.c",
            "done.state.p",
            "done.state.r1",
            "done.state.r2",
            "go",
            "later",
            "ping"
        ]
    );
}

#[test]
fn resolving_under_two_limits_at_once_gives_independent_answers() {
    use scxml::{Depth, ResolveLimits, ScxmlError, State, Statechart, resolve, resolve_with};
    use std::sync::{Arc, Barrier};

    // A chain ten levels deep: `s0` holds `s1`, and so on down to `s9`.
    let chart = {
        let mut state = State::atomic("s9");
        for i in (0..9).rev() {
            let child = state.id.clone();
            state = State::compound(format!("s{i}"), child, vec![state]);
        }
        Arc::new(Statechart::new("s0", vec![state]))
    };
    let expected = resolve(&chart).unwrap().fingerprint();
    let shallow = ResolveLimits::default().with_max_depth(Depth::new(3).unwrap());
    // Both threads resolve the chart a hundred times, in step.
    let barrier = Arc::new(Barrier::new(2));
    let run = |limits: ResolveLimits| {
        let (chart, barrier) = (Arc::clone(&chart), Arc::clone(&barrier));
        std::thread::spawn(move || {
            (0..100)
                .map(|_| {
                    barrier.wait();
                    resolve_with(&chart, &limits).map(|ir| ir.fingerprint())
                })
                .collect::<Vec<_>>()
        })
    };
    let refused = run(shallow);
    let accepted = run(ResolveLimits::default());
    let (refused, accepted) = (refused.join().unwrap(), accepted.join().unwrap());
    assert_eq!((refused.len(), accepted.len()), (100, 100));
    for answer in refused {
        assert_eq!(
            answer,
            Err(ScxmlError::DepthLimitExceeded {
                state: "s4".into(),
                limit: 3,
            })
        );
    }
    for answer in accepted {
        assert_eq!(answer, Ok(expected));
    }
}

/// The chart of `histories` history children and `regions` regions, each
/// holding an atomic state, under the parallel state `p`, which the chart
/// enters through `h0` by an eventless transition from `s`. The first
/// `written` history states, `h0` first, each write a transition to every
/// region; the others write none. No region holds a final state, so that
/// the first configuration raises no done event.
#[cfg(all(feature = "interpret", feature = "xml"))]
fn parallel_history_chart(histories: usize, regions: usize, written: usize) -> String {
    let all: Vec<String> = (0..regions).map(|i| format!("r{i}")).collect();
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s"><state id="s"><transition target="h0"/></state><parallel id="p">"#,
    );
    for i in 0..histories {
        if i < written {
            xml.push_str(&format!(
                r#"<history id="h{i}"><transition target="{}"/></history>"#,
                all.join(" ")
            ));
        } else {
            xml.push_str(&format!(r#"<history id="h{i}"/>"#));
        }
    }
    for i in 0..regions {
        xml.push_str(&format!(r#"<state id="r{i}"><state id="c{i}"/></state>"#));
    }
    xml.push_str("</parallel></scxml>");
    xml
}

#[cfg(all(feature = "interpret", feature = "xml"))]
fn lower_history_chart(xml: &str) -> scxml::ResolvedChart {
    scxml::resolve(&scxml::parse_xml(xml).expect("the chart parses")).expect("the chart resolves")
}

/// The states the interpreter's first configuration of `ir` holds.
#[cfg(all(feature = "interpret", feature = "xml"))]
fn first_configuration(ir: &scxml::ResolvedChart) -> Vec<String> {
    use scxml::interpret::{Env, guards_by_text, initial};

    let guards = guards_by_text(|_: &str| true, |_: u32| true);
    let first = initial(ir, &Env::new(&guards)).expect("the chart settles");
    first
        .configuration
        .active
        .iter()
        .map(|s| s.to_string())
        .collect()
}

/// `p`, then each of the first `regions` regions with its atomic state.
#[cfg(all(feature = "interpret", feature = "xml"))]
fn every_region(regions: usize) -> Vec<String> {
    let mut states = vec!["p".to_string()];
    for i in 0..regions {
        states.push(format!("r{i}"));
        states.push(format!("c{i}"));
    }
    states.sort();
    states
}

#[cfg(all(feature = "interpret", feature = "xml"))]
#[test]
fn the_interpreter_enters_every_region_through_the_parents_default() {
    // 3,000 history children beside 2,000 regions, the parent's default
    // shared by every history child.
    let bare = first_configuration(&lower_history_chart(&parallel_history_chart(
        3_000, 2_000, 0,
    )));
    let mut sorted = bare.clone();
    sorted.sort();
    assert_eq!(sorted, every_region(2_000));
    // The same first configuration as from the same chart whose `h0`, the
    // history state the chart enters, writes its default to every region.
    let written = first_configuration(&lower_history_chart(&parallel_history_chart(
        3_000, 2_000, 1,
    )));
    assert_eq!(bare, written);
    // And as from a chart whose every history state writes it.
    let bare = first_configuration(&lower_history_chart(&parallel_history_chart(3, 4, 0)));
    let written = first_configuration(&lower_history_chart(&parallel_history_chart(3, 4, 3)));
    assert_eq!(bare, written);
    let mut sorted = bare.clone();
    sorted.sort();
    assert_eq!(sorted, every_region(4));
}

#[cfg(all(feature = "codegen", feature = "interpret", feature = "xml"))]
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_code_enters_every_region_through_the_parents_default() {
    use codegen_harness::{BARE_HISTORY, charts, run_generated};
    use scxml::resolve::HistoryDefaultTargets;

    const TEST: &str = "the_generated_code_enters_every_region_through_the_parents_default";
    // 3,000 history children beside 2,000 regions, against the same chart
    // whose `h0`, the history state the chart enters, writes its default to
    // every region, and a small chart whose every history state writes it.
    let pairs = [
        ("bare", (3_000, 2_000, 0), "written", (3_000, 2_000, 1)),
        ("small_bare", (3, 4, 0), "small_written", (3, 4, 3)),
    ];
    for (bare_name, (h, r, w), written_name, (wh, wr, ww)) in pairs {
        let bare = lower_history_chart(&parallel_history_chart(h, r, w));
        let written = lower_history_chart(&parallel_history_chart(wh, wr, ww));
        let from_bare = run_generated(TEST, bare_name, &bare, "RUN 0\n");
        let from_written = run_generated(TEST, written_name, &written, "RUN 0\n");
        assert_eq!(from_bare, from_written, "{bare_name}");
        // Both engines take the same first configuration.
        let mut active = first_configuration(&bare);
        let expected = format!("OK active={} history= actions=", active.join(","));
        assert_eq!(from_bare, [expected], "{bare_name}");
        assert_eq!(active, first_configuration(&written), "{written_name}");
        active.sort();
        assert_eq!(active, every_region(r), "{bare_name}");
    }
    // The harness's charts hold the default of a compound parent that no
    // history state writes, which the differential against the interpreter
    // drives.
    let (_, bare_history) = charts()
        .into_iter()
        .find(|(name, _)| name == "bare_history")
        .expect("the harness holds the chart");
    assert!(BARE_HISTORY.contains(r#"<history id="h"/>"#));
    let parents_default = bare_history
        .states
        .iter()
        .filter_map(|s| s.history_default.as_ref())
        .filter(|d| d.targets == HistoryDefaultTargets::ParentsDefault)
        .count();
    assert_eq!(parents_default, 2);
}

/// The atomic state `s`, whose transition on `go` enters `p`, beside the
/// compound state `p`, whose initial names `h0`, the first of its
/// `histories` history children, beside the parallel state `a` of `regions`
/// regions, each holding an atomic state. With `written`, `h0` writes its
/// default, a transition to `a`; the others write none. No region holds a
/// final state, so that the entry of `p` raises no done event. The engines
/// take the default of `h0` when a transition enters `p`.
#[cfg(all(feature = "interpret", feature = "xml"))]
fn compound_history_chart(histories: usize, regions: usize, written: bool) -> String {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s"><state id="s"><transition event="go" target="p"/></state><state id="p" initial="h0">"#,
    );
    for i in 0..histories {
        if i == 0 && written {
            xml.push_str(r#"<history id="h0"><transition target="a"/></history>"#);
        } else {
            xml.push_str(&format!(r#"<history id="h{i}"/>"#));
        }
    }
    xml.push_str(r#"<parallel id="a">"#);
    for i in 0..regions {
        xml.push_str(&format!(r#"<state id="r{i}"><state id="c{i}"/></state>"#));
    }
    xml.push_str("</parallel></state></scxml>");
    xml
}

/// The states the interpreter's configuration of `ir` holds after its
/// first configuration takes the event `go`.
#[cfg(all(feature = "interpret", feature = "xml"))]
fn configuration_after_go(ir: &scxml::ResolvedChart) -> Vec<String> {
    use scxml::interpret::{Env, Event, guards_by_text, initial, step};

    let guards = guards_by_text(|_: &str| true, |_: u32| true);
    let env = Env::new(&guards);
    let first = initial(ir, &env).expect("the chart settles");
    let next = step(ir, &first.configuration, &Event::new("go"), &env).expect("go settles");
    next.configuration
        .active
        .iter()
        .map(|s| s.to_string())
        .collect()
}

/// `p`, `a`, then each of the first `regions` regions with its atomic
/// state, sorted.
#[cfg(all(feature = "interpret", feature = "xml"))]
fn the_substituted_child(regions: usize) -> Vec<String> {
    let mut states = vec!["p".to_string(), "a".to_string()];
    for i in 0..regions {
        states.push(format!("r{i}"));
        states.push(format!("c{i}"));
    }
    states.sort();
    states
}

#[cfg(all(feature = "interpret", feature = "xml"))]
#[test]
fn the_interpreter_enters_the_substituted_child_of_a_compound_parent() {
    use scxml::resolve::HistoryDefaultEntry;

    // 3,000 history children beside the parallel state of 2,000 regions,
    // each default referring to its default entry, entered by `go`.
    let ir = lower_history_chart(&compound_history_chart(3_000, 2_000, false));
    let bare = configuration_after_go(&ir);
    let mut sorted = bare.clone();
    sorted.sort();
    assert_eq!(sorted, the_substituted_child(2_000));
    // The same configuration as from the same IR with each reference
    // replaced by the set it names, stored: the structural tier, which the
    // interpreter runs, takes that form, and the full tier refuses it.
    let mut stored = ir.clone();
    let mut replaced = 0;
    for h in 0..stored.states.len() {
        let id = scxml::StateId::new(u32::try_from(h).unwrap());
        if stored.states[h]
            .history_default
            .as_ref()
            .is_some_and(|d| d.entry == HistoryDefaultEntry::SubstitutedChild)
        {
            let set = read_entry(&ir, id);
            if let Some(d) = stored.states[h].history_default.as_mut() {
                d.entry = HistoryDefaultEntry::Stored(set);
                replaced += 1;
            }
        }
    }
    assert_eq!(replaced, 3_000);
    assert!(stored.check().is_err(), "the stored form is not canonical");
    assert_eq!(configuration_after_go(&stored), bare);
    // The same configuration as from the same chart whose `h0`, the history
    // state `go` enters, writes its default to `a`.
    let written = configuration_after_go(&lower_history_chart(&compound_history_chart(
        3_000, 2_000, true,
    )));
    assert_eq!(bare, written);
}

#[cfg(all(feature = "codegen", feature = "interpret", feature = "xml"))]
#[test]
#[cfg_attr(coverage, ignore = "compiles generated code; not run under coverage")]
fn the_generated_code_enters_the_substituted_child_of_a_compound_parent() {
    use codegen_harness::run_generated;

    const TEST: &str = "the_generated_code_enters_the_substituted_child_of_a_compound_parent";
    let pairs = [
        (
            "bare",
            (3_000, 2_000, false),
            "written",
            (3_000, 2_000, true),
        ),
        ("small_bare", (3, 4, false), "small_written", (3, 4, true)),
    ];
    for (bare_name, (h, r, w), written_name, (wh, wr, ww)) in pairs {
        let bare = lower_history_chart(&compound_history_chart(h, r, w));
        let written = lower_history_chart(&compound_history_chart(wh, wr, ww));
        let from_bare = run_generated(TEST, bare_name, &bare, "RUN 0\ngo\n");
        let from_written = run_generated(TEST, written_name, &written, "RUN 0\ngo\n");
        assert_eq!(from_bare, from_written, "{bare_name}");
        // Both engines take the same configuration after `go`.
        let mut active = configuration_after_go(&bare);
        let expected = format!("OK active={} history= actions=", active.join(","));
        assert_eq!(
            from_bare,
            ["OK active=s history= actions=".to_string(), expected],
            "{bare_name}"
        );
        assert_eq!(active, configuration_after_go(&written), "{written_name}");
        active.sort();
        assert_eq!(active, the_substituted_child(r), "{bare_name}");
    }
}

/// The entries of the `history_default` table of the generated module
/// `source`, one for each history state whose default the module writes:
/// the positions its constant `HISTORY_DEFAULTS` lists, none when the
/// module writes no such constant.
#[cfg(all(feature = "codegen", feature = "xml"))]
fn history_default_arms(source: &str) -> usize {
    assert!(
        source.contains("fn history_default("),
        "the module writes the table"
    );
    let Some(start) = source.find("const HISTORY_DEFAULTS: &[usize] = &[") else {
        return 0;
    };
    let body = &source[start..];
    let end = body.find("];").expect("the constant ends");
    body[..end]
        .split(['[', ','])
        .skip(2)
        .filter(|item| !item.trim().is_empty())
        .count()
}

#[cfg(all(feature = "codegen", feature = "xml"))]
#[test]
fn the_generated_module_writes_a_history_default_only_where_the_chart_writes_one() {
    use scxml::codegen::{CodegenOptions, generate};
    use scxml::sanitize::{InputLimits, parse_untrusted};

    let path = format!(
        "{}/examples/history_modes.scxml",
        env!("CARGO_MANIFEST_DIR")
    );
    // The parallel state of 2,000 regions with 3,000 history children that
    // write no transition, and an example whose two history states write
    // their defaults.
    let charts = [
        ("the shared history chart", shared_history_chart(), 0),
        ("history_modes", std::fs::read_to_string(path).unwrap(), 2),
    ];
    for (name, xml, expected) in charts {
        let chart = parse_untrusted(&xml, &InputLimits::default()).expect("the chart reads");
        let writing = chart
            .iter_all_states()
            .filter(|s| matches!(s.kind, scxml::StateKind::History(_)))
            .filter(|s| !s.transitions.is_empty())
            .count();
        assert_eq!(writing, expected, "population: {name}");
        let ir = scxml::resolve(&chart).expect("the chart resolves");
        let source = generate(&ir, &CodegenOptions::default()).expect("the module generates");
        let arms = history_default_arms(&source);
        eprintln!(
            "{name}: {arms} history default arms, {} bytes of generated source",
            source.len()
        );
        assert_eq!(arms, writing, "{name}");
    }
}
