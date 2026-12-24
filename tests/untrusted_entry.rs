//! The hardened entry points for every format: `parse_json_untrusted` for
//! JSON and `check` for a chart from any source enforce the limits and the
//! rules of `parse_untrusted`.

use scxml::model::statechart::Extension;
use scxml::parse::sanitize::{InputLimits, check, check_draft, parse_json_untrusted};
use scxml::{
    Action, ActionKind, Content, DataItem, DataValue, DoneData, ElseIf, Field, Invoke, InvokeData,
    InvokeSource, Param, ParamValue, ResolveLimits, ResolvedChart, ScxmlError, SendMessage, State,
    Statechart, TextFault, Transition, ValueOrExpr, parse_json,
};

fn error_text(result: Result<Statechart, ScxmlError>) -> String {
    match result {
        Ok(_) => panic!("expected an error"),
        Err(e) => e.to_string(),
    }
}

fn untrusted(json: &str) -> Result<Statechart, ScxmlError> {
    parse_json_untrusted(json, &InputLimits::default())
}

/// A chart whose state `a` carries `transition` and moves on `go` to final `b`.
fn with_transition(transition: &str) -> String {
    format!(
        r#"{{
  "initial": ["a"],
  "states": [
    {{ "id": "a", "kind": "atomic",
       "transitions": [{transition}, {{ "event": "go", "targets": ["b"] }}] }},
    {{ "id": "b", "kind": "final" }}
  ]
}}"#
    )
}

#[test]
fn json_over_the_byte_limit_is_refused() {
    let padding = " ".repeat(2 * 1024 * 1024);
    let json =
        format!(r#"{{"initial": ["a"], "states": [{{"id": "a", "kind": "final"}}]}}{padding}"#);
    assert_eq!(
        untrusted(&json).map(|_| ()),
        Err(ScxmlError::LimitExceeded {
            what: scxml::Limit::InputBytes,
            limit: InputLimits::default().max_input_bytes(),
            actual: json.len(),
        })
    );
}

#[test]
fn json_with_too_many_states_is_refused() {
    let limits = InputLimits::default();
    let states: Vec<String> = (0..=limits.max_states())
        .map(|i| format!(r#"{{"id": "s{i}", "kind": "final"}}"#))
        .collect();
    let json = format!(r#"{{"initial": ["s0"], "states": [{}]}}"#, states.join(","));
    assert!(json.len() < limits.max_input_bytes());
    assert_eq!(
        parse_json_untrusted(&json, &limits).map(|_| ()),
        Err(ScxmlError::LimitExceeded {
            what: scxml::Limit::States,
            limit: limits.max_states(),
            actual: limits.max_states() + 1,
        })
    );
}

#[test]
fn targets_and_initial_ids_are_counted() {
    // Previously: the sanitiser counted no target and no initial id.
    let json = r#"{"initial": ["a"], "states": [
  {"id": "a", "kind": "atomic", "transitions": [{"event": "go", "targets": ["b"]}, {"event": "x", "targets": ["b"]}]},
  {"id": "b", "kind": "final"}
]}"#;
    let defaults = InputLimits::default();
    assert!(parse_json_untrusted(json, &defaults).is_ok());
    // The chart's initial id and two targets: three in all.
    assert_eq!(
        parse_json_untrusted(json, &defaults.clone().with_max_targets(2)).map(|_| ()),
        Err(ScxmlError::LimitExceeded {
            what: scxml::Limit::Targets,
            limit: 2,
            actual: 3,
        })
    );
    let chart = parse_json(json).unwrap().with_initial(vec!["a", "a"]);
    assert_eq!(
        check(&chart, &defaults.with_max_targets_per_transition(1)),
        Err(ScxmlError::LimitExceeded {
            what: scxml::Limit::TransitionTargets,
            limit: 1,
            actual: 2,
        })
    );
}

/// A legal chart: `n` history states of `p`, each with the next one as its
/// default and the last with the child `a`.
fn chain_of_history_defaults(n: usize) -> Statechart {
    let mut children: Vec<State> = (0..n)
        .map(|i| {
            let mut h = State::history(format!("h{i}"), scxml::HistoryKind::Deep);
            let next = (i + 1 < n).then(|| format!("h{}", i + 1));
            h.transitions
                .push(Transition::eventless(next.unwrap_or("a".into())));
            h
        })
        .collect();
    let row = |id: &str, event: &str, to: &str| {
        let mut s = State::atomic(id);
        s.transitions.push(Transition::new(event, to));
        s
    };
    children.push(row("a", "back", "s"));
    let p = State::compound("p", "a", children);
    Statechart::new("s", vec![row("s", "go", "h0"), p])
}

#[test]
fn a_long_chain_of_history_defaults_is_refused_at_its_limit_and_reads_past_a_raised_one() {
    let refused_at = |limit: usize| {
        Err(ScxmlError::LimitExceeded {
            what: scxml::Limit::HistorySteps,
            limit,
            actual: limit + 1,
        })
    };
    let defaults = InputLimits::default();
    let raised = defaults.clone().with_max_history_steps(usize::MAX);
    let chart = chain_of_history_defaults(1_200);
    let json = serde_json::to_string(&chart).unwrap();
    assert_eq!(
        parse_json_untrusted(&json, &defaults).map(|_| ()),
        refused_at(1_000_000)
    );
    assert_eq!(check(&chart, &defaults), refused_at(1_000_000));
    assert_eq!(check_draft(&chart, &defaults), refused_at(1_000_000));
    // Without limits the chart is legal, and a raised limit reads it.
    assert_eq!(scxml::validate(&chart), Ok(()));
    let resolved = scxml::resolve(&chart).unwrap();
    assert_eq!(resolved.check(), Ok(()));
    assert_eq!(parse_json_untrusted(&json, &raised), Ok(chart));
    // The same for the JSON of the resolved chart.
    let json = resolved.to_json_string().unwrap();
    let raised = ResolveLimits::default().with_max_history_steps(usize::MAX);
    assert_eq!(
        ResolvedChart::from_json(&json).map(|_| ()),
        refused_at(1_000_000)
    );
    assert_eq!(ResolvedChart::from_json_with(&json, &raised), Ok(resolved));

    let short = chain_of_history_defaults(20);
    let tight = defaults.clone().with_max_history_steps(100);
    assert_eq!(check(&short, &tight), refused_at(100));
    assert_eq!(check(&short, &defaults), Ok(()));
}

#[test]
fn json_nested_past_the_depth_limit_is_refused() {
    // Twenty-five levels: s0 at depth 0 holds s1, ..., s24 is a final state.
    let mut json = String::from(r#"{"id": "s24", "kind": "final"}"#);
    for i in (0..24).rev() {
        json = format!(r#"{{"id": "s{i}", "kind": "compound", "children": [{json}]}}"#);
    }
    let json = format!(r#"{{"initial": ["s0"], "states": [{json}]}}"#);
    let result = untrusted(&json);
    assert!(
        matches!(
            &result,
            Err(ScxmlError::DepthLimitExceeded { limit: 20, .. })
        ),
        "{result:?}"
    );
}

/// `on_entry` of state `a` nests `if` inside `if` `depth` deep.
fn nested_ifs(depth: usize) -> String {
    let mut action = String::from(r#"{"kind": {"type": "raise", "event": "deep"}}"#);
    for _ in 0..depth {
        action = format!(r#"{{"kind": {{"type": "if", "cond": "c", "actions": [{action}]}}}}"#);
    }
    format!(
        r#"{{"initial": ["a"], "states": [
  {{"id": "a", "kind": "atomic", "on_entry": [{action}],
    "transitions": [{{"event": "go", "targets": ["b"]}}]}},
  {{"id": "b", "kind": "final"}}
]}}"#
    )
}

#[test]
fn actions_nested_past_the_action_limit_are_refused() {
    let json = nested_ifs(33);
    let too_deep = Err(ScxmlError::LimitExceeded {
        what: scxml::Limit::ActionNesting,
        limit: 32,
        actual: 33,
    });
    assert_eq!(untrusted(&json).map(|_| ()), too_deep);
    assert_eq!(parse_json(&json).map(|_| ()), too_deep);

    // At the bound every entry reads; one level more, built in code, is
    // refused by the check.
    let mut chart = parse_json(&nested_ifs(32)).unwrap();
    assert!(untrusted(&nested_ifs(32)).is_ok());
    let inner = chart.states[0].on_entry.remove(0);
    chart.states[0].on_entry.push(Action {
        kind: ActionKind::If {
            cond: "c".into(),
            actions: vec![inner],
            else_ifs: Vec::new(),
            else_actions: None,
        },
    });
    assert_eq!(check(&chart, &InputLimits::default()), too_deep);

    assert!(untrusted(&nested_ifs(32)).is_ok());
}

#[test]
fn json_with_an_unsafe_identifier_is_refused() {
    let unsafe_id = r#"{
  "initial": ["a<b"],
  "states": [
    { "id": "a<b", "kind": "atomic", "transitions": [{ "event": "go", "targets": ["c"] }] },
    { "id": "c", "kind": "final" }
  ]
}"#;
    assert_eq!(
        untrusted(unsafe_id).map(|_| ()),
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::ChartInitial,
            state: None,
            transition: None,
            id: "a<b".into(),
            fault: TextFault::Character('<'),
        })
    );
    let err = error_text(untrusted(unsafe_id));
    assert!(err.contains("a<b"), "{err}");
}

#[test]
fn json_invalid_chart_is_refused() {
    let json = with_transition(r#"{ "event": "lost", "targets": ["nowhere"] }"#);
    assert!(matches!(
        untrusted(&json),
        Err(ScxmlError::UnknownTarget { target, .. }) if target == "nowhere"
    ));
}

#[test]
fn misspelt_quorum_key_is_refused() {
    let json = with_transition(r#"{ "event": "e", "targets": ["b"], "quorom": 2 }"#);
    let err = error_text(untrusted(&json));
    assert!(err.contains("quorom"), "{err}");

    // The trusted reading refuses it too.
    let err = error_text(parse_json(&json));
    assert!(err.contains("quorom"), "{err}");
}

#[test]
fn xml_named_keys_are_refused() {
    for (key, value) in [
        ("cond", r#""ok""#),
        ("type", r#""internal""#),
        ("target", r#""b""#),
    ] {
        let json = with_transition(&format!(
            r#"{{ "event": "e", "targets": ["b"], "{key}": {value} }}"#
        ));
        let err = error_text(untrusted(&json));
        assert!(err.contains(&format!("`{key}`")), "{key}: {err}");
    }
}

#[test]
fn unknown_key_inside_an_action_is_refused() {
    let json = r#"{"initial": ["a"], "states": [
  {"id": "a", "kind": "atomic",
    "on_entry": [{"kind": {"type": "raise", "event": "x", "evnt": "y"}}],
    "transitions": [{"event": "go", "targets": ["b"]}]},
  {"id": "b", "kind": "final"}
]}"#;
    let err = error_text(untrusted(json));
    assert!(err.contains("evnt"), "{err}");
}

/// The event attribute of the first transition of a chart whose state `a`
/// moves on it to the final state `b`, as JSON and, with the XML reader, as
/// XML.
fn with_event(event: &str) -> Vec<Result<Statechart, ScxmlError>> {
    let json = serde_json::to_string(event).expect("a string is written");
    let from_json = untrusted(&with_transition(&format!(
        r#"{{ "event": {json}, "targets": ["b"] }}"#
    )));
    #[cfg(feature = "xml")]
    let from_xml = {
        let escaped = event
            .replace('&', "&amp;")
            .replace('<', "&lt;")
            .replace('"', "&quot;");
        let xml = format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><state id="a"><transition event="{escaped}" target="b"/><transition event="go" target="b"/></state><final id="b"/></scxml>"#
        );
        Some(scxml::parse::sanitize::parse_untrusted(
            &xml,
            &InputLimits::default(),
        ))
    };
    #[cfg(not(feature = "xml"))]
    let from_xml = None;
    std::iter::once(from_json).chain(from_xml).collect()
}

#[test]
fn descriptor_tokens_are_checked_one_by_one() {
    // Previously: the attribute was one identifier, so a list and a
    // wildcard were refused for the space and the `*`.
    for event in ["a b", "error.*", "*", "a. b.*", "x:y-z_1.w", "a * b"] {
        for read in with_event(event) {
            let chart = read.unwrap_or_else(|e| panic!("{event:?}: {e}"));
            assert_eq!(chart.states[0].transitions[0].event.as_deref(), Some(event));
        }
    }
    let refused = |event: &str, fault: TextFault| {
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::TransitionEvent,
            state: Some("a".into()),
            transition: Some(0),
            id: event.into(),
            fault,
        })
    };
    for (event, fault) in [
        ("a<b", TextFault::Character('<')),
        ("a b<", TextFault::Character('<')),
        ("a*b", TextFault::NotEventDescriptor),
        ("*a", TextFault::NotEventDescriptor),
        ("a.*.b", TextFault::NotEventDescriptor),
        ("**", TextFault::NotEventDescriptor),
        ("ok a*", TextFault::NotEventDescriptor),
        ("a*b c<", TextFault::NotEventDescriptor),
    ] {
        for read in with_event(event) {
            assert_eq!(read.map(|_| ()), refused(event, fault), "{event:?}");
        }
    }
    // A guard stays one identifier.
    let json = with_transition(r#"{ "event": "e", "guard": "x > 1", "targets": ["b"] }"#);
    assert!(
        matches!(
            untrusted(&json),
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::TransitionCond,
                fault: TextFault::Character(' '),
                ..
            })
        ),
        "{:?}",
        untrusted(&json)
    );
}

#[cfg(all(feature = "xml", feature = "export"))]
#[test]
fn descriptors_the_untrusted_entry_accepts_are_written_by_every_exporter() {
    // Guards the exporters: every descriptor form the entry accepts is
    // written, and its XML reads back equal.
    for event in ["a b", "error.*", "*"] {
        for read in with_event(event) {
            let chart = read.unwrap_or_else(|e| panic!("{event:?}: {e}"));
            let _ = scxml::export::dot::to_dot(&chart);
            let _ = scxml::export::mermaid::to_mermaid(&chart);
            let xml = scxml::export::xml::to_xml(&chart).unwrap();
            assert_eq!(
                scxml::parse::sanitize::parse_untrusted(&xml, &InputLimits::default()),
                Ok(chart),
                "{event:?}"
            );
        }
    }
}

/// A chart with an extension attribute on the chart, on a state and on a
/// transition, none of which the reader interprets.
#[cfg(feature = "xml")]
const EXTENDED: &str = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" initial="a" gnomes:origin="import">
  <state id="a" gnomes:note="first stage">
    <transition event="go" target="b" gnomes:reserved="route"/>
  </state>
  <final id="b"/>
</scxml>"#;

#[cfg(feature = "xml")]
#[test]
fn an_unread_extension_attribute_is_kept_on_the_untrusted_path() {
    // Previously: UnexpectedAttribute for gnomes:origin.
    let chart = scxml::parse::sanitize::parse_untrusted(EXTENDED, &InputLimits::default())
        .unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(chart.extensions, [extension("origin", "import")]);
    assert_eq!(
        chart.states[0].extensions,
        [extension("note", "first stage")]
    );
    assert_eq!(
        chart.states[0].transitions[0].extensions,
        [extension("reserved", "route")]
    );
    // The trusted reading keeps them alike, with no warning.
    let read = scxml::parse::xml::parse_xml_with(EXTENDED, &Default::default()).unwrap();
    assert_eq!(read.chart, chart);
    assert!(read.warnings.is_empty(), "{:?}", read.warnings);
}

#[cfg(feature = "xml")]
const EXAMPLES: [&str; 5] = [
    include_str!("../examples/new_product_approval.scxml"),
    include_str!("../examples/document_lifecycle.scxml"),
    include_str!("../examples/settlement.scxml"),
    include_str!("../examples/parallel_checks.scxml"),
    include_str!("../examples/onboarding_approval.scxml"),
];

#[cfg(feature = "xml")]
#[test]
fn check_accepts_what_parse_untrusted_accepts() {
    for xml in EXAMPLES {
        let chart = scxml::parse_xml(xml).unwrap();
        assert_eq!(check(&chart, &InputLimits::default()), Ok(()));
        assert!(scxml::parse::sanitize::parse_untrusted(xml, &InputLimits::default()).is_ok());
    }
}

#[cfg(all(feature = "xml", feature = "export"))]
#[test]
fn own_json_output_is_accepted() {
    for xml in EXAMPLES {
        let chart = scxml::parse_xml(xml).unwrap();
        let json = scxml::export::json::to_json_string(&chart).unwrap();
        assert_eq!(untrusted(&json), Ok(chart));
    }
}

fn assert_bounded(text: &str) {
    assert!(!text.contains('\u{1b}'), "{text}");
    assert!(!text.contains('\u{7}'), "{text}");
    assert!(text.chars().count() < 300, "{}", text.chars().count());
}

#[test]
fn parse_json_error_text_is_bounded() {
    // Previously: serde's message quoted the unknown variant raw and whole.
    let kind = format!("\\u001b\\u0007{}", "k".repeat(10_000));
    let json = format!(r#"{{"initial": ["a"], "states": [{{"id": "a", "kind": "{kind}"}}]}}"#);
    for result in [parse_json(&json), untrusted(&json)] {
        let text = error_text(result);
        assert!(text.contains("unknown variant"), "{text}");
        assert_bounded(&text);
    }
}

#[cfg(feature = "xstate")]
#[test]
fn parse_xstate_error_text_is_bounded() {
    // Previously: the state type and serde's quoted string were shown raw and whole.
    let long = format!("\\u001b\\u0007{}", "k".repeat(10_000));
    let unknown_type =
        format!(r#"{{"id": "m", "initial": "a", "states": {{"a": {{"type": "{long}"}}}}}}"#);
    let err = scxml::parse_xstate(&unknown_type).unwrap_err();
    assert!(
        matches!(&err, scxml::ScxmlError::InvalidValue { pointer, .. } if pointer == "/states/a/type"),
        "{err:?}"
    );
    let text = err.to_string();
    assert_bounded(&text);

    let not_a_node = format!(r#"{{"id": "m", "initial": "a", "states": {{"a": "{long}"}}}}"#);
    assert_bounded(&error_text(scxml::parse_xstate(&not_a_node)));

    // From a value, serde reports no position, so the whole message is bounded.
    let value: serde_json::Value = serde_json::from_str(&not_a_node).unwrap();
    assert_bounded(&error_text(scxml::xstate::parse_xstate_value(value)));
}

#[test]
fn data_id_declared_twice_is_refused_by_the_untrusted_json_entry() {
    // The trusted reading keeps both items; check refuses them through
    // validation, which holds the rule for every format.
    let json = r#"{"initial": ["a"], "states": [{"id": "a", "kind": "final"}],
        "datamodel": {"items": [{"id": "x"}, {"id": "x", "value": {"expr": "2"}}]}}"#;
    assert_eq!(parse_json(json).unwrap().datamodel.items.len(), 2);
    assert_eq!(
        untrusted(json).map(|_| ()),
        Err(ScxmlError::DuplicateId {
            kind: scxml::IdKind::Data,
            state: None,
            transition: None,
            id: "x".into(),
        })
    );
}

// ── The fields of the identifier and text passes ──────────────────────

/// An action of `kind`.
fn act(kind: ActionKind) -> Action {
    Action { kind }
}

/// A send of the event `go` with nothing else set.
fn send() -> ActionKind {
    ActionKind::Send {
        message: SendMessage::event("go"),
        target: None,
        send_type: None,
        id: None,
        delay: None,
    }
}

/// A send whose fields `edit` sets.
fn send_with(edit: impl FnOnce(&mut ActionKind)) -> Action {
    let mut kind = send();
    edit(&mut kind);
    act(kind)
}

/// The message of a send, for an edit.
fn message(kind: &mut ActionKind) -> &mut SendMessage {
    match kind {
        ActionKind::Send { message, .. } => message,
        _ => unreachable!("a send"),
    }
}

fn param(name: &str, value: ParamValue) -> Param {
    Param {
        name: name.into(),
        value,
    }
}

fn data(id: &str, value: Option<DataValue>) -> DataItem {
    let mut item = DataItem::new(id);
    item.value = value;
    item
}

/// A valid chart: atomic `a` moves on `go` to final `b`, after `edit` has
/// changed it.
fn chart_where(edit: impl FnOnce(&mut Statechart)) -> Statechart {
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    let mut chart = Statechart::new("a", vec![a, State::final_state("b")]);
    edit(&mut chart);
    chart
}

/// The chart of `chart_where` with state `a` changed by `edit`.
fn state_a(edit: impl FnOnce(&mut State)) -> Statechart {
    chart_where(|chart| edit(&mut chart.states[0]))
}

/// The chart of `state_a` with an entry action of `a`.
fn entry(action: Action) -> Statechart {
    state_a(|a| a.on_entry.push(action))
}

/// The chart of `state_a` with an invocation on `a`.
fn invoke(edit: impl FnOnce(&mut Invoke)) -> Statechart {
    let mut inv = Invoke::new();
    edit(&mut inv);
    state_a(|a| a.invokes.push(inv))
}

/// The chart of `chart_where` with the done data of final `b` set.
fn done(donedata: DoneData) -> Statechart {
    chart_where(|chart| chart.states[1].donedata = donedata)
}

/// Where a refused string stands: the chart, a state's own content, or a
/// transition of a state.
#[derive(Clone, Copy)]
enum Place {
    Chart,
    State(&'static str),
    Transition(&'static str, usize),
    /// The state whose id is the refused string.
    Itself,
}

impl Place {
    fn state(self, bad: &str) -> Option<String> {
        match self {
            Self::Chart => None,
            Self::State(s) | Self::Transition(s, _) => Some(s.to_string()),
            Self::Itself => Some(bad.to_string()),
        }
    }

    fn transition(self) -> Option<usize> {
        match self {
            Self::Transition(_, t) => Some(t),
            Self::Chart | Self::State(_) | Self::Itself => None,
        }
    }
}

/// One case: the field, whether the position is an identifier, where it
/// stands, and the chart that holds `bad` there.
type FieldCase = (Field, bool, Place, Box<dyn Fn(&str) -> Statechart>);

fn field_cases() -> Vec<FieldCase> {
    use Place::{Chart, Itself, State as InState, Transition as InTransition};
    let a = InState("a");
    let t0 = InTransition("a", 0);
    let v = |s: &str| ValueOrExpr::Value(s.into());
    let e = |s: &str| ValueOrExpr::Expr(s.into());
    vec![
        (
            Field::ChartInitial,
            true,
            Chart,
            Box::new(|bad| {
                // The initial id names a state that holds the same string.
                let mut chart = chart_where(|_| {});
                chart.states[0].id = bad.into();
                chart.with_initial(vec![bad])
            }),
        ),
        (
            Field::ChartName,
            true,
            Chart,
            Box::new(|bad| chart_where(|c| c.name = Some(bad.into()))),
        ),
        (
            Field::ChartVersion,
            true,
            Chart,
            Box::new(|bad| chart_where(|c| c.version = bad.into())),
        ),
        (
            Field::ChartXmlns,
            false,
            Chart,
            Box::new(|bad| chart_where(|c| c.xmlns = bad.into())),
        ),
        (
            Field::ScriptContent,
            false,
            Chart,
            Box::new(|bad| chart_where(|c| c.script = Some(bad.into()))),
        ),
        (
            Field::ChartDatamodel,
            true,
            Chart,
            Box::new(|bad| chart_where(|c| c.datamodel_language = Some(bad.into()))),
        ),
        (
            Field::DataId,
            true,
            Chart,
            Box::new(|bad| chart_where(|c| c.datamodel.items.push(data(bad, None)))),
        ),
        (
            Field::DataId,
            true,
            a,
            Box::new(|bad| state_a(|s| s.datamodel.items.push(data(bad, None)))),
        ),
        (
            Field::DataExpr,
            false,
            a,
            Box::new(|bad| {
                state_a(|s| {
                    s.datamodel
                        .items
                        .push(data("d", Some(DataValue::Expr(bad.into()))))
                })
            }),
        ),
        (
            Field::DataSrc,
            false,
            Chart,
            Box::new(|bad| {
                chart_where(|c| {
                    c.datamodel
                        .items
                        .push(data("d", Some(DataValue::Src(bad.into()))))
                })
            }),
        ),
        (
            Field::DataContent,
            false,
            Chart,
            Box::new(|bad| {
                chart_where(|c| {
                    c.datamodel
                        .items
                        .push(data("d", Some(DataValue::Content(bad.into()))))
                })
            }),
        ),
        (
            Field::StateId,
            true,
            Itself,
            Box::new(|bad| {
                // The final state of a region of a parallel state, entered with
                // it and named by nothing else: each region enters its first
                // child, so no initial list names it.
                chart_where(|c| {
                    let region = |id: &str, child: &str| {
                        let mut r = State::compound(id, child, vec![State::final_state(child)]);
                        r.initial.clear();
                        r
                    };
                    c.states.push(State::parallel(
                        "p",
                        vec![region("r1", bad), region("r2", "f")],
                    ));
                    c.states[0].transitions.push(Transition::new("on", "p"));
                })
            }),
        ),
        (
            Field::StateInitial,
            true,
            InState("c"),
            Box::new(|bad| {
                chart_where(|c| {
                    c.states
                        .push(State::compound("c", bad, vec![State::final_state(bad)]));
                    c.states[0].transitions.push(Transition::new("on", "c"));
                })
            }),
        ),
        (
            Field::TransitionEvent,
            true,
            t0,
            Box::new(|bad| state_a(|s| s.transitions[0].event = Some(bad.into()))),
        ),
        (
            Field::TransitionCond,
            true,
            t0,
            Box::new(|bad| state_a(|s| s.transitions[0].guard = Some(bad.into()))),
        ),
        (
            Field::TransitionTarget,
            true,
            InTransition("a", 1),
            Box::new(|bad| {
                chart_where(|c| {
                    c.states[0].transitions.push(Transition::new("on", bad));
                    c.states.push(State::final_state(bad));
                })
            }),
        ),
        (
            Field::TransitionDelay,
            true,
            t0,
            Box::new(|bad| state_a(|s| s.transitions[0].delay = Some(bad.into()))),
        ),
        (
            Field::RaiseEvent,
            true,
            t0,
            Box::new(|bad| {
                state_a(|s| {
                    s.transitions[0]
                        .actions
                        .push(act(ActionKind::Raise { event: bad.into() }))
                })
            }),
        ),
        (
            Field::SendEvent,
            true,
            a,
            Box::new(move |bad| entry(send_with(|k| *message(k) = SendMessage::event(bad)))),
        ),
        (
            Field::SendEventExpr,
            false,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    *message(k) = SendMessage::Event {
                        event: ValueOrExpr::Expr(bad.into()),
                        namelist: Vec::new(),
                        params: Vec::new(),
                    }
                }))
            }),
        ),
        (
            Field::SendNamelist,
            true,
            a,
            Box::new(|bad| {
                entry(send_with(|k| {
                    if let SendMessage::Event { namelist, .. } = message(k) {
                        namelist.push(bad.into())
                    }
                }))
            }),
        ),
        (
            Field::ParamName,
            true,
            a,
            Box::new(|bad| {
                entry(send_with(|k| {
                    if let SendMessage::Event { params, .. } = message(k) {
                        params.push(param(bad, ParamValue::Expr("1".into())))
                    }
                }))
            }),
        ),
        (
            Field::ParamExpr,
            false,
            a,
            Box::new(|bad| {
                entry(send_with(|k| {
                    if let SendMessage::Event { params, .. } = message(k) {
                        params.push(param("p", ParamValue::Expr(bad.into())))
                    }
                }))
            }),
        ),
        (
            Field::ParamLocation,
            false,
            a,
            Box::new(|bad| {
                entry(send_with(|k| {
                    if let SendMessage::Event { params, .. } = message(k) {
                        params.push(param("p", ParamValue::Location(bad.into())))
                    }
                }))
            }),
        ),
        (
            Field::SendContent,
            false,
            a,
            Box::new(|bad| {
                entry(send_with(|k| {
                    *message(k) = SendMessage::Content(Content::Inline(bad.into()))
                }))
            }),
        ),
        (
            Field::SendContentExpr,
            false,
            a,
            Box::new(|bad| {
                entry(send_with(|k| {
                    *message(k) = SendMessage::Content(Content::Expr(bad.into()))
                }))
            }),
        ),
        (
            Field::SendTarget,
            false,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    if let ActionKind::Send { target, .. } = k {
                        *target = Some(v(bad))
                    }
                }))
            }),
        ),
        (
            Field::SendTargetExpr,
            false,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    if let ActionKind::Send { target, .. } = k {
                        *target = Some(e(bad))
                    }
                }))
            }),
        ),
        (
            Field::SendType,
            false,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    if let ActionKind::Send { send_type, .. } = k {
                        *send_type = Some(v(bad))
                    }
                }))
            }),
        ),
        (
            Field::SendTypeExpr,
            false,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    if let ActionKind::Send { send_type, .. } = k {
                        *send_type = Some(e(bad))
                    }
                }))
            }),
        ),
        (
            Field::SendId,
            true,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    if let ActionKind::Send { id, .. } = k {
                        *id = Some(v(bad))
                    }
                }))
            }),
        ),
        (
            Field::SendIdLocation,
            false,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    if let ActionKind::Send { id, .. } = k {
                        *id = Some(e(bad))
                    }
                }))
            }),
        ),
        (
            Field::SendDelay,
            true,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    if let ActionKind::Send { delay, .. } = k {
                        *delay = Some(v(bad))
                    }
                }))
            }),
        ),
        (
            Field::SendDelayExpr,
            false,
            a,
            Box::new(move |bad| {
                entry(send_with(|k| {
                    if let ActionKind::Send { delay, .. } = k {
                        *delay = Some(e(bad))
                    }
                }))
            }),
        ),
        (
            Field::AssignLocation,
            true,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Assign {
                    location: bad.into(),
                    value: Content::Expr("1".into()),
                }))
            }),
        ),
        (
            Field::AssignExpr,
            false,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Assign {
                    location: "x".into(),
                    value: Content::Expr(bad.into()),
                }))
            }),
        ),
        (
            Field::AssignContent,
            false,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Assign {
                    location: "x".into(),
                    value: Content::Inline(bad.into()),
                }))
            }),
        ),
        (
            Field::LogLabel,
            false,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Log {
                    label: Some(bad.into()),
                    expr: None,
                }))
            }),
        ),
        (
            Field::LogExpr,
            false,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Log {
                    label: None,
                    expr: Some(bad.into()),
                }))
            }),
        ),
        (
            Field::CancelSendId,
            true,
            a,
            Box::new(move |bad| entry(act(ActionKind::Cancel { sendid: v(bad) }))),
        ),
        (
            Field::CancelSendIdExpr,
            false,
            a,
            Box::new(move |bad| entry(act(ActionKind::Cancel { sendid: e(bad) }))),
        ),
        (
            Field::IfCond,
            false,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::If {
                    cond: bad.into(),
                    actions: Vec::new(),
                    else_ifs: Vec::new(),
                    else_actions: None,
                }))
            }),
        ),
        (
            Field::IfCond,
            false,
            t0,
            Box::new(|bad| {
                state_a(|s| {
                    s.transitions[0].actions.push(act(ActionKind::If {
                        cond: "c".into(),
                        actions: Vec::new(),
                        else_ifs: vec![ElseIf {
                            cond: bad.into(),
                            actions: Vec::new(),
                        }],
                        else_actions: None,
                    }))
                })
            }),
        ),
        (
            Field::ForeachArray,
            false,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Foreach {
                    array: bad.into(),
                    item: "i".into(),
                    index: None,
                    actions: Vec::new(),
                }))
            }),
        ),
        (
            Field::ForeachItem,
            true,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Foreach {
                    array: "xs".into(),
                    item: bad.into(),
                    index: None,
                    actions: Vec::new(),
                }))
            }),
        ),
        (
            Field::ForeachIndex,
            true,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Foreach {
                    array: "xs".into(),
                    item: "i".into(),
                    index: Some(bad.into()),
                    actions: Vec::new(),
                }))
            }),
        ),
        (
            Field::ScriptContent,
            false,
            a,
            Box::new(|bad| {
                state_a(|s| {
                    s.on_exit.push(act(ActionKind::Script {
                        content: bad.into(),
                    }))
                })
            }),
        ),
        (
            Field::CustomActionName,
            true,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Custom {
                    name: bad.into(),
                    params: Vec::new(),
                }))
            }),
        ),
        (
            Field::CustomActionParamName,
            true,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Custom {
                    name: "n".into(),
                    params: vec![(bad.into(), "v".into())],
                }))
            }),
        ),
        (
            Field::CustomActionParamValue,
            false,
            a,
            Box::new(|bad| {
                entry(act(ActionKind::Custom {
                    name: "n".into(),
                    params: vec![("p".into(), bad.into())],
                }))
            }),
        ),
        (
            Field::InvokeId,
            true,
            a,
            Box::new(move |bad| invoke(|i| i.id = Some(v(bad)))),
        ),
        (
            Field::InvokeIdLocation,
            false,
            a,
            Box::new(move |bad| invoke(|i| i.id = Some(e(bad)))),
        ),
        (
            Field::InvokeType,
            false,
            a,
            Box::new(move |bad| invoke(|i| i.invoke_type = Some(v(bad)))),
        ),
        (
            Field::InvokeTypeExpr,
            false,
            a,
            Box::new(move |bad| invoke(|i| i.invoke_type = Some(e(bad)))),
        ),
        (
            Field::InvokeSrc,
            false,
            a,
            Box::new(move |bad| invoke(|i| i.source = Some(InvokeSource::Src(v(bad))))),
        ),
        (
            Field::InvokeSrcExpr,
            false,
            a,
            Box::new(move |bad| invoke(|i| i.source = Some(InvokeSource::Src(e(bad))))),
        ),
        (
            Field::InvokeContent,
            false,
            a,
            Box::new(|bad| {
                invoke(|i| i.source = Some(InvokeSource::Content(Content::Inline(bad.into()))))
            }),
        ),
        (
            Field::InvokeContentExpr,
            false,
            a,
            Box::new(|bad| {
                invoke(|i| i.source = Some(InvokeSource::Content(Content::Expr(bad.into()))))
            }),
        ),
        (
            Field::InvokeNamelist,
            true,
            a,
            Box::new(|bad| invoke(|i| i.data = InvokeData::Namelist(vec![bad.into()]))),
        ),
        (
            Field::ParamName,
            true,
            a,
            Box::new(|bad| {
                invoke(|i| {
                    i.data = InvokeData::Params(vec![param(bad, ParamValue::Expr("1".into()))])
                })
            }),
        ),
        (
            Field::RaiseEvent,
            true,
            a,
            Box::new(|bad| {
                invoke(|i| {
                    i.finalize
                        .push(act(ActionKind::Raise { event: bad.into() }))
                })
            }),
        ),
        (
            Field::ParamName,
            true,
            InState("b"),
            Box::new(|bad| {
                done(DoneData::Params(vec![param(
                    bad,
                    ParamValue::Expr("1".into()),
                )]))
            }),
        ),
        (
            Field::ParamLocation,
            false,
            InState("b"),
            Box::new(|bad| {
                done(DoneData::Params(vec![param(
                    "p",
                    ParamValue::Location(bad.into()),
                )]))
            }),
        ),
        (
            Field::DoneDataContent,
            false,
            InState("b"),
            Box::new(|bad| done(DoneData::Content(Content::Inline(bad.into())))),
        ),
        (
            Field::DoneDataContentExpr,
            false,
            InState("b"),
            Box::new(|bad| done(DoneData::Content(Content::Expr(bad.into())))),
        ),
        (
            Field::ExtensionName,
            true,
            Chart,
            Box::new(|bad| chart_where(|c| c.extensions.push(extension(bad, "v")))),
        ),
        (
            Field::ExtensionValue,
            false,
            a,
            Box::new(|bad| state_a(|s| s.extensions.push(extension("note", bad)))),
        ),
        (
            Field::ExtensionValue,
            false,
            t0,
            Box::new(|bad| state_a(|s| s.transitions[0].extensions.push(extension("label", bad)))),
        ),
    ]
}

fn extension(name: &str, value: &str) -> Extension {
    Extension {
        name: name.into(),
        value: value.into(),
    }
}

/// The identifier fields whose rule the identifier pass applies to a valid
/// chart: the identifier positions but the delays, which validation parses.
/// The name of an extension attribute, an XML name, is refused by
/// validation with the same value.
fn identifier_pass_field(field: Field) -> bool {
    !matches!(field, Field::TransitionDelay | Field::SendDelay)
}

/// The fields of an id, or of a reference that names a state by its id, in
/// the cases of `field_cases`: validation, which runs before the identifier
/// pass, refuses there a value that is not an NCName.
fn ncname_field(field: Field) -> bool {
    matches!(
        field,
        Field::ChartInitial
            | Field::StateInitial
            | Field::TransitionTarget
            | Field::StateId
            | Field::DataId
            | Field::SendId
            | Field::InvokeId
            | Field::CancelSendId
    )
}

#[test]
fn every_field_of_the_identifier_and_text_passes_has_its_value() {
    let limits = InputLimits::default();
    for (field, identifier, place, build) in field_cases() {
        // The text pass, through check_draft: a control character in any position.
        let bad = "x\u{7}";
        let chart = build(bad);
        let state = place.state(bad);
        let expected = if identifier {
            ScxmlError::UnsafeIdentifier {
                context: field,
                state,
                transition: place.transition(),
                id: bad.to_string(),
                fault: TextFault::Character('\u{7}'),
            }
        } else {
            ScxmlError::UnsafeText {
                context: field,
                state,
                transition: place.transition(),
                text: bad.to_string(),
                fault: TextFault::Character('\u{7}'),
            }
        };
        assert_eq!(
            check_draft(&chart, &limits),
            Err(expected),
            "{field:?}, text pass"
        );

        // The identifier pass, through check: a character no identifier
        // holds. In an id, one an NCName holds, which validation accepts.
        if identifier && identifier_pass_field(field) {
            let (bad, c) = if ncname_field(field) {
                ("x\u{e9}y", '\u{e9}')
            } else {
                ("x<y", '<')
            };
            let state = place.state(bad);
            assert_eq!(
                check(&build(bad), &limits),
                Err(ScxmlError::UnsafeIdentifier {
                    context: field,
                    state,
                    transition: place.transition(),
                    id: bad.to_string(),
                    fault: TextFault::Character(c),
                }),
                "{field:?}, identifier pass"
            );
        }
    }
}

#[test]
fn the_text_pass_names_the_length_bounds() {
    let limits = InputLimits::default();
    let long_id = "a".repeat(257);
    let chart = state_a(|s| s.transitions[0].guard = Some(long_id.as_str().into()));
    assert_eq!(
        check_draft(&chart, &limits),
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::TransitionCond,
            state: Some("a".to_string()),
            transition: Some(0),
            id: long_id.clone(),
            fault: TextFault::TooLong {
                limit: 256,
                actual: 257
            },
        })
    );
    assert_eq!(
        check(&chart, &limits),
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::TransitionCond,
            state: Some("a".to_string()),
            transition: Some(0),
            id: long_id,
            fault: TextFault::TooLong {
                limit: 256,
                actual: 257
            },
        })
    );
    let long_text = "a".repeat(4097);
    let chart = entry(act(ActionKind::Log {
        label: Some(long_text.as_str().into()),
        expr: None,
    }));
    assert_eq!(
        check_draft(&chart, &limits),
        Err(ScxmlError::UnsafeText {
            context: Field::LogLabel,
            state: Some("a".to_string()),
            transition: None,
            text: long_text,
            fault: TextFault::TooLong {
                limit: 4096,
                actual: 4097
            },
        })
    );
    let chart = chart_where(|c| c.name = Some("".into()));
    assert_eq!(
        check(&chart, &limits),
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::ChartName,
            state: None,
            transition: None,
            id: String::new(),
            fault: TextFault::Empty,
        })
    );
    // A noncharacter is refused as the character it is.
    let chart = entry(act(ActionKind::Log {
        label: Some("a\u{FFFF}".into()),
        expr: None,
    }));
    assert!(matches!(
        check_draft(&chart, &limits),
        Err(ScxmlError::UnsafeText {
            fault: TextFault::Character('\u{FFFF}'),
            ..
        })
    ));
}

#[test]
fn the_untrusted_refusals_are_typed() {
    let limits = InputLimits::default();
    let padding = " ".repeat(2 * 1024 * 1024);
    let json =
        format!(r#"{{"initial": ["a"], "states": [{{"id": "a", "kind": "final"}}]}}{padding}"#);
    assert!(matches!(
        parse_json_untrusted(&json, &limits),
        Err(ScxmlError::LimitExceeded {
            what: scxml::Limit::InputBytes,
            ..
        })
    ));
    let states: Vec<String> = (0..=limits.max_states())
        .map(|i| format!(r#"{{"id": "s{i}", "kind": "final"}}"#))
        .collect();
    let json = format!(r#"{{"initial": ["s0"], "states": [{}]}}"#, states.join(","));
    assert_eq!(
        parse_json_untrusted(&json, &limits).map(|_| ()),
        Err(ScxmlError::LimitExceeded {
            what: scxml::Limit::States,
            limit: limits.max_states(),
            actual: limits.max_states() + 1,
        })
    );
    // The final state of a region of a parallel state, its id an NCName
    // beyond ASCII, so that only the identifier rule refuses it.
    let json = r#"{"initial": ["p"], "states": [{"id": "p", "kind": "parallel", "children": [
  {"id": "r1", "kind": "compound", "children": [{"id": "a\u00e9b", "kind": "final"}]},
  {"id": "r2", "kind": "compound", "children": [{"id": "f", "kind": "final"}]}]}]}"#;
    assert_eq!(
        parse_json_untrusted(json, &limits).map(|_| ()),
        Err(ScxmlError::UnsafeIdentifier {
            context: Field::StateId,
            state: Some("a\u{e9}b".to_string()),
            transition: None,
            id: "a\u{e9}b".to_string(),
            fault: TextFault::Character('\u{e9}'),
        })
    );
    #[cfg(feature = "xml")]
    {
        use scxml::parse::sanitize::parse_untrusted;
        const NS: &str = "http://www.w3.org/2005/07/scxml";
        let doctype =
            format!(r#"<!DOCTYPE scxml><scxml xmlns="{NS}" initial="a"><final id="a"/></scxml>"#);
        assert_eq!(
            parse_untrusted(&doctype, &limits).map(|_| ()),
            Err(ScxmlError::ForbiddenDeclaration)
        );
        let long = "a".repeat(300);
        let xml = format!(
            r#"<scxml xmlns="{NS}" initial="p"><parallel id="p"><state id="r1"><final id="{long}"/></state><state id="r2"><final id="f"/></state></parallel></scxml>"#
        );
        assert_eq!(
            parse_untrusted(&xml, &limits).map(|_| ()),
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::StateId,
                state: Some(long.clone()),
                transition: None,
                id: long,
                fault: TextFault::TooLong {
                    limit: 256,
                    actual: 300
                },
            })
        );
        let name = "b".repeat(300);
        let xml = format!(r#"<scxml xmlns="{NS}" initial="a"><{name}/><final id="a"/></scxml>"#);
        assert!(matches!(
            parse_untrusted(&xml, &limits),
            Err(ScxmlError::LimitExceeded {
                what: scxml::Limit::NameBytes,
                ..
            })
        ));
    }
}

// ── The chart JSON reader ──────────────────────────────────────────────

/// A chain of `levels` states, `s0` at the top and a final state deepest,
/// one state to a line.
fn json_chain(levels: usize) -> String {
    let mut json = String::from("{\"initial\": [\"s0\"], \"states\": [\n");
    for depth in 0..levels {
        if depth + 1 == levels {
            json.push_str(&format!("{{\"id\": \"s{depth}\", \"kind\": \"final\"}}\n"));
        } else {
            json.push_str(&format!(
                "{{\"id\": \"s{depth}\", \"kind\": \"compound\", \"initial\": [\"s{}\"], \"children\": [\n",
                depth + 1
            ));
        }
    }
    for _ in 1..levels {
        json.push_str("]}\n");
    }
    json.push_str("]}");
    json
}

#[test]
fn the_chart_json_readers_admit_their_depth_limit() {
    // States s0 to s64 stand at the depths 0 to 64.
    let read = parse_json(&json_chain(65)).map(|chart| chart.iter_all_states().count());
    assert_eq!(read, Ok(65));
    assert_eq!(
        parse_json(&json_chain(66)).map(|_| ()),
        Err(ScxmlError::DepthLimitExceeded {
            state: "s65".to_string(),
            limit: 64,
        })
    );
    let limits = InputLimits::default().with_max_depth(scxml::Depth::new(64).unwrap());
    assert!(parse_json_untrusted(&json_chain(65), &limits).is_ok());
    assert_eq!(
        parse_json_untrusted(&json_chain(66), &limits).map(|_| ()),
        Err(ScxmlError::DepthLimitExceeded {
            state: "s65".to_string(),
            limit: 64,
        })
    );
    // The caller's depth is the bound up to the ceiling: s0 to s128 stand at
    // the depths 0 to 128.
    let ceiling = scxml::Depth::CEILING;
    let limits = InputLimits::default().with_max_depth(scxml::Depth::new(ceiling).unwrap());
    let read = parse_json_untrusted(&json_chain(ceiling + 1), &limits)
        .map(|chart| chart.iter_all_states().count());
    assert_eq!(read, Ok(ceiling + 1));
    assert_eq!(
        parse_json_untrusted(&json_chain(ceiling + 2), &limits).map(|_| ()),
        Err(ScxmlError::DepthLimitExceeded {
            state: format!("s{}", ceiling + 1),
            limit: ceiling,
        })
    );
}

#[test]
fn a_repeated_data_id_is_left_to_validate() {
    let json = r#"{"initial": ["a"], "datamodel": {"items": [{"id": "x"}, {"id": "x"}]},
  "states": [{"id": "a", "kind": "final"}]}"#;
    let chart = parse_json(json).unwrap();
    assert_eq!(chart.datamodel.items.len(), 2);
    assert!(matches!(
        scxml::validate::validate(&chart),
        Err(ScxmlError::DuplicateId { kind: scxml::IdKind::Data, id, .. }) if id == "x"
    ));
}

/// The text of a chart whose state at `depth` of a chain, one state to a
/// line, holds `inner` among its own keys (`"key": value` pairs, written
/// after `"kind"`).
fn with_state_keys(depth: usize, inner: &str) -> String {
    let mut json = String::from("{\"initial\": [\"s0\"], \"states\": [\n");
    for level in 0..=depth {
        let more = if level == depth {
            format!(", {inner}")
        } else {
            String::new()
        };
        if level == depth {
            json.push_str(&format!(
                "{{\"id\": \"s{level}\", \"kind\": \"atomic\"{more}}}\n"
            ));
        } else {
            json.push_str(&format!(
                "{{\"id\": \"s{level}\", \"kind\": \"compound\", \"children\": [\n"
            ));
        }
    }
    for _ in 0..depth {
        json.push_str("]}\n");
    }
    json.push_str("]}");
    json
}

/// The line and column of a `Json` refusal, and the offset they name.
fn place(json: &str, error: &ScxmlError) -> (usize, usize, usize) {
    let ScxmlError::Json(text) = error else {
        panic!("not a Json refusal: {error:?}");
    };
    let at = text.rfind(" at line ").expect("a place");
    let mut numbers = text[at..]
        .split(|c: char| !c.is_ascii_digit())
        .filter(|n| !n.is_empty())
        .map(|n| n.parse::<usize>().unwrap());
    let (line, column) = (numbers.next().unwrap(), numbers.next().unwrap());
    let line_start = if line == 1 {
        0
    } else {
        json.match_indices('\n').nth(line - 2).unwrap().0 + 1
    };
    (line, column, line_start + column)
}

/// Actions with one fault each, written as an action that a list holds.
fn faulty_actions() -> Vec<String> {
    vec![
        r#"{"kind": {"type": "raise", "event": "e"}, "bogus": 1}"#.to_string(),
        r#"{"kind": {"type": "raise", "event": "e", "bogus": 1}}"#.to_string(),
        r#"{"kind": {"type": "raise", "event": 5}}"#.to_string(),
        r#"{"kind": {"type": "bogus"}}"#.to_string(),
        r#"{"kind": {"type": "if", "cond": "c", "actions": [], "else_ifs": [{"cond": "d", "actions": [], "bogus": 1}]}}"#.to_string(),
        r#"{"kind": {"type": "send", "message": {"event": {"event": {"value": "e"}, "bogus": 1}}, "target": null, "send_type": null, "id": null, "delay": null}}"#.to_string(),
        r#"{"kind": {"type": "if", "branches": [{"guard": "x", "action_count": 1}], "actions": []}}"#.to_string(),
    ]
}

/// serde's fault as a `Json` refusal shows it: the message escaped as
/// `Debug` escapes it and cut at 64 characters of escaped text, as every
/// refusal shows its input, then serde's place.
fn as_json_text(error: &serde_json::Error) -> String {
    let text = error.to_string();
    let place = format!(" at line {} column {}", error.line(), error.column());
    let message = text.strip_suffix(place.as_str()).unwrap_or(&text);
    let mut shown = String::new();
    let mut width = 0;
    for ch in message.chars() {
        let escaped = ch.escape_debug();
        if width + escaped.len() > 64 {
            shown.push_str("...");
            break;
        }
        width += escaped.len();
        shown.extend(escaped);
    }
    format!("{shown}{place}")
}

#[test]
fn parse_json_agrees_with_the_derived_read() {
    #[cfg(feature = "xml")]
    for xml in EXAMPLES {
        let text = serde_json::to_string(&scxml::parse_xml(xml).unwrap()).unwrap();
        assert_eq!(
            parse_json(&text),
            serde_json::from_str::<Statechart>(&text).map_err(|e| ScxmlError::Json(e.to_string()))
        );
    }

    // One fault each, outside a nested action, at the top and at depth 40.
    let mut cases: Vec<String> = Vec::new();
    for depth in [0, 40] {
        for keys in [
            r#""bogus": 1"#.to_string(),
            r#""transitions": [{"event": "go", "targets": ["s0"], "bogus": 1}]"#.to_string(),
            r#""transitions": [{"event": "go", "targets": 5}]"#.to_string(),
            r#""invokes": [{"id": null, "invoke_type": null, "source": null, "autoforward": false, "data": {"namelist": []}, "finalize": [], "bogus": 1}]"#.to_string(),
            r#""children": [], "children": []"#.to_string(),
            r#""on_entry": [], "id": 5"#.to_string(),
        ] {
            cases.push(with_state_keys(depth, &keys));
        }
        for action in faulty_actions() {
            for list in ["on_entry", "on_exit", "initial_actions"] {
                cases.push(with_state_keys(
                    depth,
                    &format!("\"{list}\": [\n{action}\n]"),
                ));
            }
            cases.push(with_state_keys(
                depth,
                &format!("\"transitions\": [{{\"event\": \"go\", \"targets\": [], \"actions\": [\n{action}\n]}}]"),
            ));
        }
        // A state with no id.
        cases.push(with_state_keys(depth, r#""on_entry": []"#).replacen(
            &format!("\"id\": \"s{depth}\", "),
            "",
            1,
        ));
    }
    cases.push("{\"initial\": [\"a\"],\n\"states\": [{\"id\": \"a\", \"kind\": \"final\"}],\n\"bogus\": 1}".to_string());
    cases.push("{\"initial\": [\"a\"]\n}".to_string());
    for json in &cases {
        let ours = parse_json(json);
        let derived = serde_json::from_str::<Statechart>(json);
        let derived = derived.map_err(|e| as_json_text(&e));
        let (Err(ScxmlError::Json(ours)), Err(theirs)) = (&ours, &derived) else {
            panic!("both refuse {json}: {ours:?} and {derived:?}");
        };
        assert_eq!(ours, theirs, "{json}");
    }

    // The action faults again, three levels below the top-level action, by
    // each way an action holds another: inside the innermost action.
    let wraps: [(&str, &str); 4] = [
        (
            r#"{"kind": {"type": "if", "cond": "c", "actions": ["#,
            "]}}",
        ),
        (
            r#"{"kind": {"type": "if", "cond": "c", "actions": [], "else_ifs": [{"cond": "d", "actions": ["#,
            "]}]}}",
        ),
        (
            r#"{"kind": {"type": "if", "cond": "c", "actions": [], "else_actions": ["#,
            "]}}",
        ),
        (
            r#"{"kind": {"type": "foreach", "array": "xs", "item": "x", "index": null, "actions": ["#,
            "]}}",
        ),
    ];
    for (open, close) in wraps {
        for action in faulty_actions() {
            let nested = format!("{}\n{action}\n{}", open.repeat(3), close.repeat(3));
            let json = with_state_keys(40, &format!("\"on_entry\": [\n{nested}\n]"));
            let ours = parse_json(&json).unwrap_err();
            assert!(serde_json::from_str::<Statechart>(&json).is_err(), "{json}");
            let start = json.find(&action).unwrap();
            let (_, _, at) = place(&json, &ours);
            assert!(
                start <= at && at <= start + action.len(),
                "{ours} lies outside {start}..{}",
                start + action.len()
            );
        }
    }
}

#[test]
fn parse_json_names_a_nodes_own_fault_first() {
    let limits = InputLimits::default();
    let names = |json: &str, expected: &str| {
        for result in [parse_json(json), parse_json_untrusted(json, &limits)] {
            let text = error_text(result);
            assert!(text.contains(expected), "{expected}: {text}");
        }
    };
    names(
        r#"{"initial": ["a"], "states": [{"kind": "compound", "children": [{"id": 5, "kind": "final"}]}]}"#,
        "missing field `id`",
    );
    names(
        r#"{"initial": ["a"], "states": [{"id": "a", "kind": "compound", "children": [{"id": "b", "kind": 5}], "bogus": 1}]}"#,
        "unknown field `bogus`",
    );
    names(
        r#"{"initial": ["a"], "states": [{"id": "a", "kind": 5}], "bogus": 1}"#,
        "unknown field `bogus`",
    );
    names(
        r#"{"initial": ["a"], "states": [{"id": 5, "kind": "final"}]} x"#,
        "trailing characters",
    );
    let deep = format!(
        r#"{{"initial": ["a"], "states": [{{"id": 5, "kind": "final", "datamodel": {}}}]}}"#,
        "[".repeat(400)
    );
    for result in [parse_json(&deep), parse_json_untrusted(&deep, &limits)] {
        assert!(
            matches!(
                result,
                Err(ScxmlError::LimitExceeded {
                    what: scxml::Limit::JsonNesting,
                    ..
                })
            ),
            "{result:?}"
        );
    }
}
