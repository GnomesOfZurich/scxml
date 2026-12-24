//! XState v5 JSON import/export integration tests.

#![cfg(feature = "xstate")]

use scxml::Depth;
use scxml::ScxmlError;
use scxml::model::datamodel::{DataItem, DataModel};
use scxml::model::state::{HistoryKind, State, StateKind};
use scxml::model::statechart::Statechart;
use scxml::model::transition::{Transition, TransitionType};
use scxml::model::{Action, ActionKind, ElseIf};
use scxml::parse::sanitize::InputLimits;
use scxml::xstate::{
    parse_xstate, parse_xstate_untrusted, parse_xstate_value, parse_xstate_value_with,
    parse_xstate_value_with_warnings, parse_xstate_with, parse_xstate_with_warnings, to_xstate,
    to_xstate_value,
};

/// Parse XState JSON, export it, parse the export, and compare whole charts.
///
/// What a chart read from XState cannot hold, and so never reaches this
/// comparison: an event and a delay on one transition, any action other than
/// a custom action, a quorum, the version, binding, namespace and definition
/// version of the chart, and the src of a data item.
fn roundtrip(json: &str) -> Statechart {
    let chart1 = parse_xstate(json).unwrap();
    let exported = to_xstate(&chart1).unwrap();
    let chart2 = parse_xstate(&exported).unwrap();
    assert_eq!(chart1, chart2, "{exported}");
    chart1
}

/// Export a chart built in code or read from SCXML, read the export back,
/// and return the JSON and the chart read back.
fn from_model(chart: &Statechart) -> (serde_json::Value, Statechart) {
    let exported = to_xstate(chart).unwrap_or_else(|e| panic!("{e}"));
    let value: serde_json::Value = serde_json::from_str(&exported).unwrap();
    let back = parse_xstate(&exported).unwrap_or_else(|e| panic!("{e}\n{exported}"));
    (value, back)
}

#[test]
fn roundtrip_traffic_light() {
    let json = r#"{
        "id": "traffic",
        "initial": "green",
        "states": {
            "green":  { "on": { "TIMER": "yellow" } },
            "yellow": { "on": { "TIMER": "red" } },
            "red":    { "on": { "TIMER": "green" } }
        }
    }"#;
    roundtrip(json);
}

#[test]
fn roundtrip_with_guards() {
    let json = r#"{
        "id": "auth",
        "initial": "idle",
        "states": {
            "idle": {
                "on": {
                    "LOGIN": {
                        "target": "checking",
                        "guard": "hasCredentials"
                    }
                }
            },
            "checking": {
                "on": {
                    "OK": "done",
                    "FAIL": "idle"
                }
            },
            "done": { "type": "final" }
        }
    }"#;
    roundtrip(json);
}

#[test]
fn roundtrip_compound_states() {
    let json = r#"{
        "id": "player",
        "initial": "stopped",
        "states": {
            "stopped": {
                "on": { "PLAY": "playing" }
            },
            "playing": {
                "initial": "normal",
                "states": {
                    "normal": { "on": { "FF": "fast" } },
                    "fast": { "on": { "NORMAL": "normal" } }
                },
                "on": { "STOP": "stopped" }
            }
        }
    }"#;
    let chart = parse_xstate(json).unwrap();
    let playing = chart.find_state("playing").unwrap();
    assert_eq!(playing.kind, StateKind::Compound);
    assert_eq!(playing.initial, ["normal"]);
    assert_eq!(playing.children.len(), 2);
    roundtrip(json);
}

#[test]
fn roundtrip_parallel() {
    let json = r#"{
        "id": "form",
        "initial": "editing",
        "states": {
            "editing": {
                "type": "parallel",
                "states": {
                    "name": {
                        "initial": "empty",
                        "states": {
                            "empty": { "on": { "TYPE": "filled" } },
                            "filled": { "type": "final" }
                        }
                    },
                    "email": {
                        "initial": "empty",
                        "states": {
                            "empty": { "on": { "TYPE": "filled" } },
                            "filled": { "type": "final" }
                        }
                    }
                }
            }
        }
    }"#;
    let chart = parse_xstate(json).unwrap();
    let editing = chart.find_state("editing").unwrap();
    assert_eq!(editing.kind, StateKind::Parallel);
    roundtrip(json);
}

/// A parallel state of one region crosses the bridge both ways, and the
/// untrusted reader and `resolve` accept it.
#[test]
fn a_parallel_state_of_one_region_crosses_the_bridge() {
    let json = r#"{
        "id": "single",
        "initial": "p",
        "states": {
            "p": {
                "type": "parallel",
                "on": { "STOP": "done" },
                "states": {
                    "r": {
                        "initial": "a",
                        "states": {
                            "a": { "on": { "GO": "b" } },
                            "b": { "on": { "BACK": "a" } }
                        }
                    }
                }
            },
            "done": { "type": "final" }
        }
    }"#;
    let chart = roundtrip(json);
    let p = chart.find_state("p").unwrap();
    assert_eq!(p.kind, StateKind::Parallel);
    assert_eq!(p.children.len(), 1);
    assert_eq!(
        parse_xstate_untrusted(json, &InputLimits::default()),
        Ok(chart.clone())
    );
    assert!(scxml::resolve(&chart).is_ok());
}

#[test]
fn roundtrip_context() {
    let json = r#"{
        "id": "counter",
        "initial": "active",
        "context": {
            "count": 0,
            "name": "test"
        },
        "states": {
            "active": {
                "on": { "INC": "active" }
            }
        }
    }"#;
    let chart = parse_xstate(json).unwrap();
    assert_eq!(chart.datamodel.items.len(), 2);
    roundtrip(json);
}

#[test]
fn roundtrip_delayed_transitions() {
    let json = r#"{
        "id": "timeout",
        "initial": "waiting",
        "states": {
            "waiting": {
                "after": {
                    "3000": "expired"
                }
            },
            "expired": { "type": "final" }
        }
    }"#;
    let chart = parse_xstate(json).unwrap();
    let waiting = chart.find_state("waiting").unwrap();
    assert_eq!(waiting.transitions[0].delay.as_deref(), Some("PT3S"));
    // The export writes the delay as milliseconds, which XState reads as a
    // duration, and the import reads it back as the same ISO 8601 duration.
    let exported = to_xstate(&chart).unwrap();
    let value: serde_json::Value = serde_json::from_str(&exported).unwrap();
    assert_eq!(
        value["states"]["waiting"]["after"]["3000"], "#expired",
        "{exported}"
    );
    roundtrip(json);
}

#[test]
fn roundtrip_always_transitions() {
    let json = r#"{
        "id": "check",
        "initial": "gate",
        "states": {
            "gate": {
                "always": [
                    { "target": "allowed", "guard": "isAdmin" },
                    { "target": "denied" }
                ]
            },
            "allowed": { "type": "final" },
            "denied": { "type": "final" }
        }
    }"#;
    let chart = parse_xstate(json).unwrap();
    let gate = chart.find_state("gate").unwrap();
    assert_eq!(gate.transitions.len(), 2);
    assert!(gate.transitions[0].event.is_none());
    roundtrip(json);
}

#[test]
fn roundtrip_multiple_transitions_per_event() {
    let json = r#"{
        "id": "router",
        "initial": "idle",
        "states": {
            "idle": {
                "on": {
                    "ROUTE": [
                        { "target": "admin", "guard": "isAdmin" },
                        { "target": "user", "guard": "isLoggedIn" },
                        { "target": "login" }
                    ]
                }
            },
            "admin": { "type": "final" },
            "user": { "type": "final" },
            "login": { "type": "final" }
        }
    }"#;
    let chart = parse_xstate(json).unwrap();
    let idle = chart.find_state("idle").unwrap();
    assert_eq!(idle.transitions.len(), 3);
    roundtrip(json);
}

#[test]
fn roundtrip_entry_exit_actions() {
    let json = r#"{
        "id": "modal",
        "initial": "closed",
        "states": {
            "closed": {
                "on": { "OPEN": "open" }
            },
            "open": {
                "entry": ["focusTrap", "announceOpen"],
                "exit": ["releaseFocus"],
                "on": { "CLOSE": "closed" }
            }
        }
    }"#;
    let chart = parse_xstate(json).unwrap();
    let open = chart.find_state("open").unwrap();
    assert_eq!(open.on_entry.len(), 2);
    assert_eq!(open.on_exit.len(), 1);
    roundtrip(json);
}

#[test]
fn xstate_to_scxml_xml_roundtrip() {
    // Parse XState JSON, export to SCXML XML, re-parse, verify.
    let json = r#"{
        "id": "simple",
        "initial": "a",
        "states": {
            "a": { "on": { "GO": "b" } },
            "b": { "type": "final" }
        }
    }"#;
    let chart = parse_xstate(json).unwrap();

    // Export to SCXML XML.
    let xml = scxml::export::xml::to_xml(&chart).unwrap();
    assert!(xml.contains("<scxml"));
    assert!(xml.contains("initial=\"a\""));

    // Re-parse from XML.
    let chart2 = scxml::parse_xml(&xml).unwrap();
    assert_eq!(chart2.initial, ["a"]);
    assert_eq!(chart2.states.len(), 2);
}

#[test]
fn parse_xstate_missing_initial() {
    let json = r#"{
        "id": "bad",
        "states": {
            "a": {}
        }
    }"#;
    let err = refused(parse_xstate(json), "MissingKey");
    assert!(
        matches!(&err, ScxmlError::MissingKey { pointer, key: "initial" } if pointer.is_empty()),
        "{err:?}"
    );
}

#[test]
fn parse_xstate_invalid_json() {
    let result = parse_xstate("not json at all");
    assert!(result.is_err());
}

#[test]
fn parse_xstate_unknown_state_type() {
    let json = r#"{
        "id": "bad",
        "initial": "a",
        "states": {
            "a": { "type": "imaginary" }
        }
    }"#;
    let err = refused(parse_xstate(json), "InvalidValue");
    assert!(
        matches!(&err, ScxmlError::InvalidValue { pointer, value } if pointer == "/states/a/type" && value == "\"imaginary\""),
        "{err:?}"
    );
}

#[test]
fn roundtrip_compares_whole_charts() {
    let json = r#"{
        "id": "whole",
        "initial": "idle",
        "context": { "count": 0, "label": "x", "nothing": null },
        "states": {
            "idle": {
                "entry": ["enter", { "type": "track" }],
                "exit": ["leave"],
                "on": {
                    "GO": [
                        { "target": "busy", "guard": "ready", "actions": ["start"] },
                        { "target": "idle", "guard": { "type": "retry" } },
                        "done"
                    ],
                    "PING": { "actions": ["pong"] }
                },
                "after": { "500": "done", "3000": "busy" }
            },
            "busy": {
                "initial": "one",
                "states": {
                    "hist": { "type": "history", "history": "deep", "target": "two" },
                    "one": { "on": { "NEXT": "two" } },
                    "two": { "always": { "target": "one", "guard": "again" } }
                },
                "on": { "BACK": "hist" }
            },
            "checks": {
                "type": "parallel",
                "states": {
                    "left": { "initial": "l1", "states": { "l1": {} } },
                    "right": { "initial": "r1", "states": { "r1": {} } }
                }
            },
            "done": { "type": "final" }
        }
    }"#;
    let chart = roundtrip(json);
    let idle = chart.find_state("idle").unwrap();
    assert_eq!(idle.transitions.len(), 6);
    // The keys are tried in XState's order: the longer descriptor PING first.
    assert_eq!(idle.transitions[0].event.as_deref(), Some("PING"));
    assert_eq!(idle.transitions[1].guard.as_deref(), Some("ready"));
}

// ── History nodes ───────────────────────────────────────────────────────

const HISTORY_WITH_TARGET: &str = r#"{
    "id": "h",
    "initial": "p",
    "states": {
        "p": {
            "initial": "a",
            "states": {
                "hist": { "type": "history", "history": "deep", "target": "b" },
                "a": { "on": { "NEXT": "b" } },
                "b": { "on": { "BACK": "a" } }
            }
        }
    }
}"#;

#[test]
fn history_node_target_becomes_the_default_transition() {
    let chart = parse_xstate(HISTORY_WITH_TARGET).unwrap();
    let hist = chart.find_state("hist").unwrap();
    assert_eq!(hist.kind, StateKind::History(HistoryKind::Deep));
    assert_eq!(hist.transitions.len(), 1, "{hist:?}");
    let t = &hist.transitions[0];
    assert_eq!(t.targets, vec!["b"]);
    assert!(t.event.is_none() && t.guard.is_none() && t.delay.is_none());
    assert!(t.actions.is_empty());
}

#[test]
fn history_default_is_written_back_as_target() {
    let chart = parse_xstate(HISTORY_WITH_TARGET).unwrap();
    let exported = to_xstate(&chart).unwrap();
    let value: serde_json::Value = serde_json::from_str(&exported).unwrap();
    let hist = &value["states"]["p"]["states"]["hist"];
    assert_eq!(hist["target"], "#b", "{exported}");
    assert!(hist.get("always").is_none(), "{exported}");
    assert_eq!(roundtrip(HISTORY_WITH_TARGET), chart);
}

#[test]
fn history_default_makes_its_target_reachable() {
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"p1","states":{"hist":{"type":"history","history":"shallow","target":"p2"},"p1":{"on":{"H":{"target":"hist","reenter":true}}},"p2":{"on":{"X":"p1"}}}}}}"#;
    let chart = parse_xstate(json).unwrap();
    let unreachable: Vec<ScxmlError> = scxml::validate_all(&chart)
        .into_iter()
        .filter(|e| matches!(e, ScxmlError::Unreachable(_)))
        .collect();
    assert!(unreachable.is_empty(), "{unreachable:?}");
}

#[test]
fn unknown_xstate_history_value_is_refused() {
    let json = r#"{
        "id": "h", "initial": "p",
        "states": { "p": { "initial": "a", "states": {
            "remember": { "type": "history", "history": "depe" },
            "a": {}
        } } }
    }"#;
    let err = refused(parse_xstate(json), "InvalidValue");
    assert!(
        matches!(&err, ScxmlError::InvalidValue { pointer, value } if pointer == "/states/p/states/remember/history" && value == "\"depe\""),
        "{err:?}"
    );

    for value in ["\"shallow\"", "\"deep\""] {
        let json = format!(
            r#"{{"id":"h","initial":"p","states":{{"p":{{"initial":"a","states":{{"r":{{"type":"history","history":{value}}},"a":{{}}}}}}}}}}"#
        );
        parse_xstate(&json).unwrap();
    }
    let absent = r#"{"id":"h","initial":"p","states":{"p":{"initial":"a","states":{"r":{"type":"history"},"a":{}}}}}"#;
    let chart = parse_xstate(absent).unwrap();
    assert_eq!(
        chart.find_state("r").unwrap().kind,
        StateKind::History(HistoryKind::Shallow)
    );
}

// ── The hardened entry ──────────────────────────────────────────────────

fn example(name: &str) -> String {
    let path = format!("{}/examples/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn xstate_untrusted_refuses_oversized_input() {
    let limits = InputLimits::default();
    let json = format!(
        r#"{{"id":"m","initial":"a","description":"{}","states":{{"a":{{}}}}}}"#,
        "x".repeat(2 * 1024 * 1024)
    );
    let err = refused(
        parse_xstate_untrusted(&json, &limits),
        "LimitExceeded::InputBytes",
    );
    assert!(
        matches!(err, ScxmlError::LimitExceeded { limit, actual, .. } if limit == limits.max_input_bytes() && actual == json.len()),
        "{err:?}"
    );
}

#[test]
fn xstate_untrusted_refuses_unknown_keys() {
    let limits = InputLimits::default();
    let cases = [
        (
            "meta",
            r#"{"id":"m","initial":"a","states":{"a":{"meta":{"x":1},"on":{"GO":"b"}},"b":{"type":"final"}}}"#,
        ),
        (
            "gaurd",
            r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":{"target":"b","gaurd":"ok"}}},"b":{"type":"final"}}}"#,
        ),
        (
            "params",
            r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":{"target":"b","guard":{"type":"ok","params":{}}}}},"b":{"type":"final"}}}"#,
        ),
        (
            "kind",
            r#"{"id":"m","initial":"a","states":{"a":{"entry":[{"type":"go","kind":1}],"on":{"GO":"b"}},"b":{"type":"final"}}}"#,
        ),
        (
            "predictableActionArguments",
            r#"{"id":"m","initial":"a","predictableActionArguments":true,"states":{"a":{"on":{"GO":"b"}},"b":{"type":"final"}}}"#,
        ),
    ];
    for (key, json) in cases {
        parse_xstate(json).unwrap_or_else(|e| panic!("parse_xstate refuses {key}: {e}"));
        let err = refused(parse_xstate_untrusted(json, &limits), "UnexpectedKey");
        assert!(
            matches!(&err, ScxmlError::UnexpectedKey { key: k, .. } if k == key),
            "{key}: {err:?}"
        );
    }
}

#[test]
fn xstate_untrusted_refuses_unsafe_identifiers() {
    let limits = InputLimits::default();
    for json in [
        r#"{"id":"m","initial":"a","states":{"a":{"on":{"a<b":"b"}},"b":{"type":"final"}}}"#,
        r#"{"id":"m","initial":"a b","states":{"a b":{"on":{"GO":"b"}},"b":{"type":"final"}}}"#,
    ] {
        parse_xstate(json).unwrap();
        assert!(parse_xstate_untrusted(json, &limits).is_err(), "{json}");
    }
}

#[test]
fn xstate_untrusted_refuses_charts_over_the_limits() {
    let four = r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"b"}},"b":{"on":{"GO":"c"}},"c":{"on":{"GO":"d"}},"d":{"type":"final"}}}"#;
    let limits = InputLimits::default().with_max_states(3);
    let err = refused(
        parse_xstate_untrusted(four, &limits),
        "LimitExceeded::States",
    );
    assert!(
        matches!(
            err,
            ScxmlError::LimitExceeded {
                limit: 3,
                actual: 4,
                ..
            }
        ),
        "{err:?}"
    );
    parse_xstate_untrusted(four, &InputLimits::default()).unwrap();

    let nested = r#"{"id":"m","initial":"a","states":{"a":{"initial":"b","states":{"b":{"initial":"c","states":{"c":{"initial":"d","states":{"d":{"type":"final"}}}}}}}}}"#;
    let limits = InputLimits::default().with_max_depth(Depth::new(2).unwrap());
    let err = parse_xstate_untrusted(nested, &limits).unwrap_err();
    assert!(
        matches!(&err, ScxmlError::DepthLimitExceeded { state, limit: 2 } if state == "d"),
        "{err:?}"
    );
    parse_xstate_untrusted(nested, &InputLimits::default()).unwrap();
}

/// XState enters a history node without a target through its parent's initial,
/// so a machine whose initial is that node, or another, enters a history node
/// as a state; the readers refuse it.
#[test]
fn a_history_state_that_would_enter_a_history_state_is_not_written() {
    for initial in ["h", "g"] {
        let mut g = State::history("g", HistoryKind::Shallow);
        g.transitions.push(Transition::eventless("a"));
        let h = State::history("h", HistoryKind::Shallow);
        let p = State::compound("p", initial, vec![State::atomic("a"), g, h]);
        let chart = Statechart::new("p", vec![p]);
        let err = refused(to_xstate(&chart), "XStateMismatch::HistoryDefault");
        assert!(
            matches!(&err, ScxmlError::XStateMismatch { state: Some(s), .. } if s == "h"),
            "{err:?}"
        );
    }
}

/// The lenient reader keeps a bare name that is no state's, for `validate`
/// to name; written as a target, it would give a machine that neither XState
/// nor a reader of this crate takes.
#[test]
fn a_target_that_names_no_state_is_not_written() {
    let json = r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":["a","nowhere"]}}}}"#;
    let chart = parse_xstate(json).unwrap();
    assert_eq!(
        to_xstate(&chart),
        Err(ScxmlError::UnknownTarget {
            state: "a".into(),
            transition: 1,
            target: "nowhere".into()
        })
    );
}

#[test]
fn xstate_untrusted_refuses_invalid_charts() {
    let json = r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"nowhere"}}}}"#;
    let err = parse_xstate_untrusted(json, &InputLimits::default()).unwrap_err();
    assert!(
        matches!(&err, ScxmlError::UnknownTarget { target, .. } if target == "nowhere"),
        "{err:?}"
    );
}

#[test]
fn xstate_untrusted_accepts_the_example_machines() {
    for name in [
        "document_lifecycle.xstate.json",
        "onboarding_approval.xstate.json",
    ] {
        let json = example(name);
        let chart = parse_xstate_untrusted(&json, &InputLimits::default())
            .unwrap_or_else(|e| panic!("{name}: {e}"));
        assert_eq!(chart, parse_xstate(&json).unwrap(), "{name}");
    }
}

#[test]
fn caller_built_value_nested_past_the_limit_is_refused() {
    let machine = |levels: usize| {
        let mut node = serde_json::json!({});
        for level in (0..levels - 1).rev() {
            let child = format!("s{}", level + 1);
            node = serde_json::json!({ "initial": child.clone(), "states": { child: node } });
        }
        serde_json::json!({ "id": "deep", "initial": "s0", "states": { "s0": node } })
    };
    // 100 state levels nest 201 levels of objects, within the nesting bound
    // of 300: the depth limit refuses them.
    let err = parse_xstate_value(machine(100)).unwrap_err();
    assert!(
        matches!(&err, ScxmlError::DepthLimitExceeded { limit, .. } if *limit == scxml::DEFAULT_MAX_DEPTH),
        "{err:?}"
    );
    // 200 state levels nest 401: the value is weighed whole before it is
    // read, so its nesting is refused first.
    let err = parse_xstate_value(machine(200)).unwrap_err();
    assert!(
        matches!(
            &err,
            ScxmlError::LimitExceeded {
                what: scxml::Limit::JsonNesting,
                limit: 300,
                actual: 301
            }
        ),
        "{err:?}"
    );
}

// ── Tests in a process of their own ────────────────────────────────────

/// The variable that names the one test a child process runs.
const ALONE: &str = "SCXML_XSTATE_TEST_ALONE";

/// Whether this process was started to run `test` alone. A test that may
/// overflow the stack runs only then, so that it cannot abort the other
/// tests.
fn alone(test: &str) -> bool {
    std::env::var(ALONE).as_deref() == Ok(test)
}

/// Run `test` of this binary in a process of its own, and fail with the
/// child's output when it fails there.
fn run_alone(test: &str) {
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            test,
            "--include-ignored",
            "--test-threads=1",
            "--nocapture",
        ])
        .env(ALONE, test)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{test} failed in a process of its own ({}):\n{}\n{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn json_of(chart: &Statechart) -> serde_json::Value {
    serde_json::from_str(&to_xstate(chart).unwrap_or_else(|e| panic!("{e}"))).unwrap()
}

fn untrusted(json: &str) -> scxml::Result<Statechart> {
    parse_xstate_untrusted(json, &InputLimits::default())
}

/// The gap of an `XStateMismatch`.
fn gap_of(err: &ScxmlError) -> Option<&scxml::XStateGap> {
    match err {
        ScxmlError::XStateMismatch { gap, .. } => Some(gap),
        _ => None,
    }
}

// ── The default entry of a compound state ──────────────────────────────

#[test]
fn export_writes_the_implicit_initial_of_a_compound_state() {
    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><state id="p"><state id="z"><transition event="GO" target="a"/></state><state id="a"><transition event="BACK" target="z"/></state></state></scxml>"#).unwrap();
    assert!(chart.states[0].initial.is_empty());
    let (value, back) = from_model(&chart);
    assert_eq!(value["states"]["p"]["initial"], "z", "{value}");
    let p = back.find_state("p").unwrap();
    assert_eq!(p.initial, ["z"]);
    let children: Vec<&str> = p.children.iter().map(|c| c.id.as_str()).collect();
    assert_eq!(children, ["z", "a"]);
}

// ── Delays ─────────────────────────────────────────────────────────────

#[test]
fn delays_are_exported_as_milliseconds() {
    let chart = parse_xstate(
        r#"{"id":"m","initial":"w","states":{"w":{"after":{"1000":"x","500":"y"}},"x":{"type":"final"},"y":{"type":"final"}}}"#,
    )
    .unwrap();
    let after = &json_of(&chart)["states"]["w"]["after"];
    assert_eq!(after["1000"], "#x", "{after}");
    assert_eq!(after["500"], "#y", "{after}");

    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="w"><state id="w"><transition delay="PT30M" target="x"/><transition delay="PT1.500S" target="x"/><transition delay="P1DT1H" target="x"/><transition delay="P1W" target="x"/></state><final id="x"/></scxml>"#).unwrap();
    let after = &json_of(&chart)["states"]["w"]["after"];
    let keys: Vec<&str> = after
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    for key in ["1800000", "1500", "90000000", "604800000"] {
        assert!(keys.contains(&key), "{key}: {after}");
    }
}

#[test]
fn delay_names_stay_names() {
    let json = r#"{"id":"m","initial":"w","states":{"w":{"after":{"short":"x","$slow":"x"}},"x":{"type":"final"}}}"#;
    let chart = roundtrip(json);
    let w = chart.find_state("w").unwrap();
    let delays: Vec<Option<&str>> = w.transitions.iter().map(|t| t.delay.as_deref()).collect();
    assert_eq!(delays, [Some("short"), Some("$slow")]);
    let after = &json_of(&chart)["states"]["w"]["after"];
    assert_eq!(after["short"], "#x", "{after}");
}

#[test]
fn delays_xstate_cannot_hold_are_refused_by_to_xstate() {
    for delay in ["P1M", "P1Y", "PT0.0005S", "1s", "P99999999999999999999D"] {
        let chart = Statechart::new(
            "w",
            vec![
                {
                    let mut s = State::atomic("w");
                    s.transitions = vec![Transition::eventless("x").with_delay(delay)];
                    s
                },
                State::final_state("x"),
            ],
        );
        let err = refused(to_xstate(&chart), "XStateMismatch::Delay");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::Delay { delay: d }) if d == delay),
            "{delay}: {err:?}"
        );
        assert_eq!(to_xstate_value(&chart).unwrap_err(), err, "{delay}");
    }
}

#[test]
fn after_keys_xstate_may_read_as_other_numbers_are_refused() {
    for key in [
        "1e3",
        "1000.5",
        " 5",
        "-5",
        "0x10",
        "Infinity",
        "",
        "99999999999999999999",
    ] {
        let json = format!(
            r#"{{"id":"m","initial":"w","states":{{"w":{{"after":{{"{key}":"x"}}}},"x":{{"type":"final"}}}}}}"#
        );
        let err = refused(parse_xstate(&json), "XStateMismatch::Delay");
        assert_eq!(
            pointer_of(&err),
            Some(format!("/states/w/after/{key}").as_str()),
            "{key}"
        );
        refused(untrusted(&json), "XStateMismatch::Delay");
    }
}

#[test]
fn after_keys_of_digits_are_their_milliseconds_whatever_their_spelling_and_order() {
    // XState reads digits with leading zeros as the same milliseconds, and
    // fires two delays of different durations by duration, whatever the
    // order of their keys: the importer keeps the text's order and the
    // exporter writes plain digits.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"after":{"2000":{"actions":["first"]},"01000":"b","007":{"actions":["early"]}}},"b":{"type":"final"}}}"#;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        let delays: Vec<&str> = chart.states[0]
            .transitions
            .iter()
            .map(|t| t.delay.as_deref().unwrap())
            .collect();
        assert_eq!(delays, ["PT2S", "PT1S", "PT0.007S"]);
        let after = &json_of(&chart)["states"]["a"]["after"];
        assert_eq!(after["1000"], "#b", "{after}");
        assert!(
            after["2000"].is_object() && after["7"].is_object(),
            "{after}"
        );
        assert_eq!(after.as_object().unwrap().len(), 3);
    }
    // Two keys of one duration share one event in XState, which then runs
    // the transition Object.keys lists first twice: refused in either order.
    for after in [
        r#"{"1000":"b","01000":"b"}"#,
        r#"{"01000":"b","1000":"b"}"#,
        r#"{"0":"b","00":"b"}"#,
    ] {
        let json = format!(
            r#"{{"id":"m","initial":"a","states":{{"a":{{"after":{after}}},"b":{{"type":"final"}}}}}}"#
        );
        for result in [parse_xstate(&json), untrusted(&json)] {
            refused(result, "XStateMismatch::DelayCollision");
        }
    }
    // The exporter never writes two keys of one duration: two spellings of
    // one duration in a chart go under one key, in the chart's order.
    let chart = Statechart::new(
        "a",
        vec![
            {
                let mut s = State::atomic("a");
                s.transitions = vec![
                    Transition::eventless("x")
                        .with_delay("PT1S")
                        .with_guard("g"),
                    Transition::eventless("y").with_delay("PT0.5S"),
                    Transition::eventless("y").with_delay("PT1.0S"),
                ];
                s
            },
            State::atomic("x"),
            State::atomic("y"),
        ],
    );
    let after = &json_of(&chart)["states"]["a"]["after"];
    assert_eq!(after.as_object().unwrap().len(), 2, "{after}");
    assert_eq!(
        after["1000"],
        serde_json::json!([{"target": "#x", "guard": "g"}, {"target": "#y"}])
    );
    assert_eq!(after["500"], "#y");
}

// ── Targets ────────────────────────────────────────────────────────────

#[test]
fn export_targets_name_states_by_id() {
    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><state id="p" initial="a"><state id="a"><transition event="OUT" target="q"/></state></state><state id="q"><transition event="IN" target="a"/></state></scxml>"#).unwrap();
    let value = json_of(&chart);
    assert_eq!(
        value["states"]["p"]["states"]["a"]["on"]["OUT.*"], "#q",
        "{value}"
    );
    assert_eq!(value["states"]["q"]["on"]["IN.*"], "#a", "{value}");
    for path in [&["p"][..], &["p", "a"], &["q"]] {
        let mut node = &value;
        for key in path {
            node = &node["states"][key];
        }
        assert_eq!(node["id"], *path.last().unwrap(), "{value}");
    }

    // The default of a history state is a reference by id as well.
    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><state id="p" initial="x"><history id="h" type="deep"><transition target="y"/></history><state id="x" initial="y"><state id="y"/></state></state></scxml>"#).unwrap();
    let value = json_of(&chart);
    assert_eq!(
        value["states"]["p"]["states"]["h"]["target"], "#y",
        "{value}"
    );
}

#[test]
fn export_escapes_the_dots_of_ids_in_targets() {
    // To be checked against XState itself: XState 5 splits "#a\.b" into the
    // one segment "a.b" and finds the node whose id is "a.b".
    let chart = Statechart::new(
        "a.b",
        vec![
            {
                let mut s = State::atomic("a.b");
                s.transitions = vec![Transition::new("GO", "c\\d")];
                s
            },
            {
                let mut s = State::atomic("c\\d");
                s.transitions = vec![Transition::new("BACK", "a.b")];
                s
            },
        ],
    );
    let (value, back) = from_model(&chart);
    assert_eq!(value["states"]["a.b"]["on"]["GO.*"], "#c\\\\d", "{value}");
    assert_eq!(value["states"]["c\\d"]["on"]["BACK.*"], "#a\\.b", "{value}");
    assert_eq!(back, chart);
}

/// The JSON of `roundtrip_parallel`: two regions that each hold the
/// states "empty" and "filled".
const REPEATED_NAMES: &str = r#"{
    "id": "form", "initial": "editing",
    "states": { "editing": { "type": "parallel", "states": {
        "name": { "initial": "empty", "states": {
            "empty": { "on": { "TYPE": "filled" } }, "filled": { "type": "final" } } },
        "email": { "initial": "empty", "states": {
            "empty": { "on": { "TYPE": "filled" } }, "filled": { "type": "final" } } }
    } } }
}"#;

#[test]
fn repeated_state_names_get_distinct_ids() {
    for chart in [
        parse_xstate(REPEATED_NAMES).unwrap(),
        untrusted(REPEATED_NAMES).unwrap(),
    ] {
        scxml::validate(&chart).unwrap();
        for region in ["name", "email"] {
            let empty = chart
                .find_state(&format!("editing.{region}.empty"))
                .unwrap();
            assert_eq!(
                empty.transitions[0].targets,
                [format!("editing.{region}.filled")]
            );
            let r = chart.find_state(region).unwrap();
            assert_eq!(r.initial, [format!("editing.{region}.empty").as_str()]);
        }
    }
}

#[test]
fn bare_targets_resolve_among_the_siblings_first() {
    // Inside p, "b" names p's child b, not the top-level b.
    let json = r##"{"id":"m","initial":"p","states":{"p":{"initial":"x","states":{"x":{"on":{"GO":"b"}},"b":{"on":{"OUT":"#m.b"}}}},"b":{"on":{"BACK":"p"}}}}"##;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        let x = chart.find_state("x").unwrap();
        assert_eq!(x.transitions[0].targets, ["p.b"]);
        assert!(chart.find_state("b").is_some());
    }
}

#[test]
fn xstate_references_resolve_as_xstate_resolves_them() {
    let json = r##"{"id":"m","initial":"p","states":{
        "p":{"initial":"a","on":{"DOWN":".c.d"},"states":{
            "a":{"id":"first","on":{"SIDE":"c.d","HOME":"#m.q"}},
            "c":{"initial":"d","states":{"d":{"on":{"UP":"#first"}}}}}},
        "q":{"on":{"BACK":"#first"}}}}"##;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        let targets = |state: &str| -> Vec<Vec<String>> {
            chart
                .find_state(state)
                .unwrap()
                .transitions
                .iter()
                .map(|t| t.targets.iter().map(|x| x.to_string()).collect())
                .collect()
        };
        assert_eq!(targets("a"), [vec!["d"], vec!["q"]]);
        assert_eq!(targets("d"), [vec!["a"]]);
        assert_eq!(targets("q"), [vec!["a"]]);
        let p = chart.find_state("p").unwrap();
        assert_eq!(p.transitions[0].targets, ["d"]);
        assert_eq!(p.transitions[0].transition_type, TransitionType::Internal);
    }
}

#[test]
fn a_bare_target_outside_the_siblings_is_read_by_id_only_by_the_lenient_entry() {
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"x","states":{"x":{"on":{"GO":"b"}}}},"b":{"on":{"BACK":"p"}}}}"#;
    let chart = parse_xstate(json).unwrap();
    assert_eq!(chart.find_state("x").unwrap().transitions[0].targets, ["b"]);
    let err = untrusted(json).unwrap_err();
    assert!(
        matches!(&err, ScxmlError::UnknownTarget { target, .. } if target == "b"),
        "{err:?}"
    );

    // A target with "#" or "." that names no state is refused by both.
    for target in ["#nowhere", ".nowhere"] {
        let json =
            format!(r#"{{"id":"m","initial":"a","states":{{"a":{{"on":{{"GO":"{target}"}}}}}}}}"#);
        assert!(
            matches!(parse_xstate(&json), Err(ScxmlError::UnknownTarget { .. })),
            "{target}"
        );
        assert!(
            matches!(untrusted(&json), Err(ScxmlError::UnknownTarget { .. })),
            "{target}"
        );
    }

    // A bare name that is the key of two states is refused, not merged.
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"x","states":{"x":{}}},"q":{"initial":"x","states":{"x":{}}},"r":{"on":{"GO":"x"}}}}"#;
    let err = refused(parse_xstate(json), "UnknownTarget");
    assert!(
        matches!(&err, ScxmlError::UnknownTarget { state, target, .. } if state == "r" && target == "x"),
        "{err:?}"
    );
}

// ── The default of a history state ─────────────────────────────────────

#[test]
fn a_history_default_outside_its_parent_is_refused() {
    let outside = r##"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{"on":{"H":{"target":"hist","reenter":true},"Q":"#m.q"}},"hist":{"type":"history","target":"q"}}},"q":{"on":{"BACK":"#m.p.a"}}}}"##;
    let grandchild = r##"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{"on":{"H":{"target":"hist","reenter":true}}},"c":{"initial":"d","states":{"d":{"on":{"UP":"#m.p.a"}}}},"hist":{"type":"history","history":"shallow","target":"c.d"}}}}}"##;
    // A bare name that is no state below the parent is read as a chart id by
    // the lenient entries only; the strict entry resolves it from the parent,
    // as XState does, and finds nothing.
    for result in [
        parse_xstate(outside),
        parse_xstate_value(serde_json::from_str(outside).unwrap()),
    ] {
        assert_eq!(
            result.unwrap_err(),
            ScxmlError::HistoryTargetOutsideParent {
                state: "hist".into(),
                target: "q".into()
            }
        );
    }
    let err = untrusted(outside).unwrap_err();
    assert!(
        matches!(&err, ScxmlError::UnknownTarget { state, target, .. } if state == "hist" && target == "q"),
        "{err:?}"
    );
    let outside_by_id = outside.replace(r#""target":"q""#, r##""target":"#m.q""##);
    for (json, target) in [(outside_by_id.as_str(), "#m.q"), (grandchild, "c.d")] {
        let value: serde_json::Value = serde_json::from_str(json).unwrap();
        for result in [
            untrusted(json),
            parse_xstate(json),
            parse_xstate_value(value),
        ] {
            assert_eq!(
                result.unwrap_err(),
                ScxmlError::HistoryTargetOutsideParent {
                    state: "hist".into(),
                    target: target.into()
                },
                "{json}"
            );
        }
    }
    let inside = outside.replace(r#""target":"q""#, r#""target":"a""#);
    untrusted(&inside).unwrap();
    let deep = grandchild.replace(r#""history":"shallow""#, r#""history":"deep""#);
    let chart = untrusted(&deep).unwrap();
    assert_eq!(
        chart.find_state("hist").unwrap().transitions[0].targets,
        ["d"]
    );
}

/// A history default that names no target is refused by the writers as
/// `HistoryTransitionWithoutTarget`, as `validate` and `to_xml` refuse it,
/// with or without content.
#[test]
fn a_history_default_without_a_target_is_refused_by_the_writers() {
    for actions in [Vec::new(), vec![Action::raise("e")]] {
        let mut h = State::history("h", HistoryKind::Deep);
        let mut default = Transition::eventless("x");
        default.targets.clear();
        default.actions = actions;
        h.transitions.push(default);
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("go", "h"));
        let chart = Statechart::new("p", vec![State::compound("p", "x", vec![x, h])]);
        let expected = ScxmlError::HistoryTransitionWithoutTarget("h".into());
        assert_eq!(scxml::validate(&chart), Err(expected.clone()));
        assert_eq!(to_xstate(&chart), Err(expected.clone()));
        assert_eq!(to_xstate_value(&chart), Err(expected));
    }
}

// ── What the exporter cannot carry ─────────────────────────────────────

#[test]
fn several_targets_survive_the_round_trip() {
    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s"><state id="s"><transition event="GO" target="a2 b2"/></state><parallel id="p"><state id="a" initial="a1"><state id="a1"/><state id="a2"/></state><state id="b" initial="b1"><state id="b1"/><state id="b2"/></state></parallel></scxml>"#).unwrap();
    let (value, back) = from_model(&chart);
    assert_eq!(
        value["states"]["s"]["on"]["GO.*"]["target"],
        serde_json::json!(["#a2", "#b2"])
    );
    assert_eq!(
        back.find_state("s").unwrap().transitions[0].targets,
        ["a2", "b2"]
    );
}

#[test]
fn custom_action_params_survive_the_round_trip() {
    let notify = Action {
        kind: ActionKind::Custom {
            name: "notify".into(),
            params: vec![
                ("channel".into(), "ops".into()),
                ("after".into(), "5".into()),
            ],
        },
    };
    let chart = Statechart::new(
        "s",
        vec![{
            let mut s = State::atomic("s");
            s.on_entry = vec![notify.clone()];
            s
        }],
    );
    let (value, back) = from_model(&chart);
    assert_eq!(
        value["states"]["s"]["entry"][0],
        serde_json::json!({ "type": "notify", "params": { "channel": "ops", "after": "5" } })
    );
    assert_eq!(back.find_state("s").unwrap().on_entry, [notify]);

    // From XState: string params as written, other values as their JSON text.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"entry":[{"type":"notify","params":{"channel":"ops","by":1,"to":{"x":[true]}}}]}}}"#;
    let chart = parse_xstate(json).unwrap();
    let Some(ActionKind::Custom { params, .. }) = chart.states[0].on_entry.first().map(|a| &a.kind)
    else {
        panic!("{chart:?}");
    };
    let params: Vec<(&str, &str)> = params
        .iter()
        .map(|(k, v)| (k.as_str(), v.as_str()))
        .collect();
    assert_eq!(
        params,
        [("channel", "ops"), ("by", "1"), ("to", r#"{"x":[true]}"#)]
    );
    let entry = &json_of(&chart)["states"]["a"]["entry"][0];
    assert_eq!(entry["params"]["channel"], "ops", "{entry}");

    // Params of another type: read as one param named `params` with the
    // value's JSON text by the lenient entries, refused by the strict one.
    let json =
        r#"{"id":"m","initial":"a","states":{"a":{"entry":[{"type":"notify","params":5}]}}}"#;
    let chart = parse_xstate(json).unwrap();
    assert_eq!(
        chart.states[0].on_entry[0].kind,
        ActionKind::Custom {
            name: "notify".into(),
            params: vec![("params".into(), "5".into())]
        }
    );
    let err = refused(untrusted(json), "InvalidValue");
    assert_eq!(pointer_of(&err), Some("/states/a/entry/0/params"));
}

#[test]
fn internal_transitions_survive_the_round_trip() {
    let chart = Statechart::new(
        "p",
        vec![{
            let mut s = State::compound("p", "a", vec![State::atomic("a"), State::atomic("b")]);
            s.transitions = vec![Transition::new("GO", "b").internal()];
            s
        }],
    );
    let (value, back) = from_model(&chart);
    assert_eq!(value["states"]["p"]["on"]["GO.*"], "#b", "{value}");
    assert_eq!(back, chart);
}

#[test]
fn to_xstate_refuses_what_xstate_json_cannot_carry() {
    let base = || Statechart::new("s", vec![State::atomic("s"), State::final_state("x")]);
    let with_transition = |t: Transition| {
        let mut chart = base();
        chart.states[0].transitions.push(t);
        chart
    };
    let with_entry = |kind: ActionKind| {
        let mut chart = base();
        chart.states[0].on_entry.push(Action { kind });
        chart
    };
    let with_data = |item: DataItem| base().with_datamodel(DataModel { items: vec![item] });
    let data = |expr: Option<&str>, src: Option<&str>| DataItem {
        id: "n".into(),
        value: expr
            .map(|e| scxml::DataValue::Expr(e.into()))
            .or_else(|| src.map(|s| scxml::DataValue::Src(s.into()))),
    };
    let cases: Vec<(&str, Statechart)> = vec![
        (
            "XStateMismatch::EventWithDelay",
            with_transition(Transition::new("E", "x").with_delay("PT1S")),
        ),
        (
            "XStateMismatch::Quorum",
            with_transition(Transition::new("E", "x").with_quorum(2)),
        ),
        (
            "XStateMismatch::RepeatedParam",
            with_entry(ActionKind::Custom {
                name: "n".into(),
                params: vec![("k".into(), "1".into()), ("k".into(), "2".into())],
            }),
        ),
        (
            "XStateMismatch::ReservedAction",
            with_entry(ActionKind::Custom {
                name: "scxml.mine".into(),
                params: vec![],
            }),
        ),
        (
            "XStateMismatch::DataValue",
            with_data(data(Some("count + 1"), None)),
        ),
        (
            "XStateMismatch::DataValue",
            with_data(data(Some("null"), None)),
        ),
        (
            "XStateMismatch::DataSrc",
            with_data(data(None, Some("data.json"))),
        ),
        ("DuplicateId", {
            base().with_datamodel(DataModel {
                items: vec![DataItem::with_expr("n", "1"), DataItem::with_expr("n", "2")],
            })
        }),
        ("XStateMismatch::ChartAttribute", {
            let mut chart = base();
            chart.binding = scxml::Binding::Late;
            chart
        }),
        ("XStateMismatch::ChartAttribute", {
            let mut chart = base();
            chart.version = "2.0".into();
            chart
        }),
        ("XStateMismatch::ChartAttribute", {
            let mut chart = base();
            chart.xmlns = "urn:other".into();
            chart
        }),
        ("XStateMismatch::Initial", {
            let mut chart = base();
            chart.initial = vec!["deep".into()];
            chart
        }),
        ("InitialNotAllowed", {
            let mut chart = base();
            chart.states[0].initial = vec!["x".into()];
            chart
        }),
        ("InitialNotAllowed", {
            let mut chart = base();
            chart.states[0].initial_actions.push(Action::raise("x"));
            chart
        }),
        ("XStateMismatch::Initial", {
            let mut chart = base();
            chart.states[0] = State::compound(
                "s",
                "y",
                vec![State::compound("c", "y", vec![State::atomic("y")])],
            );
            chart
        }),
        ("DuplicateStateId", {
            let mut chart = base();
            chart.states[1] = State::atomic("s");
            chart
        }),
    ];
    for (name, chart) in cases {
        let err = refused(to_xstate(&chart), name);
        assert_eq!(to_xstate_value(&chart).unwrap_err(), err, "{name}");
    }
}

#[test]
fn to_xstate_value_refuses_what_to_xstate_refuses() {
    // One chart for each loss the value form had: both writers refuse it,
    // with the same error.
    let base = || Statechart::new("s", vec![State::atomic("s"), State::final_state("x")]);
    let with_transition = |t: Transition| {
        let mut chart = base();
        chart.states[0].transitions.push(t);
        chart
    };
    let deep = || {
        let mut node = State::atomic(format!("s{}", scxml::DEFAULT_MAX_DEPTH + 1));
        for level in (0..=scxml::DEFAULT_MAX_DEPTH).rev() {
            let id = format!("s{level}");
            let child = node.id.clone();
            node = State::compound(id, child, vec![node]);
        }
        Statechart::new("s0", vec![node])
    };
    let cases: Vec<(&str, Statechart)> = vec![
        (
            "XStateMismatch::EventWithDelay",
            with_transition(Transition::new("E", "x").with_delay("PT1S")),
        ),
        (
            "XStateMismatch::Quorum",
            with_transition(Transition::new("E", "x").with_quorum(2)),
        ),
        (
            "XStateMismatch::Delay",
            with_transition(Transition::eventless("x").with_delay("P1M")),
        ),
        ("XStateMismatch::RepeatedParam", {
            let mut chart = base();
            chart.states[0].on_entry.push(Action {
                kind: ActionKind::Custom {
                    name: "n".into(),
                    params: vec![("k".into(), "1".into()), ("k".into(), "2".into())],
                },
            });
            chart
        }),
        (
            "XStateMismatch::DataSrc",
            base().with_datamodel(DataModel {
                items: vec![DataItem {
                    id: "n".into(),
                    value: Some(scxml::DataValue::Src("data.json".into())),
                }],
            }),
        ),
        (
            "XStateMismatch::DataValue",
            base().with_datamodel(DataModel {
                items: vec![DataItem::with_expr("n", "count + 1")],
            }),
        ),
        (
            "XStateMismatch::DataValue",
            base().with_datamodel(DataModel {
                items: vec![DataItem::with_expr("n", "null")],
            }),
        ),
        (
            "DuplicateId",
            base().with_datamodel(DataModel {
                items: vec![DataItem::with_expr("n", "1"), DataItem::with_expr("n", "2")],
            }),
        ),
        ("XStateMismatch::Initial", {
            let mut chart = base();
            chart.initial = vec!["deep".into()];
            chart
        }),
        ("XStateMismatch::Initial", {
            let mut chart = base();
            chart.states[0] = State::compound(
                "s",
                "y",
                vec![State::compound("c", "y", vec![State::atomic("y")])],
            );
            chart
        }),
        ("InitialNotAllowed", {
            let mut chart = base();
            chart.states[0].initial = vec!["x".into()];
            chart
        }),
        ("XStateMismatch::ChartAttribute", {
            let mut chart = base();
            chart.binding = scxml::Binding::Late;
            chart
        }),
        ("DuplicateStateId", {
            let mut chart = base();
            chart.states[1] = State::atomic("s");
            chart
        }),
        ("DepthLimitExceeded", deep()),
        ("XStateMismatch::Initial", {
            let mut chart = base();
            chart.initial = vec!["s".into(), "x".into()];
            chart
        }),
    ];
    for (name, chart) in cases {
        let err = refused(to_xstate_value(&chart), name);
        assert_eq!(to_xstate(&chart).unwrap_err(), err, "{name}");
    }
    // The actions inside an if and a foreach are written, and read back.
    let mut chart = base();
    chart.states[0].on_entry = vec![
        Action {
            kind: ActionKind::If {
                cond: "ok".into(),
                actions: vec![Action::raise("A")],
                else_ifs: vec![],
                else_actions: None,
            },
        },
        Action {
            kind: ActionKind::Foreach {
                array: "xs".into(),
                item: "x".into(),
                index: None,
                actions: vec![Action::raise("A")],
            },
        },
    ];
    let value = to_xstate_value(&chart).unwrap();
    assert_eq!(
        parse_xstate_value(value).unwrap().states[0].on_entry,
        chart.states[0].on_entry
    );
}

// ── Nesting of the whole value ─────────────────────────────────────────

fn object(entries: Vec<(&str, serde_json::Value)>) -> serde_json::Value {
    serde_json::Value::Object(
        entries
            .into_iter()
            .map(|(k, v)| (k.to_string(), v))
            .collect(),
    )
}

fn nested_array(levels: usize) -> serde_json::Value {
    let mut v = serde_json::Value::String("b".into());
    for _ in 0..levels {
        v = serde_json::Value::Array(vec![v]);
    }
    v
}

#[test]
fn values_nested_past_the_bound_are_refused() {
    run_alone("alone_values_nested_past_the_bound");
}

#[test]
#[ignore = "run in a process of its own by values_nested_past_the_bound_are_refused"]
fn alone_values_nested_past_the_bound() {
    if !alone("alone_values_nested_past_the_bound") {
        return;
    }
    // Every place a value may nest: under on, always and after, in the
    // params of an action, in context, and under a key nobody reads. The
    // 100,000 levels would overflow the stack when the value is dropped by
    // recursion; the importer takes it apart with a stack of its own.
    for levels in [2_000, 100_000] {
        // Built by hand: json! would pass the nested value through
        // serde_json::to_value, which recurses.
        let deep = || nested_array(levels);
        let s = |text: &str| serde_json::Value::String(text.into());
        let places: Vec<serde_json::Value> = vec![
            object(vec![
                ("initial", s("a")),
                (
                    "states",
                    object(vec![
                        ("a", object(vec![("on", object(vec![("E", deep())]))])),
                        ("b", object(vec![])),
                    ]),
                ),
            ]),
            object(vec![
                ("initial", s("a")),
                (
                    "states",
                    object(vec![
                        ("a", object(vec![("always", deep())])),
                        ("b", object(vec![])),
                    ]),
                ),
            ]),
            object(vec![
                ("initial", s("a")),
                (
                    "states",
                    object(vec![
                        ("a", object(vec![("after", object(vec![("5", deep())]))])),
                        ("b", object(vec![])),
                    ]),
                ),
            ]),
            object(vec![
                ("initial", s("a")),
                (
                    "states",
                    object(vec![(
                        "a",
                        object(vec![(
                            "entry",
                            serde_json::Value::Array(vec![object(vec![
                                ("type", s("t")),
                                ("params", object(vec![("p", deep())])),
                            ])]),
                        )]),
                    )]),
                ),
            ]),
            object(vec![
                ("initial", s("a")),
                ("context", object(vec![("c", deep())])),
                ("states", object(vec![("a", object(vec![]))])),
            ]),
            object(vec![
                ("initial", s("a")),
                ("meta", deep()),
                ("states", object(vec![("a", object(vec![]))])),
            ]),
        ];
        for machine in places {
            let err = refused(parse_xstate_value(machine), "LimitExceeded::JsonNesting");
            assert!(
                matches!(
                    err,
                    ScxmlError::LimitExceeded {
                        limit: 300,
                        actual: 301,
                        ..
                    }
                ),
                "{err:?}"
            );
        }
    }
}

#[test]
fn a_lowered_depth_limit_bounds_every_entry() {
    // The depth limit is the caller's: the untrusted entry takes it from its
    // limits, and the other entries keep DEFAULT_MAX_DEPTH.
    let limits = InputLimits::default().with_max_depth(Depth::new(2).unwrap());
    let json = r#"{"id":"m","initial":"a","states":{"a":{"initial":"b","states":{"b":{"initial":"c","states":{"c":{"initial":"d","states":{"d":{}}}}}}}}}"#;
    let err = parse_xstate_untrusted(json, &limits).unwrap_err();
    assert!(
        matches!(&err, ScxmlError::DepthLimitExceeded { state, limit: 2 } if state == "d"),
        "{err:?}"
    );
    assert!(parse_xstate(json).is_ok());
    let value: serde_json::Value = serde_json::from_str(json).unwrap();
    assert!(parse_xstate_value(value).is_ok());
    // Nesting outside the states is bounded too: twice the limit plus 172.
    let deep = format!(
        r#"{{"id":"m","initial":"a","states":{{"a":{{"on":{{"E":{}"b"{}}}}}}}}}"#,
        "[".repeat(180),
        "]".repeat(180)
    );
    let err = refused(
        parse_xstate_untrusted(&deep, &limits),
        "LimitExceeded::JsonNesting",
    );
    assert!(
        matches!(
            err,
            ScxmlError::LimitExceeded {
                limit: 176,
                actual: 177,
                ..
            }
        ),
        "{err:?}"
    );
    let shallow = deep
        .replace(&"[".repeat(180), &"[".repeat(160))
        .replace(&"]".repeat(180), &"]".repeat(160));
    assert_ne!(
        refusal_name(&parse_xstate_untrusted(&shallow, &limits).unwrap_err()),
        "LimitExceeded::JsonNesting"
    );
}

// ── Repeated keys ──────────────────────────────────────────────────────

#[test]
fn repeated_json_keys_are_refused_by_both_entries() {
    for (key, json) in [
        (
            "initial",
            r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"b"}},"b":{"on":{"BACK":"a"}}},"initial":"b"}"#,
        ),
        (
            "on",
            r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"b"},"on":{}},"b":{"on":{"BACK":"a"}}}}"#,
        ),
        (
            "GO",
            r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"b","GO":"a"}},"b":{"on":{"BACK":"a"}}}}"#,
        ),
        (
            "b",
            r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"b"}},"b":{"on":{"BACK":"a"}},"b":{}}}"#,
        ),
    ] {
        for result in [parse_xstate(json), untrusted(json)] {
            let err = refused(result, "XState");
            let text = err.to_string();
            assert!(
                text.contains(key) && text.contains("repeated"),
                "{key}: {text}"
            );
        }
    }
}

// ── The strict reading ─────────────────────────────────────────────────

#[test]
fn keys_a_history_state_never_runs_are_refused_by_the_strict_entry() {
    let witness = r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{"on":{"H":"hist"}},"hist":{"type":"history","on":{"NEVER":"ghost"}},"ghost":{"on":{"X":"a"}}}}}}"#;
    let err = refused(untrusted(witness), "UnexpectedKey");
    assert!(
        matches!(&err, ScxmlError::UnexpectedKey { pointer, key } if pointer == "/states/p/states/hist" && key == "on"),
        "{err:?}"
    );
    for (key, node) in [
        (
            "after",
            r#"{"type":"history","target":"a","after":{"5":"a"}}"#,
        ),
        ("entry", r#"{"type":"history","target":"a","entry":["x"]}"#),
        ("exit", r#"{"type":"history","target":"a","exit":["x"]}"#),
        (
            "always",
            r#"{"type":"history","always":{"target":"a","guard":"g"}}"#,
        ),
        ("always", r#"{"type":"history","target":"a","always":"a"}"#),
    ] {
        let json = format!(
            r#"{{"id":"m","initial":"p","states":{{"p":{{"initial":"a","states":{{"a":{{"on":{{"H":"hist"}}}},"hist":{node}}}}}}}}}"#
        );
        let err = untrusted(&json).unwrap_err();
        match key {
            "entry" | "exit" => {
                assert_eq!(err, ScxmlError::HistoryHasActions("hist".into()), "{key}");
            }
            _ => assert!(
                matches!(&err, ScxmlError::UnexpectedKey { key: k, .. } if k == key),
                "{key}: {err:?}"
            ),
        }
    }

    // A history default with actions has no XState form: XState never runs
    // a history node's transitions. Both writers refuse it.
    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><state id="p" initial="a"><state id="a"><transition event="H" target="h"/></state><history id="h"><transition target="a"><raise event="x"/></transition></history></state></scxml>"#).unwrap();
    let err = refused(to_xstate(&chart), "XStateMismatch::HistoryDefault");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::HistoryDefault { state }) if state == "h"),
        "{err:?}"
    );
    assert_eq!(to_xstate_value(&chart).unwrap_err(), err);
}

#[test]
fn history_keys_on_other_states_are_refused_by_the_strict_entry() {
    for (key, json) in [
        (
            "target",
            r#"{"id":"m","initial":"a","states":{"a":{"target":"b","on":{"GO":"b"}},"b":{"type":"final"}}}"#,
        ),
        (
            "history",
            r#"{"id":"m","initial":"a","states":{"a":{"history":"deep","initial":"x","states":{"x":{"on":{"GO":"b"}}}},"b":{"type":"final"}}}"#,
        ),
    ] {
        parse_xstate(json).unwrap();
        let err = refused(untrusted(json), "UnexpectedKey");
        assert!(
            matches!(&err, ScxmlError::UnexpectedKey { pointer, key: k } if pointer == "/states/a" && k == key),
            "{key}: {err:?}"
        );
    }
}

#[test]
fn structural_keys_the_importer_would_drop_are_refused_by_the_strict_entry() {
    for (key, json) in [
        (
            "states",
            r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"b"}},"b":{"type":"final","states":{"inner":{"on":{"X":"a"}}}}}}"#,
        ),
        (
            "initial",
            r#"{"id":"m","initial":"a","states":{"a":{"initial":"nowhere"}}}"#,
        ),
        (
            "states",
            r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{},"h":{"type":"history","target":"a","states":{"x":{}}}}}}}"#,
        ),
        (
            "initial",
            r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","initial":"q","states":{"q":{},"r":{}}}}}"#,
        ),
    ] {
        // States under a final or history state are refused by both entries;
        // an initial where it is not read is dropped by the lenient ones.
        if key == "states" {
            refused(parse_xstate(json), "ChildrenNotAllowed");
            refused(untrusted(json), "ChildrenNotAllowed");
        } else {
            parse_xstate(json).unwrap();
            refused(untrusted(json), "InitialNotAllowed");
        }
    }
}

#[test]
fn machine_keys_are_read_through_a_state_of_their_own() {
    for (key, extra) in [
        ("on", r#""on":{"X":".a"}"#),
        ("always", r#""always":{"actions":["tick"],"guard":"g"}"#),
        ("after", r#""after":{"5":{"actions":["late"]}}"#),
        ("entry", r#""entry":["x"]"#),
        ("exit", r#""exit":"x""#),
        ("initial", r#""initial":{"target":"a","actions":["first"]}"#),
    ] {
        let json = if key == "initial" {
            format!(
                r#"{{"id":"m",{extra},"states":{{"a":{{"on":{{"GO":"b"}}}},"b":{{"on":{{"GO":"a"}}}}}}}}"#
            )
        } else {
            format!(
                r#"{{"id":"m","initial":"a",{extra},"states":{{"a":{{"on":{{"GO":"b"}}}},"b":{{"on":{{"GO":"a"}}}}}}}}"#
            )
        };
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        for chart in [
            parse_xstate(&json).unwrap(),
            parse_xstate_value(value).unwrap(),
        ] {
            assert_eq!(chart.name, None, "{key}");
            assert_eq!(chart.initial, ["m"], "{key}");
            let [root] = chart.states.as_slice() else {
                panic!("{key}: {chart:?}");
            };
            assert_eq!(root.id, "m");
            assert_eq!(root.kind, StateKind::Compound);
            assert_eq!(root.initial, ["a"]);
            let children: Vec<&str> = root.children.iter().map(|c| c.id.as_str()).collect();
            assert_eq!(children, ["a", "b"], "{key}");
            // The exported machine reads back equal.
            let back = parse_xstate(&to_xstate(&chart).unwrap()).unwrap();
            assert_eq!(back, chart, "{key}");
        }
    }
    // A parallel machine enters every region.
    let json =
        r#"{"id":"m","type":"parallel","states":{"a":{"on":{"GO":"a"}},"b":{"on":{"GO":"b"}}}}"#;
    let chart = parse_xstate(json).unwrap();
    assert_eq!(chart.states[0].kind, StateKind::Parallel);
    assert_eq!(chart.states[0].children.len(), 2);
    assert_eq!(parse_xstate(&to_xstate(&chart).unwrap()).unwrap(), chart);
    // `#m` names the state of the machine's keys; a bare target of the
    // machine's own transitions is refused, as XState refuses it.
    let json = r##"{"id":"m","initial":"a","on":{"R":{"target":"#m","reenter":true}},"states":{"a":{"on":{"GO":"b"}},"b":{}}}"##;
    let chart = parse_xstate(json).unwrap();
    assert_eq!(chart.states[0].transitions[0].targets, ["m"]);
    let json = r#"{"id":"m","initial":"a","on":{"R":"a"},"states":{"a":{},"b":{}}}"#;
    refused(parse_xstate(json), "UnknownTarget");
    // Empty machine keys are no keys.
    let empty = r#"{"id":"m","initial":"a","on":{},"always":[],"after":{},"entry":[],"exit":[],"history":null,"type":"compound","states":{"a":{}}}"#;
    assert_eq!(parse_xstate(empty).unwrap().states[0].id, "a");
}

#[test]
fn machine_keys_without_a_form_are_refused() {
    for (extra, name, pointer) in [
        (r#""type":"final""#, "InvalidValue", "/type"),
        (r#""history":"deep""#, "UnexpectedKey", ""),
        (r#""target":"a""#, "UnexpectedKey", ""),
        (r#""onDone":"a""#, "UnexpectedKey", ""),
        (r#""context":[1,2]"#, "InvalidValue", "/context"),
        // XState finishes the machine at a final state at its top, where the
        // chart's state of the machine's keys only completes.
        (r#""entry":["x"]"#, "UnexpectedKey", ""),
    ] {
        let json = format!(
            r#"{{"id":"m","initial":"a",{extra},"states":{{"a":{{"on":{{"GO":"f"}}}},"f":{{"type":"final"}}}}}}"#
        );
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        for result in [
            parse_xstate(&json),
            parse_xstate_value(value),
            untrusted(&json),
        ] {
            let err = refused(result, name);
            assert_eq!(pointer_of(&err), Some(pointer), "{extra}");
        }
    }
}

#[test]
fn params_that_are_not_an_object() {
    for (params, text) in [("3", "3"), ("[1]", "[1]"), (r#""x""#, r#""x""#)] {
        let json = format!(
            r#"{{"id":"m","initial":"a","states":{{"a":{{"entry":[{{"type":"notify","params":{params}}}]}}}}}}"#
        );
        let chart = parse_xstate(&json).unwrap();
        assert_eq!(
            chart.states[0].on_entry,
            [Action {
                kind: ActionKind::Custom {
                    name: "notify".into(),
                    params: vec![("params".into(), text.into())],
                },
            }]
        );
        let err = refused(untrusted(&json), "InvalidValue");
        assert_eq!(pointer_of(&err), Some("/states/a/entry/0/params"));
    }
}
#[test]
fn the_lenient_entries_ignore_target_on_states_that_are_not_history_states() {
    let json = r#"{"id":"m","initial":"a","states":{"a":{"target":["b"],"on":{"GO":"b"}},"b":{"type":"final"}}}"#;
    let value: serde_json::Value = serde_json::from_str(json).unwrap();
    for chart in [
        parse_xstate(json).unwrap(),
        parse_xstate_value(value).unwrap(),
    ] {
        assert_eq!(chart.states.len(), 2);
        assert_eq!(chart.states[0].transitions[0].targets, ["b"]);
    }
    // A history default may be several states; an object is not a target.
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{"on":{"H":{"target":"h","reenter":true}}},"b":{},"h":{"type":"history","target":{"b":"x"}}}}}}"#;
    let err = refused(parse_xstate(json), "InvalidValue");
    assert_eq!(pointer_of(&err), Some("/states/p/states/h/target"));
}

// ── Order ──────────────────────────────────────────────────────────────

#[test]
fn transitions_and_states_keep_the_document_order() {
    let ordered = r#"{"id":"m","initial":"s","states":{"s":{"on":{"c":"y","a.b":"x"}},"x":{"on":{"z":"s"}},"y":{"on":{"z":"s"}}}}"#;
    let chart = parse_xstate(ordered).unwrap();
    let s = chart.find_state("s").unwrap();
    assert_eq!(s.transitions[0].event.as_deref(), Some("a.b"));
    assert_eq!(s.transitions[1].event.as_deref(), Some("c"));
    let json = r#"{"id":"m","initial":"s","states":{"s":{"on":{"a":"y","a.b":"x"}},"x":{"on":{"z":"s"}},"y":{"on":{"z":"s"}}}}"#;
    // The exact key "a" would match "a.b" too once it is SCXML: the strict
    // entry refuses it, and so do the lenient ones.
    for result in [untrusted(json), parse_xstate(json)] {
        let err = refused(result, "XStateMismatch::MatchOrder");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::MatchOrder { first, second }) if first == "a" && second == "a.b"),
            "{err:?}"
        );
    }
    // An exact key beside "*" reads as a descriptor that also takes the
    // events below it, which XState hands to "*": refused by every entry. A
    // wildcard key keeps its place before "*".
    let json = r#"{"id":"m","initial":"s","states":{"s":{"on":{"GO":"x","*":"y"}},"x":{},"y":{}}}"#;
    for result in [parse_xstate(json), untrusted(json)] {
        let err = refused(result, "XStateMismatch::MatchOrder");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::MatchOrder { first, second }) if first == "GO" && second == "*"),
            "{err:?}"
        );
    }
    let chart = parse_xstate(
        r#"{"id":"m","initial":"s","states":{"s":{"on":{"GO.*":"x","*":"y"}},"x":{},"y":{}}}"#,
    )
    .unwrap();
    let events: Vec<_> = chart.states[0]
        .transitions
        .iter()
        .map(|t| t.event.as_deref())
        .collect();
    assert_eq!(events, [Some("GO"), Some("*")]);

    let chart = parse_xstate(
        r#"{"id":"m","initial":"z","states":{"z":{},"a":{}},"context":{"z":1,"a":2}}"#,
    )
    .unwrap();
    let states: Vec<&str> = chart.states.iter().map(|s| s.id.as_str()).collect();
    assert_eq!(states, ["z", "a"]);
    let items: Vec<&str> = chart
        .datamodel
        .items
        .iter()
        .map(|i| i.id.as_str())
        .collect();
    assert_eq!(items, ["z", "a"]);
}

#[test]
fn the_value_entry_reads_the_order_the_value_gives() {
    let json = r#"{"id":"m","initial":"z","states":{"z":{"on":{"GO":"a","AB":"z"}},"a":{}}}"#;
    let value: serde_json::Value = serde_json::from_str(json).unwrap();
    let chart = parse_xstate_value(value).unwrap();
    let states: Vec<&str> = chart.states.iter().map(|s| s.id.as_str()).collect();
    assert_eq!(states, ["a", "z"]);
}

#[test]
fn export_keeps_the_order_of_the_chart() {
    let chart = Statechart::new(
        "z",
        vec![
            {
                let mut s = State::atomic("z");
                s.transitions = vec![Transition::new("GO", "a"), Transition::new("AB", "a")];
                s
            },
            State::atomic("a"),
        ],
    )
    .with_datamodel(DataModel {
        items: vec![DataItem::with_expr("z", "1"), DataItem::with_expr("a", "2")],
    });
    let text = to_xstate(&chart).unwrap();
    let at = |needle: &str| {
        text.find(needle)
            .unwrap_or_else(|| panic!("{needle}: {text}"))
    };
    assert!(at("\"z\": {") < at("\"a\": {"), "{text}");
    assert!(at("\"GO.*\"") < at("\"AB.*\""), "{text}");
    assert!(at("\"z\": 1") < at("\"a\": 2"), "{text}");
    assert_eq!(parse_xstate(&text).unwrap(), chart);
}

// ── Self-transitions ───────────────────────────────────────────────────

#[test]
fn self_transitions_follow_xstate_reenter() {
    // To be checked against XState itself for the compound case: XState 5
    // exits p's active child and enters p's initial child, and runs neither
    // leaveP nor enterP.
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","entry":["enterP"],"exit":["leaveP"],"on":{"RESET":"p","AGAIN":{"target":"p","reenter":true},"GO":".b"},"states":{"a":{"on":{"N":"b","STAY":"a"}},"b":{"on":{"N":"a"}}}}}}"#;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        let p = chart.find_state("p").unwrap();
        let row = |event: &str| {
            p.transitions
                .iter()
                .find(|t| t.event.as_deref() == Some(event))
                .unwrap()
        };
        assert_eq!(row("RESET").targets, ["a"]);
        assert_eq!(row("RESET").transition_type, TransitionType::Internal);
        assert_eq!(row("AGAIN").targets, ["p"]);
        assert_eq!(row("AGAIN").transition_type, TransitionType::External);
        assert_eq!(row("GO").targets, ["b"]);
        assert_eq!(row("GO").transition_type, TransitionType::Internal);
        // An atomic state's own name: actions run, nothing is exited.
        let a = chart.find_state("a").unwrap();
        let stay = a
            .transitions
            .iter()
            .find(|t| t.event.as_deref() == Some("STAY"))
            .unwrap();
        assert!(stay.targets.is_empty());
    }

    // A parallel state that XState keeps has no SCXML form.
    let json = r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","on":{"R":"p"},"states":{"x":{},"y":{}}}}}"#;
    refused(parse_xstate(json), "XStateMismatch::NoReenter");

    // Export: an SCXML external self-transition re-enters.
    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s"><state id="s"><onentry><raise event="x"/></onentry><transition event="E" target="s"/></state></scxml>"#).unwrap();
    let (value, back) = from_model(&chart);
    assert_eq!(
        value["states"]["s"]["on"]["E.*"],
        serde_json::json!({ "target": "#s", "reenter": true })
    );
    let e = &back.find_state("s").unwrap().transitions[0];
    assert_eq!(e.targets, ["s"]);
    assert_eq!(e.transition_type, TransitionType::External);
}

// ── Event descriptors ──────────────────────────────────────────────────

fn one_state(transitions: Vec<Transition>) -> Statechart {
    Statechart::new(
        "s",
        vec![
            {
                let mut s = State::atomic("s");
                s.transitions = transitions;
                s
            },
            State::atomic("x"),
            State::atomic("y"),
        ],
    )
}

#[test]
fn export_writes_descriptors_as_wildcard_keys() {
    // XState 5: a key "a" matches only the event "a", the key "a.*" matches
    // "a", "a.b" and "a.b.c", which is SCXML's token-prefix match for "a".
    for (event, key) in [("a", "a.*"), ("a.b", "a.b.*"), ("a.*", "a.*"), ("*", "*")] {
        let value = json_of(&one_state(vec![Transition::new(event, "x")]));
        let on = &value["states"]["s"]["on"];
        assert_eq!(on.as_object().unwrap().len(), 1, "{event}: {on}");
        assert_eq!(on[key], "#x", "{event}: {on}");
    }
    for event in ["a*", "*.a", "a.*.b", "a.b*"] {
        refused(
            to_xstate(&one_state(vec![Transition::new(event, "x")])),
            "XStateMismatch::EventKey",
        );
    }
}

#[test]
fn export_refuses_a_descriptor_before_a_longer_one_it_prefixes() {
    // XState tries the longer descriptor first; SCXML takes document order.
    for (first, second) in [("a", "a.b"), ("*", "go")] {
        let chart = one_state(vec![
            Transition::new(first, "x"),
            Transition::new(second, "y"),
        ]);
        let err = refused(to_xstate(&chart), "XStateMismatch::MatchOrder");
        assert!(
            matches!(&err, ScxmlError::XStateMismatch { state: Some(s), gap: scxml::XStateGap::MatchOrder { first: f, second: g }, .. } if s == "s" && f == first && g == second),
            "{err:?}"
        );
        let reversed = one_state(vec![
            Transition::new(second, "y"),
            Transition::new(first, "x"),
        ]);
        to_xstate(&reversed).unwrap();
    }
}

#[test]
fn export_splits_descriptor_lists() {
    let chart = one_state(vec![Transition::new("a b", "x")]);
    let value = json_of(&chart);
    let on = &value["states"]["s"]["on"];
    assert_eq!(on["a.*"], "#x", "{on}");
    assert_eq!(on["b.*"], "#x", "{on}");
    let back = parse_xstate(&to_xstate(&chart).unwrap()).unwrap();
    let events: Vec<_> = back.states[0]
        .transitions
        .iter()
        .map(|t| t.event.as_deref())
        .collect();
    assert_eq!(events, [Some("a"), Some("b")]);
}

#[test]
fn import_reads_wildcard_keys_as_descriptors_in_xstate_order() {
    // An exact key beside "*" is refused (the exact key would take the
    // events below it from "*"), so the order is shown on wildcard keys.
    let exact = r#"{"id":"m","initial":"s","states":{"s":{"on":{"*":"y","GO":"x","a.*":"x","a.b.*":"y"}},"x":{},"y":{}}}"#;
    refused(parse_xstate(exact), "XStateMismatch::MatchOrder");
    let json = exact.replace(r#""GO":"x""#, r#""GO.*":"x""#);
    let chart = parse_xstate(&json).unwrap();
    let events: Vec<_> = chart.states[0]
        .transitions
        .iter()
        .map(|t| t.event.as_deref())
        .collect();
    // XState tries the wildcards longest first, "*" last.
    assert_eq!(events, [Some("a.b"), Some("GO"), Some("a"), Some("*")]);

    for key in ["a.*.b", "a*", "*.a", "a b", ""] {
        let json = format!(
            r#"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"{key}":"x"}}}},"x":{{}}}}}}"#
        );
        assert!(parse_xstate(&json).is_err(), "{key:?}");
        assert!(untrusted(&json).is_err(), "{key:?}");
    }
}

#[test]
fn every_entry_refuses_exact_keys_whose_reading_differs() {
    for json in [
        // "a" is a token prefix of "a.b": SCXML's "a" also matches "a.b".
        r#"{"id":"m","initial":"s","states":{"s":{"on":{"a":"x"}},"x":{"on":{"a.b":"s"}}}}"#,
        // An exact key under a wildcard key of an ancestor.
        r#"{"id":"m","initial":"p","states":{"p":{"initial":"s","on":{"go.*":"q"},"states":{"s":{"on":{"go":"t"}},"t":{}}},"q":{}}}"#,
    ] {
        let value: serde_json::Value = serde_json::from_str(json).unwrap();
        for result in [
            parse_xstate(json),
            parse_xstate_value(value),
            untrusted(json),
        ] {
            let err = refused(result, "XStateMismatch::MatchOrder");
            assert!(
                pointer_of(&err).is_some_and(|p| p.contains("/on/")),
                "{err:?}"
            );
        }
    }
}

#[test]
fn export_refuses_a_wildcard_below_a_delay() {
    // XState hands the delay's internal event to the child's "*" first.
    let chart = Statechart::new(
        "p",
        vec![
            {
                let mut s = State::compound(
                    "p",
                    "s",
                    vec![
                        {
                            let mut s = State::atomic("s");
                            s.transitions = vec![Transition::new("*", "t")];
                            s
                        },
                        State::atomic("t"),
                    ],
                );
                s.transitions = vec![Transition::eventless("q").with_delay("PT1S")];
                s
            },
            State::atomic("q"),
        ],
    );
    let err = refused(to_xstate(&chart), "XStateMismatch::WildcardBelowDelay");
    assert!(
        matches!(&err, ScxmlError::XStateMismatch { state: Some(s), gap: scxml::XStateGap::WildcardBelowDelay { delayed }, .. } if s == "s" && delayed == "p"),
        "{err:?}"
    );
}

// ── Parallel domains ───────────────────────────────────────────────────

#[test]
fn transitions_whose_xstate_domain_is_parallel_are_refused() {
    // XState's domain is the least common ancestor whatever its type: it
    // keeps a parallel ancestor that SCXML exits and enters again.
    for json in [
        r##"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"r1":{"initial":"x","states":{"x":{"on":{"GO":"#y"}}}},"r2":{"initial":"y","states":{"y":{"id":"y"}}}}}}}"##,
        r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"r1":{"initial":"x","on":{"R":{"target":"r1","reenter":true}},"states":{"x":{}}},"r2":{"initial":"y","states":{"y":{}}}}}}}"#,
    ] {
        refused(parse_xstate(json), "XStateMismatch::Domain");
    }
    let regions = || {
        vec![
            State::compound("r1", "x", vec![State::atomic("x")]),
            State::compound("r2", "y", vec![State::atomic("y")]),
        ]
    };
    let mut across = Statechart::new("p", vec![State::parallel("p", regions())]);
    across.states[0].children[0].children[0]
        .transitions
        .push(Transition::new("GO", "y"));
    let mut self_of_region = Statechart::new("p", vec![State::parallel("p", regions())]);
    self_of_region.states[0].children[0]
        .transitions
        .push(Transition::new("R", "r1"));
    for chart in [across, self_of_region] {
        let err = refused(to_xstate(&chart), "XStateMismatch::Domain");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::Domain { domain }) if domain == "p"),
            "{err:?}"
        );
    }
}

// ── History ────────────────────────────────────────────────────────────

#[test]
fn history_nodes_are_read_by_shape() {
    for (node, kind) in [
        (r#"{"history":"deep"}"#, HistoryKind::Deep),
        (r#"{"history":true}"#, HistoryKind::Shallow),
        (r#"{"type":"history","history":true}"#, HistoryKind::Shallow),
    ] {
        let json = format!(
            r#"{{"id":"m","initial":"p","states":{{"p":{{"initial":"a","states":{{"a":{{"on":{{"H":{{"target":"h","reenter":true}}}}}},"h":{node}}}}}}}}}"#
        );
        for chart in [parse_xstate(&json).unwrap(), untrusted(&json).unwrap()] {
            assert_eq!(
                chart.find_state("h").unwrap().kind,
                StateKind::History(kind),
                "{node}"
            );
        }
    }
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{},"h":{"history":"depe"}}}}}"#;
    let err = refused(parse_xstate(json), "InvalidValue");
    assert_eq!(pointer_of(&err), Some("/states/p/states/h/history"));
}

#[test]
fn a_history_state_without_a_target_gets_the_standard_default() {
    let compound = r#"{"id":"m","initial":"p","states":{"p":{"initial":"b","states":{"a":{"on":{"H":{"target":"h","reenter":true}}},"b":{"on":{"A":"a"}},"h":{"type":"history"}}}}}"#;
    let chart = parse_xstate(compound).unwrap();
    assert_eq!(chart.find_state("h").unwrap().transitions[0].targets, ["b"]);
    let unreachable: Vec<_> = scxml::validate_all(&chart)
        .into_iter()
        .filter(|e| matches!(e, ScxmlError::Unreachable(_)))
        .collect();
    assert!(unreachable.is_empty(), "{unreachable:?}");

    let parallel = r##"{"id":"m","initial":"o","states":{"o":{"initial":"x","states":{"x":{"on":{"H":"#h"}},"p":{"type":"parallel","states":{"r1":{"initial":"a","states":{"a":{}}},"r2":{"initial":"b","states":{"b":{}}},"h":{"id":"h","type":"history","history":"deep"}}}}}}}"##;
    let chart = parse_xstate(parallel).unwrap();
    assert_eq!(
        chart.find_state("h").unwrap().transitions[0].targets,
        ["r1", "r2"]
    );
    let unreachable: Vec<_> = scxml::validate_all(&chart)
        .into_iter()
        .filter(|e| matches!(e, ScxmlError::Unreachable(_)))
        .collect();
    assert!(unreachable.is_empty(), "{unreachable:?}");
}

// ── Keys, ids, delays, initials and types ──────────────────────────────

#[test]
fn integer_like_state_keys_follow_javascript_order() {
    let json = r#"{"id":"m","initial":"b","states":{"b":{},"10":{},"2":{},"02":{}}}"#;
    let chart = parse_xstate(json).unwrap();
    let ids: Vec<&str> = chart.states.iter().map(|s| s.id.as_str()).collect();
    assert_eq!(ids, ["2", "10", "b", "02"]);

    for order in [["b", "2"], ["10", "2"]] {
        let chart = Statechart::new(
            order[0],
            vec![State::atomic(order[0]), State::atomic(order[1])],
        );
        let err = refused(to_xstate(&chart), "XStateMismatch::KeyOrder");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::KeyOrder { first, second }) if first == order[0] && second == order[1]),
            "{err:?}"
        );
    }
    to_xstate(&Statechart::new(
        "2",
        vec![State::atomic("2"), State::atomic("b")],
    ))
    .unwrap();
}

#[test]
fn machine_and_state_ids_never_collide() {
    let chart = Statechart::new("m", vec![State::atomic("m")]).with_name("m");
    let err = refused(to_xstate(&chart), "XStateMismatch::MachineId");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::MachineId { id }) if id == "m"),
        "{err:?}"
    );
    assert_eq!(to_xstate_value(&chart).unwrap_err(), err);

    for (json, name) in [
        (
            r#"{"id":"m","initial":"a","states":{"a":{"id":"x"},"b":{"id":"x"}}}"#,
            "DuplicateStateId",
        ),
        (
            r#"{"id":"m","initial":"a","states":{"a":{"id":"m"}}}"#,
            "XStateMismatch::MachineId",
        ),
        (
            r#"{"id":"m","initial":"a","states":{"a":{"id":"m.b"},"b":{}}}"#,
            "DuplicateStateId",
        ),
    ] {
        refused(parse_xstate(json), name);
    }
}

#[test]
fn delays_that_xstate_would_merge_are_refused() {
    for (after, name) in [
        (
            r#"{"1000":"x","01000":"x"}"#,
            "XStateMismatch::DelayCollision",
        ),
        (r#"{"a.b":"x"}"#, "XStateMismatch::Delay"),
    ] {
        let json =
            format!(r#"{{"id":"m","initial":"w","states":{{"w":{{"after":{after}}},"x":{{}}}}}}"#);
        refused(parse_xstate(&json), name);
    }
    let chart = one_state(vec![Transition::eventless("x").with_delay("a.b")]);
    refused(to_xstate(&chart), "XStateMismatch::Delay");
}

#[test]
fn initial_objects_and_explicit_types() {
    let json = r#"{"id":"m","initial":"p","states":{"p":{"type":"compound","initial":{"target":"b"},"states":{"a":{"type":"atomic","on":{"BACK":"b"}},"b":{"on":{"GO":"a"}}}}}}"#;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        assert_eq!(chart.states[0].initial, ["b"]);
    }
    // An initial object with actions: the actions are the state's initial
    // actions, on every entry.
    let with_actions = json.replace(r#"{"target":"b"}"#, r#"{"target":"b","actions":["x"]}"#);
    for chart in [
        parse_xstate(&with_actions).unwrap(),
        untrusted(&with_actions).unwrap(),
    ] {
        let p = &chart.states[0];
        assert_eq!(p.initial, ["b"]);
        assert_eq!(p.initial_actions, [Action::custom("x")]);
    }
    for (contradiction, name) in [
        (
            r#"{"id":"m","initial":"p","states":{"p":{"type":"atomic","initial":"a","states":{"a":{}}}}}"#,
            "ChildrenNotAllowed",
        ),
        (
            r#"{"id":"m","initial":"p","states":{"p":{"type":"compound"}}}"#,
            "CompoundNoInitial",
        ),
    ] {
        let err = refused(parse_xstate(contradiction), name);
        assert!(err.to_string().contains("'p'"), "{err}");
    }
}

// ── Typed actions ──────────────────────────────────────────────────────

/// The invocation the typed actions' state holds, in the reserved form
/// after its entry actions.
fn typed_invoke() -> scxml::Invoke {
    scxml::Invoke {
        id: Some(scxml::ValueOrExpr::Value("kid".into())),
        invoke_type: Some(scxml::ValueOrExpr::Value("scxml".into())),
        source: Some(scxml::InvokeSource::Src(scxml::ValueOrExpr::Value(
            "child.scxml".into(),
        ))),
        ..scxml::Invoke::new()
    }
}

fn typed_actions() -> Vec<Action> {
    vec![
        Action::raise("go"),
        Action {
            kind: ActionKind::Send {
                message: scxml::SendMessage::event("ping"),
                target: Some(scxml::ValueOrExpr::Value("#_parent".into())),
                send_type: None,
                id: None,
                delay: Some(scxml::ValueOrExpr::Value("PT1S".into())),
            },
        },
        Action::send("bare"),
        Action::assign("count", "count + 1"),
        Action::log(Some("label".into()), Some("expr".into())),
        Action::log(None, None),
        Action::cancel("timer"),
        Action::script("x = 1;"),
        Action {
            kind: ActionKind::Foreach {
                array: "items".into(),
                item: "it".into(),
                index: Some("i".into()),
                actions: Vec::new(),
            },
        },
        // Every field and every arm the reserved form holds.
        Action {
            kind: ActionKind::Send {
                message: scxml::SendMessage::Event {
                    event: scxml::ValueOrExpr::Expr("name".into()),
                    namelist: vec!["a".into(), "b".into()],
                    params: vec![
                        scxml::Param {
                            name: "p".into(),
                            value: scxml::ParamValue::Expr("1".into()),
                        },
                        scxml::Param {
                            name: "q".into(),
                            value: scxml::ParamValue::Location("x".into()),
                        },
                    ],
                },
                target: Some(scxml::ValueOrExpr::Expr("where".into())),
                send_type: Some(scxml::ValueOrExpr::Expr("kind".into())),
                id: Some(scxml::ValueOrExpr::Expr("loc".into())),
                delay: Some(scxml::ValueOrExpr::Expr("later".into())),
            },
        },
        Action {
            kind: ActionKind::Send {
                message: scxml::SendMessage::Content(scxml::Content::Expr("body".into())),
                target: None,
                send_type: Some(scxml::ValueOrExpr::Value("http".into())),
                id: Some(scxml::ValueOrExpr::Value("sid".into())),
                delay: None,
            },
        },
        Action {
            kind: ActionKind::Send {
                message: scxml::SendMessage::Content(scxml::Content::Inline("<x/>".into())),
                target: None,
                send_type: None,
                id: None,
                delay: None,
            },
        },
        Action {
            kind: ActionKind::Assign {
                location: "doc".into(),
                value: scxml::Content::Inline("<a/>".into()),
            },
        },
        Action {
            kind: ActionKind::Cancel {
                sendid: scxml::ValueOrExpr::Expr("ids.last".into()),
            },
        },
        if_with_branches(),
        Action {
            kind: ActionKind::Foreach {
                array: "items".into(),
                item: "it".into(),
                index: None,
                actions: vec![Action::raise("each"), if_with_branches()],
            },
        },
    ]
}

/// An invocation with every field the reserved form holds, the expression
/// arms and a finalize.
fn typed_invoke_of_every_field() -> scxml::Invoke {
    scxml::Invoke {
        id: Some(scxml::ValueOrExpr::Expr("where.id".into())),
        invoke_type: Some(scxml::ValueOrExpr::Expr("kind".into())),
        source: Some(scxml::InvokeSource::Content(scxml::Content::Inline(
            "<scxml/>".into(),
        ))),
        autoforward: true,
        data: scxml::InvokeData::Namelist(vec!["a".into()]),
        finalize: vec![Action::raise("done"), if_with_branches()],
    }
}

#[test]
fn typed_actions_survive_the_round_trip() {
    let chart = Statechart::new(
        "s",
        vec![{
            let mut s = State::atomic("s");
            s.on_entry = typed_actions();
            s.invokes.push(typed_invoke());
            s.invokes.push(typed_invoke_of_every_field());
            s.invokes.push(scxml::Invoke {
                source: Some(scxml::InvokeSource::Src(scxml::ValueOrExpr::Expr(
                    "path".into(),
                ))),
                data: scxml::InvokeData::Params(vec![scxml::Param {
                    name: "p".into(),
                    value: scxml::ParamValue::Expr("1".into()),
                }]),
                ..scxml::Invoke::new()
            });
            s
        }],
    );
    let (value, back) = from_model(&chart);
    assert_eq!(
        value["states"]["s"]["entry"][0]["type"], "scxml.raise",
        "{value}"
    );
    let entry = value["states"]["s"]["entry"].as_array().unwrap();
    assert_eq!(entry[entry.len() - 1]["type"], "scxml.invoke", "{value}");
    assert_eq!(back, chart);

    let json = r#"{"id":"m","initial":"a","states":{"a":{"entry":[{"type":"scxml.bogus"}]}}}"#;
    let err = refused(parse_xstate(json), "InvalidValue");
    assert_eq!(pointer_of(&err), Some("/states/a/entry/0/type"));
    let json = r#"{"id":"m","initial":"a","states":{"a":{"entry":[{"type":"scxml.raise","params":{"evnt":"x"}}]}}}"#;
    let err = refused(parse_xstate(json), "UnexpectedKey");
    assert!(
        matches!(&err, ScxmlError::UnexpectedKey { pointer, key } if pointer == "/states/a/entry/0/params" && key == "evnt"),
        "{err:?}"
    );
    let reserved = Statechart::new(
        "s",
        vec![{
            let mut s = State::atomic("s");
            s.on_entry = vec![Action::custom("scxml.mine")];
            s
        }],
    );
    let err = refused(to_xstate(&reserved), "XStateMismatch::ReservedAction");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::ReservedAction { name }) if name == "scxml.mine"),
        "{err:?}"
    );
}

// ── The round trip as a property ───────────────────────────────────────

mod property {
    use super::*;
    use proptest::prelude::*;

    const EVENTS: [&str; 3] = ["go", "stop", "ping.pong"];

    /// An action of any kind, every arm drawn, with ifs and foreaches
    /// nested up to four levels.
    fn action() -> impl Strategy<Value = Action> {
        let leaf = prop_oneof![
            (0..typed_actions().len()).prop_map(|i| typed_actions()[i].clone()),
            Just(Action::custom("notify")),
            Just(Action {
                kind: ActionKind::Custom {
                    name: "tell".into(),
                    params: vec![("to".into(), "ops".into())],
                },
            }),
        ];
        leaf.prop_recursive(4, 24, 3, |inner| {
            let list = || proptest::collection::vec(inner.clone(), 0..3);
            prop_oneof![
                (
                    list(),
                    proptest::collection::vec(list(), 0..3),
                    proptest::option::of(list())
                )
                    .prop_map(|(actions, branches, else_actions)| Action {
                        kind: ActionKind::If {
                            cond: "c".into(),
                            actions,
                            else_ifs: branches
                                .into_iter()
                                .enumerate()
                                .map(|(i, actions)| ElseIf {
                                    cond: format!("c{i}").into(),
                                    actions,
                                })
                                .collect(),
                            else_actions,
                        },
                    }),
                list().prop_map(|actions| Action {
                    kind: ActionKind::Foreach {
                        array: "xs".into(),
                        item: "x".into(),
                        index: None,
                        actions,
                    },
                }),
            ]
        })
    }

    fn transition(states: usize) -> impl Strategy<Value = Transition> {
        (
            prop_oneof![
                Just(None),
                (0..3usize).prop_map(|i| Some(EVENTS[i].to_string())),
                Just(Some("go stop".to_string())),
            ],
            proptest::option::of(prop_oneof![Just("g1"), Just("g2")]),
            proptest::option::of(0..states),
            proptest::collection::vec(action(), 0..3),
            proptest::option::of(prop_oneof![Just("PT1S"), Just("PT0.500S")]),
        )
            .prop_map(|(event, guard, target, actions, delay)| {
                let delay = if event.is_none() { delay } else { None };
                Transition {
                    event: event.map(Into::into),
                    guard: guard.map(Into::into),
                    targets: target.map(|t| format!("s{t}").into()).into_iter().collect(),
                    transition_type: TransitionType::External,
                    actions,
                    delay: delay.map(Into::into),
                    quorum: None,
                    extensions: Vec::new(),
                    children_before: 0,
                }
            })
    }

    fn chart() -> impl Strategy<Value = Statechart> {
        (1..4usize).prop_flat_map(|n| {
            proptest::collection::vec(
                (
                    proptest::collection::vec(transition(n), 0..4),
                    proptest::collection::vec(action(), 0..2),
                ),
                n,
            )
            .prop_map(|states| {
                let states = states
                    .into_iter()
                    .enumerate()
                    .map(|(i, (transitions, on_entry))| {
                        let mut s = State::atomic(format!("s{i}"));
                        s.transitions = transitions;
                        s.on_entry = on_entry;
                        s
                    })
                    .collect();
                Statechart::new("s0", states)
            })
        })
    }

    /// What the export and import make of a chart's transitions: a
    /// descriptor list split into one transition per descriptor, the event
    /// transitions in XState's order (longer descriptors first, keys in the
    /// order they first appear), then the eventless ones, then the delayed
    /// ones grouped by delay. A self-transition of an atomic state without a
    /// reentry flag stays as it is: the exporter writes it with reenter.
    fn expected(chart: &Statechart) -> Statechart {
        let mut chart = chart.clone();
        for state in &mut chart.states {
            let mut on: Vec<Transition> = Vec::new();
            let mut always = Vec::new();
            let mut after: Vec<Transition> = Vec::new();
            for t in &state.transitions {
                match (&t.event, &t.delay) {
                    (Some(list), _) => {
                        for event in list.split_whitespace() {
                            on.push(Transition {
                                event: Some(event.into()),
                                ..t.clone()
                            });
                        }
                    }
                    (None, Some(_)) => after.push(t.clone()),
                    (None, None) => always.push(t.clone()),
                }
            }
            let first = |list: &[Transition], key: &dyn Fn(&Transition) -> String| {
                let mut keys: Vec<String> = Vec::new();
                for t in list {
                    let k = key(t);
                    if !keys.contains(&k) {
                        keys.push(k);
                    }
                }
                keys
            };
            let event_of = |t: &Transition| t.event.as_deref().unwrap_or("").to_string();
            let mut keys = first(&on, &event_of);
            keys.sort_by_key(|k| std::cmp::Reverse(k.len()));
            let on: Vec<Transition> = keys
                .iter()
                .flat_map(|k| {
                    on.iter()
                        .filter(|t| event_of(t) == *k)
                        .cloned()
                        .collect::<Vec<_>>()
                })
                .collect();
            let delay_of = |t: &Transition| t.delay.as_deref().unwrap_or("").to_string();
            let delays = first(&after, &delay_of);
            let after: Vec<Transition> = delays
                .iter()
                .flat_map(|k| {
                    after
                        .iter()
                        .filter(|t| delay_of(t) == *k)
                        .cloned()
                        .collect::<Vec<_>>()
                })
                .collect();
            state.transitions = on.into_iter().chain(always).chain(after).collect();
        }
        chart
    }

    proptest! {
        // A failing case is printed, not written into the source tree.
        #![proptest_config(ProptestConfig {
            failure_persistence: None,
            ..ProptestConfig::default()
        })]

        #[test]
        fn charts_read_back_as_they_were_written(chart in chart()) {
            let json = to_xstate(&chart).unwrap();
            let back = parse_xstate(&json).unwrap();
            prop_assert_eq!(back, expected(&chart), "{}", json);
        }
    }

    /// The shape of one top-level state of a nested chart: atomic, compound
    /// (with an optional history child and an optional compound child) or
    /// parallel with two compound regions.
    #[derive(Clone, Debug)]
    struct Shape {
        kind: u8,
        history: Option<HistoryKind>,
        nested: bool,
    }

    fn skeleton(shapes: &[Shape]) -> Vec<State> {
        shapes
            .iter()
            .enumerate()
            .map(|(i, shape)| match shape.kind {
                0 => State::atomic(format!("a{i}")),
                1 => {
                    let mut children = vec![
                        State::atomic(format!("c{i}x")),
                        State::atomic(format!("c{i}y")),
                    ];
                    if shape.nested {
                        children.push(State::compound(
                            format!("c{i}n"),
                            format!("c{i}n1"),
                            vec![
                                State::atomic(format!("c{i}n1")),
                                State::atomic(format!("c{i}n2")),
                            ],
                        ));
                    }
                    if let Some(kind) = shape.history {
                        children.push({
                            let mut s = State::history(format!("c{i}h"), kind);
                            s.transitions = vec![Transition::eventless(format!("c{i}x"))];
                            s
                        });
                    }
                    State::compound(format!("c{i}"), format!("c{i}x"), children)
                }
                _ => State::parallel(
                    format!("p{i}"),
                    (1..=2)
                        .map(|r| {
                            State::compound(
                                format!("p{i}r{r}"),
                                format!("p{i}r{r}x"),
                                vec![
                                    State::atomic(format!("p{i}r{r}x")),
                                    State::atomic(format!("p{i}r{r}y")),
                                ],
                            )
                        })
                        .collect(),
                ),
            })
            .collect()
    }

    fn all_states(states: &[State]) -> Vec<&State> {
        states.iter().flat_map(|s| s.iter_all()).collect()
    }

    fn nested_transition(targets: Vec<String>) -> impl Strategy<Value = Transition> {
        let n = targets.len();
        (
            prop_oneof![
                Just(None),
                (0..3usize).prop_map(|i| Some(EVENTS[i].to_string())),
                Just(Some("go stop".to_string())),
            ],
            proptest::option::of(prop_oneof![Just("g1"), Just("g2")]),
            proptest::option::of(0..n),
            any::<bool>(),
            proptest::collection::vec(action(), 0..2),
            proptest::option::of(prop_oneof![Just("PT1S"), Just("PT0.500S")]),
        )
            .prop_map(move |(event, guard, target, internal, actions, delay)| {
                let delay = if event.is_none() { delay } else { None };
                Transition {
                    event: event.map(Into::into),
                    guard: guard.map(Into::into),
                    targets: target
                        .map(|t| targets[t].clone().into())
                        .into_iter()
                        .collect(),
                    transition_type: if internal {
                        TransitionType::Internal
                    } else {
                        TransitionType::External
                    },
                    actions,
                    delay: delay.map(Into::into),
                    quorum: None,
                    extensions: Vec::new(),
                    children_before: 0,
                }
            })
    }

    /// Charts with nesting, parallel regions, history states, internal and
    /// delayed transitions, typed actions and descriptor lists.
    fn nested_chart() -> impl Strategy<Value = Statechart> {
        let shape = (
            0..3u8,
            proptest::option::of(prop_oneof![
                Just(HistoryKind::Shallow),
                Just(HistoryKind::Deep)
            ]),
            any::<bool>(),
        )
            .prop_map(|(kind, history, nested)| Shape {
                kind,
                history,
                nested,
            });
        proptest::collection::vec(shape, 2..=3).prop_flat_map(|shapes| {
            let states = skeleton(&shapes);
            let all = all_states(&states);
            let targets: Vec<String> = all.iter().map(|s| s.id.to_string()).collect();
            let sources = all
                .iter()
                .filter(|s| !matches!(s.kind, StateKind::History(_)))
                .count();
            (
                Just(states),
                proptest::collection::vec(
                    (
                        proptest::collection::vec(nested_transition(targets.clone()), 0..3),
                        proptest::collection::vec(action(), 0..2),
                    ),
                    sources,
                ),
            )
                .prop_map(|(mut states, mut plans)| {
                    // Below a parallel state the events carry the state's id,
                    // so they overlap no descriptor above it, which the
                    // exporter refuses.
                    fn fill(
                        states: &mut [State],
                        plans: &mut Vec<(Vec<Transition>, Vec<Action>)>,
                        in_parallel: bool,
                    ) {
                        for state in states {
                            if !matches!(state.kind, StateKind::History(_)) {
                                let (mut transitions, entry) = plans.pop().unwrap();
                                if in_parallel {
                                    for t in &mut transitions {
                                        if let Some(event) = &t.event {
                                            let own: Vec<String> = event
                                                .split_whitespace()
                                                .map(|d| format!("{d}_{}", state.id))
                                                .collect();
                                            t.event = Some(own.join(" ").into());
                                        }
                                    }
                                }
                                state.transitions = transitions;
                                state.on_entry = entry;
                            }
                            let below = in_parallel || state.kind == StateKind::Parallel;
                            fill(&mut state.children, plans, below);
                        }
                    }
                    fill(&mut states, &mut plans, false);
                    let initial = states[0].id.clone();
                    Statechart::new(initial, states)
                })
        })
    }

    /// What the round trip keeps of a chart, without the order XState
    /// gives the keys of a state: per state its kind, parent, initial and
    /// entry actions, and its transitions one per descriptor, sorted. A
    /// transition is internal when SCXML runs it as one: from a compound
    /// state to proper descendants of it.
    fn kept(chart: &Statechart) -> Vec<String> {
        fn walk(states: &[State], parent: &str, out: &mut Vec<String>) {
            for state in states {
                let below: Vec<&str> = state.iter_all().skip(1).map(|s| s.id.as_str()).collect();
                let mut transitions: Vec<String> = Vec::new();
                for t in &state.transitions {
                    let internal = t.transition_type == TransitionType::Internal
                        && state.kind == StateKind::Compound
                        && !t.targets.is_empty()
                        && t.targets.iter().all(|x| below.contains(&x.as_str()));
                    let events: Vec<Option<&str>> = match &t.event {
                        Some(list) => list.split_whitespace().map(Some).collect(),
                        None => vec![None],
                    };
                    for event in events {
                        transitions.push(format!(
                            "{event:?} {:?} {:?} {internal} {:?} {:?}",
                            t.guard, t.targets, t.actions, t.delay
                        ));
                    }
                }
                transitions.sort();
                out.push(format!(
                    "{} {:?} in {parent} initial {:?} entry {:?} {transitions:?}",
                    state.id, state.kind, state.initial, state.on_entry
                ));
                walk(&state.children, &state.id, out);
            }
        }
        let mut out = Vec::new();
        walk(&chart.states, "", &mut out);
        out
    }

    /// Of the 256 generated charts the exporter accepts at least this many
    /// in all, and of the accepted ones at least this many hold each
    /// feature, with the runner's fixed seed (130 accepted when this was
    /// written; 41, 26, 87, 112, 20 and 110 with the features in order):
    /// the rest it refuses by name.
    const ACCEPTED_FLOOR: usize = 100;
    const FEATURE_FLOORS: [(&str, usize); 6] = [
        ("a transition inside a parallel state", 20),
        ("a transition into a history state", 13),
        ("a delay", 40),
        ("a typed action", 55),
        ("an internal transition", 10),
        ("several descriptors", 55),
    ];

    /// The refusals this generator can meet, by name.
    const GENERATOR_REFUSALS: [&str; 6] = [
        "XStateMismatch::MatchOrder",
        "XStateMismatch::Domain",
        "XStateMismatch::HistoryDefault",
        "HistoryTargetOutsideParent",
        "HistorySeveralTransitions",
        "HistoryTransitionConditional",
    ];

    /// Which of [`FEATURE_FLOORS`] `chart` holds.
    fn features(chart: &Statechart) -> [bool; 6] {
        let all: Vec<&State> = all_states(&chart.states);
        let histories: Vec<&str> = all
            .iter()
            .filter(|s| matches!(s.kind, StateKind::History(_)))
            .map(|s| s.id.as_str())
            .collect();
        let in_parallel = all
            .iter()
            .filter(|s| s.kind == StateKind::Parallel)
            .flat_map(|p| p.iter_all().skip(1))
            .any(|s| !s.transitions.is_empty());
        let transitions = || {
            all.iter()
                .flat_map(|s| s.transitions.iter().map(move |t| (s, t)))
        };
        [
            in_parallel,
            transitions().any(|(_, t)| t.targets.iter().any(|x| histories.contains(&x.as_str()))),
            transitions().any(|(_, t)| t.delay.is_some()),
            all.iter().any(|s| {
                s.on_entry
                    .iter()
                    .chain(s.transitions.iter().flat_map(|t| &t.actions))
                    .any(|a| !matches!(a.kind, ActionKind::Custom { .. }))
            }),
            transitions().any(|(s, t)| {
                let below: Vec<&str> = s.iter_all().skip(1).map(|x| x.id.as_str()).collect();
                t.transition_type == TransitionType::Internal
                    && s.kind == StateKind::Compound
                    && !t.targets.is_empty()
                    && t.targets.iter().all(|x| below.contains(&x.as_str()))
            }),
            transitions().any(|(_, t)| {
                t.event
                    .as_deref()
                    .is_some_and(|e| e.split_whitespace().count() > 1)
            }),
        ]
    }

    #[test]
    fn nested_charts_read_back_as_they_were_written() {
        use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
        use std::cell::Cell;
        let config = Config {
            cases: 256,
            failure_persistence: None,
            ..Config::default()
        };
        let mut runner =
            TestRunner::new_with_rng(config, TestRng::deterministic_rng(RngAlgorithm::ChaCha));
        let (accepted, refused) = (Cell::new(0usize), Cell::new(0usize));
        let held = std::cell::RefCell::new([0usize; 6]);
        runner
            .run(&nested_chart(), |chart| {
                let json = match to_xstate(&chart) {
                    Ok(json) => json,
                    Err(e) => {
                        let name = refusal_name(&e);
                        prop_assert!(GENERATOR_REFUSALS.contains(&name.as_str()), "{:?}", e);
                        refused.set(refused.get() + 1);
                        return Ok(());
                    }
                };
                let back =
                    parse_xstate(&json).map_err(|e| TestCaseError::fail(format!("{e}: {json}")))?;
                prop_assert_eq!(kept(&back), kept(&chart), "{}", json);
                // Once in XState's order, the chart reads back as it is.
                let again =
                    to_xstate(&back).map_err(|e| TestCaseError::fail(format!("{e}: {json}")))?;
                prop_assert_eq!(parse_xstate(&again).unwrap(), back, "{}", again);
                accepted.set(accepted.get() + 1);
                let mut counts = held.borrow_mut();
                for (count, holds) in counts.iter_mut().zip(features(&chart)) {
                    *count += usize::from(holds);
                }
                Ok(())
            })
            .unwrap();
        eprintln!(
            "nested charts: {} accepted, {} refused by the exporter",
            accepted.get(),
            refused.get()
        );
        for ((feature, floor), count) in FEATURE_FLOORS.iter().zip(held.borrow().iter()) {
            eprintln!("  accepted with {feature}: {count}");
            assert!(
                count >= floor,
                "{count} accepted with {feature}, under {floor}"
            );
        }
        assert!(
            accepted.get() >= ACCEPTED_FLOOR,
            "{} accepted, under the floor of {ACCEPTED_FLOOR}",
            accepted.get()
        );
    }
}

// ── Targets, descriptors, keys and the documented refusals ─────────────

fn targets_of(chart: &Statechart, state: &str) -> Vec<Vec<String>> {
    chart
        .find_state(state)
        .unwrap()
        .transitions
        .iter()
        .map(|t| t.targets.iter().map(|x| x.to_string()).collect())
        .collect()
}

#[test]
fn an_empty_target_string_is_no_target() {
    // XState's normalizeTarget reads the whole value "" as no target.
    for go in [r#""""#, r#"{"target":""}"#] {
        let json = format!(
            r#"{{"id":"m","initial":"p","states":{{"p":{{"initial":"a","entry":["enterP"],"states":{{"a":{{"on":{{"GO":{go},"NEXT":"b"}}}},"b":{{"on":{{"PREV":"a"}}}}}}}}}}}}"#
        );
        for chart in [parse_xstate(&json).unwrap(), untrusted(&json).unwrap()] {
            let a = chart.find_state("a").unwrap();
            let go = a
                .transitions
                .iter()
                .find(|t| t.event.as_deref() == Some("GO"))
                .unwrap();
            assert!(go.targets.is_empty(), "{go:?}");
            assert_eq!(go.transition_type, TransitionType::External);
        }
    }
    for json in [
        r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":""}}}}"#,
        r#"{"id":"m","initial":"a","states":{"a":{"always":{"target":"","actions":["x"]}}}}"#,
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"1000":""}}}}"#,
    ] {
        let chart = parse_xstate(json).unwrap();
        assert!(chart.states[0].transitions[0].targets.is_empty(), "{json}");
    }
    // A history state whose target is "" takes its parent's initial child.
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"b","states":{"a":{"on":{"H":{"target":"h","reenter":true}}},"b":{"on":{"A":"a"}},"h":{"type":"history","target":""}}}}}"#;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        assert_eq!(targets_of(&chart, "h"), [vec!["b"]]);
    }
    // Inside an array, "" is a path that names the source's parent.
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{"on":{"GO":{"target":[""]}}},"b":{}}}}}"#;
    assert_eq!(targets_of(&parse_xstate(json).unwrap(), "a"), [vec!["p"]]);
}

/// A compound state p with a final child f, entered on go, and a
/// transition on p's completion event to `end`.
fn completing(extra: Vec<State>) -> Statechart {
    let mut states = vec![
        {
            let mut s = State::compound(
                "p",
                "a",
                vec![
                    {
                        let mut s = State::atomic("a");
                        s.transitions = vec![Transition::new("go", "f")];
                        s
                    },
                    State::final_state("f"),
                ],
            );
            s.transitions = vec![Transition::new("done.state.p", "end")];
            s
        },
        State::final_state("end"),
    ];
    states.extend(extra);
    Statechart::new("p", states)
}

#[test]
fn completion_transitions_are_written_as_xstate_completion_keys() {
    // XState raises xstate.done.state.<id> when the state completes.
    let chart = completing(Vec::new());
    let (value, back) = from_model(&chart);
    assert_eq!(
        value["states"]["p"]["on"]["xstate.done.state.p"], "#end",
        "{value}"
    );
    assert_eq!(back, chart);

    let parallel = Statechart::new(
        "p",
        vec![
            {
                let mut s = State::parallel(
                    "p",
                    vec![
                        State::compound("r1", "f1", vec![State::final_state("f1")]),
                        State::compound("r2", "f2", vec![State::final_state("f2")]),
                    ],
                );
                s.transitions = vec![Transition::new("done.state.p", "end")];
                s
            },
            State::final_state("end"),
        ],
    );
    // The completion of a parallel state is refused: XState raises it in
    // runs where SCXML does not.
    refused(to_xstate(&parallel), "XStateMismatch::Completion");
}

#[test]
fn platform_descriptors_xstate_does_not_raise_are_refused_by_to_xstate() {
    for event in [
        "done",
        "done.state",
        "done.state.ghost",
        "done.invoke.x",
        "error",
        "error.execution",
        "xstate",
        "xstate.after.1000.p",
    ] {
        let chart = one_state(vec![Transition::new(event, "x")]);
        let err = refused(to_xstate(&chart), "XStateMismatch::PlatformEvent");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::PlatformEvent { key }) if key == event),
            "{event}: {err:?}"
        );
    }
    // done.state.p would also take the completion of the state p.x.
    let mut chart = completing(Vec::new());
    chart.states[0]
        .children
        .push(State::compound("p.x", "y", vec![State::final_state("y")]));
    let err = refused(to_xstate(&chart), "XStateMismatch::Completion");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::Completion { state }) if state == "p"),
        "{err:?}"
    );
}

#[test]
fn on_done_and_completion_keys_are_read_as_completion_transitions() {
    let base = r##"{"id":"m","initial":"p","states":{"p":{"initial":"a",KEY"states":{"a":{"on":{"GO":"f"}},"f":{"type":"final"}}},"q":{"type":"final"}}}"##;
    for key in [
        r#""onDone":"q","#,
        r#""on":{"xstate.done.state.m.p":"q"},"#,
        r#""onDone":"q","on":{"xstate.done.state.m.p":"f"},"#,
    ] {
        let json = base.replace("KEY", key);
        for chart in [parse_xstate(&json).unwrap(), untrusted(&json).unwrap()] {
            let p = chart.find_state("p").unwrap();
            assert_eq!(p.transitions.len(), 1, "{key}: {p:?}");
            assert_eq!(p.transitions[0].event.as_deref(), Some("done.state.p"));
            assert_eq!(p.transitions[0].targets, ["q"]);
        }
    }
    // onDone on an atomic state is not read; the strict entry refuses it.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"onDone":"b","on":{"GO":"b"}},"b":{"type":"final"}}}"#;
    assert_eq!(parse_xstate(json).unwrap().states[0].transitions.len(), 1);
    let err = refused(untrusted(json), "UnexpectedKey");
    assert!(
        matches!(&err, ScxmlError::UnexpectedKey { pointer, key } if pointer == "/states/a" && key == "onDone"),
        "{err:?}"
    );
    // onDone on the machine has no SCXML form.
    let json = r#"{"id":"m","initial":"a","onDone":"a","states":{"a":{}}}"#;
    let err = refused(parse_xstate(json), "UnexpectedKey");
    assert!(
        matches!(&err, ScxmlError::UnexpectedKey { pointer, key } if pointer.is_empty() && key == "onDone"),
        "{err:?}"
    );
    // done.state.a would also take the completion of the state a.p.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"initial":"p","onDone":"z","states":{"p":{"initial":"f","states":{"f":{"type":"final"}}}}},"q":{"initial":"p","states":{"p":{}}},"z":{"type":"final"}}}"#;
    refused(parse_xstate(json), "XStateMismatch::Completion");
}

#[test]
fn keys_in_the_platform_namespaces_are_refused_by_the_strict_entry() {
    for key in [
        "done.state.p",
        "done.*",
        "error.platform",
        "xstate.after.1000.m.p",
        "xstate.*",
    ] {
        let json = format!(
            r#"{{"id":"m","initial":"p","states":{{"p":{{"initial":"a","on":{{"{key}":"q"}},"states":{{"a":{{"on":{{"GO.*":"f"}}}},"f":{{"type":"final"}}}}}},"q":{{"type":"final"}}}}}}"#
        );
        // The lenient entries read the key as written, a meaning their
        // rustdoc states.
        parse_xstate(&json).unwrap();
        let err = refused(untrusted(&json), "XStateMismatch::PlatformEvent");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::PlatformEvent { key: k }) if k == key),
            "{key}: {err:?}"
        );
    }
}

/// A parallel state p, with a transition on go to `out` unless `p_targetless`,
/// over regions r1 (x, with a go transition) and r2 (y, y2).
fn selecting(p_targetless: bool, x_targetless: bool) -> Statechart {
    let go = |target: Option<&str>| Transition {
        event: Some("go".into()),
        guard: None,
        targets: target.map(Into::into).into_iter().collect(),
        transition_type: TransitionType::External,
        actions: vec![Action::raise("noted")],
        delay: None,
        quorum: None,
        extensions: Vec::new(),
        children_before: 0,
    };
    Statechart::new(
        "p",
        vec![
            {
                let mut s = State::parallel(
                    "p",
                    vec![
                        State::compound(
                            "r1",
                            "x",
                            vec![
                                {
                                    let mut s = State::atomic("x");
                                    s.transitions = vec![go((!x_targetless).then_some("x2"))];
                                    s
                                },
                                State::atomic("x2"),
                            ],
                        ),
                        State::compound("r2", "y", vec![State::atomic("y")]),
                    ],
                );
                s.transitions = vec![go((!p_targetless).then_some("out"))];
                s
            },
            State::atomic("out"),
        ],
    )
}

#[test]
fn descriptors_that_overlap_across_a_parallel_state_are_refused() {
    // SCXML can select a transition below p and one on p for one event;
    // XState asks p only when no region selected a transition. Targets are
    // not weighed.
    for (p_targetless, x_targetless) in [(false, true), (true, false), (true, true), (false, false)]
    {
        refused(
            to_xstate(&selecting(p_targetless, x_targetless)),
            "XStateMismatch::MatchOrder",
        );
    }
    // Overlap by token prefix in both directions, and by the star.
    let with = |upper: &str, lower: &str| {
        let mut chart = selecting(false, false);
        chart.states[0].transitions[0].event = Some(upper.into());
        chart.states[0].children[0].children[0].transitions[0].event = Some(lower.into());
        chart
    };
    for (upper, lower) in [("a.b", "a"), ("a", "a.b"), ("*", "go"), ("go", "*")] {
        refused(to_xstate(&with(upper, lower)), "XStateMismatch::MatchOrder");
    }
    // Descriptors that cannot match one event pass.
    to_xstate(&with("go", "stop")).unwrap();
    to_xstate(&with("a.b", "a.c")).unwrap();

    // A completion event is matched like any descriptor.
    let mut chart = selecting(false, false);
    chart.states[0].transitions[0].event = Some("done.state.r1".into());
    chart.states[0].children[0].children[0].transitions[0] = Transition {
        targets: Vec::new(),
        ..Transition::new("done.state.r1", "x")
    };
    chart.states[0].children[0]
        .children
        .push(State::final_state("f1"));
    refused(to_xstate(&chart), "XStateMismatch::MatchOrder");

    // Nested parallel states: targets on all three
    // transitions, and SCXML keeps p's transition when a2's is preempted.
    let nested = r##"{"id":"m","initial":"q","states":{"q":{"type":"parallel","states":{"rq2":{"initial":"ax","states":{"ax":{"on":{"e":"bx"}},"bx":{"on":{"back":"ax"}}}},"rq1":{"initial":"p","states":{"p":{"type":"parallel","on":{"e":"c2"},"states":{"r1":{"initial":"a1","states":{"a1":{}}},"r2":{"initial":"a2","states":{"a2":{"on":{"e":"#m.z"}}}}}},"c2":{"on":{"back":"p"}}}}}},"z":{"type":"final"}}}"##;
    let err = refused(untrusted(nested), "XStateMismatch::MatchOrder");
    assert_eq!(
        pointer_of(&err),
        Some("/states/q/states/rq1/states/p/states/r2/states/a2"),
        "{err:?}"
    );
    let chart = parse_xstate(nested).unwrap();
    refused(to_xstate(&chart), "XStateMismatch::MatchOrder");

    for (upper, lower) in [("go.*", "go.*"), ("a.b.*", "a.*"), ("a.*", "a.b.*")] {
        let mirror = format!(
            r#"{{"id":"m","initial":"p","states":{{"p":{{"type":"parallel","on":{{"{upper}":"out"}},"states":{{"r1":{{"initial":"x","states":{{"x":{{"on":{{"{lower}":"x2"}}}},"x2":{{"on":{{"back":"x"}}}}}}}},"r2":{{"initial":"y","states":{{"y":{{}}}}}}}}}},"out":{{"type":"final"}}}}}}"#
        );
        parse_xstate(&mirror).unwrap();
        let err = refused(untrusted(&mirror), "XStateMismatch::MatchOrder");
        assert_eq!(
            pointer_of(&err),
            Some("/states/p/states/r1/states/x"),
            "{err:?}"
        );
    }
}

#[test]
fn transitions_into_a_history_state_follow_what_it_can_restore() {
    // From inside the history's parent without reenter, XState's domain
    // depends on what the history restores.
    let compound = r#"{"id":"m","initial":"H","states":{"H":{"initial":"c","states":{"c":{"entry":["enterC"],"exit":["exitC"],"on":{"BACK":"hist","NEXT":"d"}},"d":{"on":{"PREV":"c"}},"hist":{"history":"shallow"}}}}}"#;
    for result in [parse_xstate(compound), untrusted(compound)] {
        refused(result, "XStateMismatch::NoReenter");
    }
    // A shallow history restores a child of its parent: from below that
    // child the domain is the parent in both formats, so no reenter is
    // needed.
    let below = r##"{"id":"m","initial":"H","states":{"H":{"initial":"c","states":{"c":{"initial":"g","states":{"g":{"on":{"BACK":"#m.H.hist","NEXT":"#m.H.d"}}}},"d":{"on":{"PREV":"c"}},"hist":{"history":"shallow"}}}}}"##;
    for chart in [parse_xstate(below).unwrap(), untrusted(below).unwrap()] {
        assert_eq!(targets_of(&chart, "g")[0], ["hist"]);
    }
    let deep = below.replace(r#""history":"shallow""#, r#""history":"deep""#);
    refused(parse_xstate(&deep), "XStateMismatch::NoReenter");
    // With reenter, deep history can restore a state inside the parallel c.
    let parallel = r##"{"id":"m","initial":"H","states":{"H":{"initial":"c","states":{"c":{"type":"parallel","states":{"r1":{"initial":"s1","states":{"s1":{"on":{"BACK":{"target":"#hist","reenter":true}}},"s2":{"on":{"S":"s1"}}}},"r2":{"initial":"y","states":{"y":{"on":{"Z":"z"}},"z":{"on":{"Y":"y"}}}}}},"hist":{"id":"hist","history":"deep","target":["c.r1.s2","c.r2.y"]}}}}}"##;
    refused(parse_xstate(parallel), "XStateMismatch::Domain");
    // From outside the history's parent the history node gives the domain.
    let outside = r##"{"id":"m","initial":"H","states":{"H":{"initial":"c","states":{"c":{"on":{"OUT":"#m.o"}},"hist":{"history":"shallow"}}},"o":{"on":{"BACK":"H.hist"}}}}"##;
    let chart = untrusted(outside).unwrap();
    assert_eq!(targets_of(&chart, "o"), [vec!["hist"]]);

    // Export: from inside the parent the transition re-enters, and a deep
    // history that can restore inside a parallel state is refused.
    let into = Statechart::new(
        "q",
        vec![State::compound(
            "q",
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions = vec![Transition::new("r", "h")];
                    s
                },
                {
                    let mut state = State::atomic("b");
                    state.transitions = vec![Transition::new("s", "a")];
                    state
                },
                {
                    let mut s = State::history("h", HistoryKind::Shallow);
                    s.transitions = vec![Transition::eventless("a")];
                    s
                },
            ],
        )],
    );
    let value = json_of(&into);
    assert_eq!(
        value["states"]["q"]["states"]["a"]["on"]["r.*"],
        serde_json::json!({ "target": "#h", "reenter": true }),
        "{value}"
    );
    let deep = Statechart::new(
        "q",
        vec![State::compound(
            "q",
            "p",
            vec![
                State::parallel(
                    "p",
                    vec![
                        State::compound(
                            "r1",
                            "x",
                            vec![{
                                let mut s = State::atomic("x");
                                s.transitions = vec![Transition::new("go", "h")];
                                s
                            }],
                        ),
                        State::compound("r2", "y", vec![State::atomic("y")]),
                    ],
                ),
                {
                    let mut s = State::history("h", HistoryKind::Deep);
                    s.transitions = vec![Transition {
                        targets: vec!["x".into(), "y".into()],
                        ..Transition::eventless("x")
                    }];
                    s
                },
            ],
        )],
    );
    refused(to_xstate(&deep), "XStateMismatch::Domain");
}

#[test]
fn an_always_on_a_history_state_is_not_its_default() {
    // XState never runs a history node's transitions and takes the parent's
    // initial child.
    let json = r#"{"id":"m","initial":"q","states":{"q":{"on":{"BACK":"p.h"}},"p":{"initial":"a","states":{"a":{"on":{"TO_B":"b"}},"b":{"on":{"TO_A":"a"}},"h":{"history":"shallow","always":{"target":"b"}}}}}}"#;
    assert_eq!(targets_of(&parse_xstate(json).unwrap(), "h"), [vec!["a"]]);
    let err = refused(untrusted(json), "UnexpectedKey");
    assert!(
        matches!(&err, ScxmlError::UnexpectedKey { key, .. } if key == "always"),
        "{err:?}"
    );
    // A history state directly under the machine takes the machine's
    // initial state, as XState does; SCXML has no such history state.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"on":{"BACK":"h"}},"b":{},"h":{"history":true}}}"#;
    let chart = parse_xstate(json).unwrap();
    assert_eq!(targets_of(&chart, "h"), [vec!["a"]]);
    refused(untrusted(json), "OrphanHistory");
}

#[test]
fn a_history_default_with_actions_is_refused_by_to_xstate() {
    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="z"><state id="z"><transition event="in" target="h"/></state><state id="q" initial="a"><state id="a"/><state id="b"/><history id="h"><transition target="b"><raise event="restored"/></transition></history></state></scxml>"#).unwrap();
    let err = refused(to_xstate(&chart), "XStateMismatch::HistoryDefault");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::HistoryDefault { state }) if state == "h"),
        "{err:?}"
    );
}

#[test]
fn a_star_that_xstate_can_select_for_a_delay_is_refused() {
    // In another region of a parallel state: XState asks every region.
    let regions = Statechart::new(
        "p",
        vec![State::parallel(
            "p",
            vec![
                State::compound(
                    "r1",
                    "a1",
                    vec![
                        {
                            let mut s = State::atomic("a1");
                            s.transitions = vec![Transition::new("*", "a2")];
                            s
                        },
                        State::atomic("a2"),
                    ],
                ),
                State::compound(
                    "r2",
                    "b1",
                    vec![
                        {
                            let mut s = State::atomic("b1");
                            s.transitions = vec![Transition::eventless("b2").with_delay("PT1S")];
                            s
                        },
                        State::atomic("b2"),
                    ],
                ),
            ],
        )],
    );
    refused(to_xstate(&regions), "XStateMismatch::WildcardTakesDelay");
    // On the same state, or above it, when the delay's guards can fail.
    let guarded = |star_on_parent: bool| {
        let delayed = {
            let mut s = State::atomic("s");
            s.transitions = {
                let mut t = vec![
                    Transition::eventless("q")
                        .with_delay("PT1S")
                        .with_guard("ready"),
                ];
                if !star_on_parent {
                    t.push(Transition::new("*", "t"));
                }
                t
            };
            s
        };
        Statechart::new(
            "p",
            vec![
                {
                    let mut s = State::compound("p", "s", vec![delayed, State::atomic("q")]);
                    s.transitions = if star_on_parent {
                        vec![Transition::new("*", "t")]
                    } else {
                        Vec::new()
                    };
                    s
                },
                State::atomic("t"),
            ],
        )
    };
    for star_on_parent in [false, true] {
        refused(
            to_xstate(&guarded(star_on_parent)),
            "XStateMismatch::WildcardTakesDelay",
        );
    }
    // An unguarded delay on the same state is taken before the star.
    let mut unguarded = guarded(false);
    unguarded.states[0].children[0].transitions[0].guard = None;
    to_xstate(&unguarded).unwrap();
    // A descriptor in the xstate namespace is refused whatever its place.
    let chart = one_state(vec![
        Transition::eventless("x").with_delay("PT1S"),
        Transition::new("xstate.after", "y"),
    ]);
    let err = to_xstate(&chart).unwrap_err();
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::PlatformEvent { key }) if key == "xstate.after"),
        "{err:?}"
    );
}

#[test]
fn exact_keys_beside_wildcard_keys_of_states_active_together_are_refused() {
    for json in [
        // A wildcard on a child of the exact key's state.
        r#"{"id":"m","initial":"p","states":{"p":{"initial":"c","on":{"a":"q"},"states":{"c":{"on":{"a.*":{"target":"d","guard":"g"}}},"d":{}}},"q":{"type":"final"}}}"#,
        // A wildcard in another region of a parallel state.
        r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"r1":{"initial":"x","states":{"x":{"on":{"a":"y"}},"y":{}}},"r2":{"initial":"u","states":{"u":{"on":{"a.*":"v"}},"v":{}}}}}}}"#,
        // A wildcard whose part before .* is a token prefix of the exact key.
        r#"{"id":"m","initial":"p","states":{"p":{"initial":"c","on":{"a.*":"q"},"states":{"c":{"on":{"a.b":"d"}},"d":{}}},"q":{"type":"final"}}}"#,
    ] {
        for result in [parse_xstate(json), untrusted(json)] {
            refused(result, "XStateMismatch::MatchOrder");
        }
    }
    // Siblings of a compound state are never active together.
    let json = r#"{"id":"m","initial":"s","states":{"s":{"on":{"a":"x","go":"t"}},"t":{"on":{"a.*":"s"}},"x":{"type":"final"}}}"#;
    untrusted(json).unwrap();
}

#[test]
fn a_hash_segment_inside_a_path_is_split_again_as_xstate_splits_it() {
    // XState's getStateNode hands the segment "#a.b" to getStateNodeById,
    // which splits it at the unescaped dot into the id a and the child b.
    // A state "d" with the id "a.b" would be the target of a lookup of the
    // whole segment.
    let json = r#"{"id":"m","initial":"s","states":{"s":{"on":{"GO":"s.#a\\.b"}},"a":{"id":"a","initial":"b","states":{"b":{},"c":{}}},"d":{"id":"a.b"}}}"#;
    assert_eq!(targets_of(&parse_xstate(json).unwrap(), "s"), [vec!["b"]]);
    let json = r#"{"id":"m","initial":"s","states":{"s":{"on":{"GO":"t.#p\\.q"}},"t":{},"p":{"id":"p","initial":"r","states":{"r":{},"q":{"type":"final"}}}}}"#;
    assert_eq!(targets_of(&parse_xstate(json).unwrap(), "s"), [vec!["q"]]);
    // The strict entry, on a machine whose states are all reachable.
    let json = r##"{"id":"m","initial":"s","states":{"s":{"on":{"GO":"s.#a\\.c","N":"a.b"}},"a":{"id":"a","initial":"b","states":{"b":{"on":{"B":"#m.s"}},"c":{"type":"final"}}}}}"##;
    assert_eq!(targets_of(&untrusted(json).unwrap(), "s")[0], ["c"]);
}

#[test]
fn an_empty_id_is_read_as_no_id() {
    // XState takes `config.id || ...`, so "" gives the derived id.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"id":"","on":{"GO":"b"}},"b":{"id":"","type":"final"}}}"#;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        assert_eq!(targets_of(&chart, "a"), [vec!["b"]]);
    }
    let json = r##"{"id":"","initial":"a","states":{"a":{"on":{"GO":"#(machine).b"}},"b":{"type":"final"}}}"##;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        assert_eq!(targets_of(&chart, "a"), [vec!["b"]]);
    }
    // "#" names the id "", which no node has.
    let json = r##"{"id":"m","initial":"a","states":{"a":{"id":"","on":{"GO":"#"}}}}"##;
    for result in [parse_xstate(json), untrusted(json)] {
        assert!(
            matches!(result, Err(ScxmlError::UnknownTarget { .. })),
            "{result:?}"
        );
    }
}

#[test]
fn states_under_a_final_or_history_node_are_refused() {
    for (json, state) in [
        (
            r##"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"#x"}},"b":{"id":"x"},"f":{"type":"final","states":{"c":{"id":"x"}}}}}"##,
            "f",
        ),
        (
            r##"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{"on":{"GO":"#x"}},"h":{"type":"history","states":{"c":{"id":"x"}}}}},"b":{"id":"x"}}}"##,
            "h",
        ),
    ] {
        for result in [parse_xstate(json), untrusted(json)] {
            let err = refused(result, "ChildrenNotAllowed");
            assert!(
                matches!(&err, ScxmlError::ChildrenNotAllowed(id) if id == state),
                "{err:?}"
            );
        }
    }
    // An empty states object holds nothing.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"f"}},"f":{"type":"final","states":{}}}}"#;
    parse_xstate(json).unwrap();
    untrusted(json).unwrap();
}

#[test]
fn event_keys_with_an_empty_token_are_refused() {
    // XState matches token by token, and an empty token is a token; SCXML
    // reads "a." as "a".
    for key in ["a..*", "a.", ".*", "a..b", ".a"] {
        let json = format!(
            r#"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"{key}":"x"}}}},"x":{{}}}}}}"#
        );
        for result in [parse_xstate(&json), untrusted(&json)] {
            let err = refused(result, "XStateMismatch::EventKey");
            assert_eq!(
                pointer_of(&err),
                Some(format!("/states/s/on/{key}").as_str())
            );
        }
    }
}

#[test]
fn the_key_proto_is_refused_in_both_directions() {
    // XState's mapValues assigns `result["__proto__"]`, which sets the
    // prototype of the states object: the state is never entered.
    let chart = Statechart::new(
        "p",
        vec![State::parallel(
            "p",
            vec![
                State::compound("__proto__", "a", vec![State::atomic("a")]),
                State::compound("r2", "b", vec![State::atomic("b")]),
            ],
        )],
    );
    refused(to_xstate(&chart), "XStateMismatch::UnusableId");
    let json = r#"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"__proto__":{"initial":"a","states":{"a":{}}},"r2":{"initial":"b","states":{"b":{}}}}}}}"#;
    for result in [parse_xstate(json), untrusted(json)] {
        let err = refused(result, "XStateMismatch::UnusableId");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::UnusableId { id }) if id == "__proto__"),
            "{err:?}"
        );
    }
}

#[test]
fn the_strict_entry_refuses_a_star_key_in_its_identifier_check() {
    let json = r#"{"id":"m","initial":"s","states":{"s":{"on":{"*":"x"}},"x":{"type":"final"}}}"#;
    assert_eq!(parse_xstate(json).unwrap().states[0].transitions.len(), 1);
    let err = untrusted(json).unwrap_err().to_string();
    assert!(err.contains("event name '*'"), "{err}");
}

#[test]
fn after_keys_are_digits_or_names_that_cannot_be_durations() {
    // A key that starts like a duration (after an optional sign: P or p, a
    // digit or a decimal point) and is not all digits is refused; XState
    // reads some as whole milliseconds and the rest as names.
    for key in [
        "1e3", "0x10", "1000.0", "PT1S", "P1D", "PT", "pt1s", "Pause", "PTimer", "+5", "-1", ".5",
    ] {
        let json = format!(
            r#"{{"id":"m","initial":"w","states":{{"w":{{"after":{{"{key}":"x"}}}},"x":{{}}}}}}"#
        );
        refused(parse_xstate(&json), "XStateMismatch::Delay");
    }
    for key in [" 10", ""] {
        let json = format!(
            r#"{{"id":"m","initial":"w","states":{{"w":{{"after":{{"{key}":"x"}}}},"x":{{}}}}}}"#
        );
        refused(parse_xstate(&json), "XStateMismatch::Delay");
    }
    // Other names stay names on the lenient entries; the strict entry reads
    // durations only and refuses a name by name.
    let json = r#"{"id":"m","initial":"w","states":{"w":{"after":{"timeout":"x","$slow":"x"}},"x":{"type":"final"}}}"#;
    let chart = parse_xstate(json).unwrap();
    let delays: Vec<_> = chart.states[0]
        .transitions
        .iter()
        .map(|t| t.delay.as_deref().unwrap())
        .collect();
    assert_eq!(delays, ["timeout", "$slow"]);
    refused(untrusted(json), "XStateMismatch::Delay");
}

#[test]
fn delays_that_start_like_durations_are_converted_or_refused() {
    let with_delay = |delay: &str| one_state(vec![Transition::eventless("x").with_delay(delay)]);
    let value = json_of(&with_delay("PT1S "));
    assert_eq!(value["states"]["s"]["after"]["1000"], "#x", "{value}");
    for delay in [
        "PT1,5S",
        "P1DT",
        "PT00:00:01",
        "PT",
        "P1,S",
        "PT,5S",
        "PT.5S",
        "PT+1S",
        "P-1D",
        "PTS",
        "PD",
        "PTimer",
        "Pause",
        "-PT1S",
        "pt1s",
    ] {
        let err = refused(to_xstate(&with_delay(delay)), "XStateMismatch::Delay");
        assert_eq!(
            to_xstate_value(&with_delay(delay)).unwrap_err(),
            err,
            "{delay}"
        );
    }
    // A name that does not start like a duration stays a name.
    let value = json_of(&with_delay("timeout"));
    assert_eq!(value["states"]["s"]["after"]["timeout"], "#x", "{value}");
}

#[test]
fn an_event_with_no_descriptor_is_refused_or_left_out() {
    for event in ["", "  "] {
        let chart = one_state(vec![Transition::new(event, "x")]);
        let err = refused(to_xstate(&chart), "EmptyEventDescriptor");
        assert_eq!(to_xstate_value(&chart).unwrap_err(), err);
    }
}

#[test]
fn the_machine_initial_may_be_an_object() {
    let json = r#"{"id":"m","initial":{"target":"b"},"states":{"a":{"type":"final"},"b":{"on":{"GO":"a"}}}}"#;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        assert_eq!(chart.initial, ["b"]);
    }
    // With actions, the initial is read through the state of the machine's
    // own keys.
    let json = r#"{"id":"m","initial":{"target":"b","actions":["x"]},"states":{"a":{},"b":{}}}"#;
    let chart = parse_xstate(json).unwrap();
    assert_eq!(chart.states[0].initial, ["b"]);
    assert_eq!(chart.states[0].initial_actions, [Action::custom("x")]);
}

#[test]
fn a_compound_state_without_initial_is_refused_by_the_strict_entry() {
    // XState's StateNode throws "No initial state specified".
    let json = r#"{"id":"m","initial":"p","states":{"p":{"states":{"a":{},"b":{}}}}}"#;
    assert_eq!(parse_xstate(json).unwrap().states[0].initial, ["a"]);
    let err = refused(untrusted(json), "MissingKey");
    assert!(
        matches!(&err, ScxmlError::MissingKey { pointer, key: "initial" } if pointer == "/states/p"),
        "{err:?}"
    );
}

#[test]
fn chart_ids_that_collide_after_renaming_are_refused() {
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","states":{"a":{}}},"q":{"initial":"a","states":{"a":{}}},"p.a":{"id":"z"}}}"#;
    let err = refused(parse_xstate(json), "DuplicateStateId");
    assert!(
        matches!(&err, ScxmlError::DuplicateStateId { id, .. } if id == "p.a"),
        "{err:?}"
    );
}

#[test]
fn an_exact_key_read_and_written_back_is_a_wildcard_key() {
    let text = example("document_lifecycle.xstate.json");
    let input: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert!(input["states"]["draft"]["on"].get("submit").is_some());
    let output = json_of(&parse_xstate(&text).unwrap());
    let on = output["states"]["draft"]["on"].as_object().unwrap();
    assert!(on.contains_key("submit.*"), "{on:?}");
    assert!(!on.contains_key("submit"), "{on:?}");
}

/// A machine whose states nest `depth` levels below the top-level state,
/// the deepest one an empty object.
fn nested_text(depth: usize) -> String {
    let mut text = String::from(r#"{"id":"m","initial":"s0","states":{"s0":"#);
    for i in 1..=depth {
        text += &format!(r#"{{"initial":"s{i}","states":{{"s{i}":"#);
    }
    text += "{}";
    for _ in 1..=depth {
        text += "}}";
    }
    text += "}}";
    text
}

#[test]
fn the_text_entries_read_to_the_nesting_their_json_reader_reaches() {
    // A state at depth d is an object at nesting 2d + 3; the text is read
    // to the bound, twice the depth limit plus 172, whatever serde_json's
    // own recursion limit, and the depth limit refuses deeper states.
    assert!(
        parse_xstate(&nested_text(64))
            .unwrap()
            .find_state("s64")
            .is_some()
    );
    let err = refused(parse_xstate(&nested_text(65)), "DepthLimitExceeded");
    assert!(
        matches!(&err, ScxmlError::DepthLimitExceeded { state, limit: 64 } if state == "s65"),
        "{err:?}"
    );
    // Nesting outside the states is bounded by the same bound: 300 levels.
    let context = |levels: usize| {
        format!(
            r#"{{"id":"m","initial":"a","context":{{"x":{}0{}}},"states":{{"a":{{}}}}}}"#,
            "[".repeat(levels - 2),
            "]".repeat(levels - 2)
        )
    };
    parse_xstate(&context(300)).unwrap();
    let err = refused(parse_xstate(&context(301)), "LimitExceeded::JsonNesting");
    assert!(
        matches!(
            err,
            ScxmlError::LimitExceeded {
                limit: 300,
                actual: 301,
                ..
            }
        ),
        "{err:?}"
    );
    // A value is read to the same bound.
    let value: serde_json::Value = {
        let mut v = serde_json::json!({});
        for i in (1..=64).rev() {
            v = serde_json::json!({ "initial": format!("s{i}"), "states": { format!("s{i}"): v } });
        }
        serde_json::json!({ "id": "m", "initial": "s0", "states": { "s0": v } })
    };
    assert!(
        parse_xstate_value(value)
            .unwrap()
            .find_state("s64")
            .is_some()
    );
}
/// The refusal names constructed in `source` outside its unit tests and
/// its comments: `ScxmlError::<Variant>`, `XStateGap::<Value>` as
/// `XStateMismatch::<Value>` and `Limit::<Value>` as
/// `LimitExceeded::<Value>`.
fn constructions(source: &str) -> Vec<String> {
    let code = source.split("#[cfg(test)]\nmod tests").next().unwrap();
    let mut out = Vec::new();
    for line in code.lines() {
        let line = line.split("//").next().unwrap_or("");
        for (prefix, name) in [
            ("ScxmlError::", ""),
            ("XStateGap::", "XStateMismatch::"),
            ("Limit::", "LimitExceeded::"),
        ] {
            for (at, _) in line.match_indices(prefix) {
                // `XStateGap::` inside `ScxmlError::` is not a construction.
                if line[..at].ends_with("crate::error::") {
                    continue;
                }
                let rest = &line[at + prefix.len()..];
                let value: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric())
                    .collect();
                if value.is_empty()
                    || (prefix == "ScxmlError::"
                        && matches!(value.as_str(), "XStateMismatch" | "LimitExceeded"))
                {
                    continue;
                }
                out.push(format!("{name}{value}"));
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The names the "# Refusals" list of the rustdoc of the public function
/// `name` of `source` gives, one per line `- \`Name\`: ...`.
fn documented_refusals(source: &str, name: &str) -> Vec<String> {
    let mut block: Vec<&str> = Vec::new();
    for line in source.lines() {
        let line = line.trim_start();
        if let Some(text) = line.strip_prefix("///") {
            block.push(text.trim());
        } else if line.starts_with(&format!("pub fn {name}(")) {
            let at = block
                .iter()
                .position(|l| *l == "# Refusals")
                .unwrap_or_else(|| panic!("{name} has no # Refusals"));
            return block[at..]
                .iter()
                .filter_map(|l| l.strip_prefix("- `"))
                .filter_map(|l| l.split('`').next())
                .map(str::to_string)
                .collect();
        } else {
            block.clear();
        }
    }
    panic!("no public function {name}");
}

/// The refusal of every entry of the bridge, by name (see
/// `refusal_name`), the entries that can return it (`L` for the lenient
/// readers, `S` for `parse_xstate_untrusted` before its check, `X` for the
/// writers), and whether it refuses a machine XState runs.
const REFUSALS: &[(&str, &str, bool)] = &[
    ("XState", "LSX", false),
    ("LimitExceeded::JsonNesting", "LS", false),
    ("LimitExceeded::ActionNesting", "LSX", false),
    ("LimitExceeded::InputBytes", "S", false),
    ("LimitExceeded::States", "S", false),
    ("LimitExceeded::Transitions", "S", false),
    ("LimitExceeded::EffectiveTransitions", "S", false),
    ("LimitExceeded::Actions", "SX", false),
    ("LimitExceeded::InheritedActions", "S", false),
    ("LimitExceeded::InheritedTargets", "S", false),
    ("DepthLimitExceeded", "LSX", false),
    ("InvalidValue", "LS", true),
    ("UnexpectedKey", "LS", true),
    ("MissingKey", "LS", false),
    ("DuplicateStateId", "LSX", true),
    ("DuplicateId", "X", false),
    ("EmptyStateId", "X", false),
    ("EmptyEventDescriptor", "X", false),
    ("ChildrenNotAllowed", "LS", true),
    ("CompoundNoInitial", "LSX", false),
    ("UnknownTarget", "LSX", false),
    ("UnknownInitial", "S", false),
    ("InvalidInitial", "S", false),
    ("InitialNotAllowed", "SX", false),
    ("HistoryHasActions", "S", false),
    ("OrphanHistory", "SX", false),
    ("HistorySeveralTransitions", "X", false),
    ("HistoryTransitionConditional", "X", false),
    ("HistoryTransitionWithoutTarget", "X", false),
    ("HistoryTargetOutsideParent", "LSX", true),
    ("UnsafeIdentifier", "S", false),
    ("UnsafeText", "S", false),
    ("XStateMismatch::EventKey", "LSX", true),
    ("XStateMismatch::MatchOrder", "LSX", true),
    ("XStateMismatch::WildcardBelowDelay", "LSX", true),
    ("XStateMismatch::WildcardTakesDelay", "X", false),
    ("XStateMismatch::Domain", "LSX", true),
    ("XStateMismatch::Delay", "LSX", true),
    ("XStateMismatch::DelayCollision", "LS", true),
    ("XStateMismatch::KeyOrder", "X", false),
    ("XStateMismatch::MachineId", "LSX", false),
    ("XStateMismatch::Initial", "X", false),
    ("XStateMismatch::EventWithDelay", "X", false),
    ("XStateMismatch::Quorum", "X", false),
    ("XStateMismatch::DataSrc", "X", false),
    ("XStateMismatch::DataValue", "X", false),
    ("XStateMismatch::StateData", "X", false),
    ("XStateMismatch::RepeatedParam", "X", false),
    ("XStateMismatch::ReservedAction", "X", false),
    ("XStateMismatch::ChartAttribute", "X", false),
    ("XStateMismatch::NoReenter", "LS", true),
    ("XStateMismatch::UnusableId", "LSX", true),
    ("XStateMismatch::ChartScript", "X", false),
    ("XStateMismatch::DoneData", "X", false),
    ("XStateMismatch::DatamodelLanguage", "X", false),
    ("XStateMismatch::Completion", "LSX", true),
    ("XStateMismatch::HistoryDefault", "LSX", true),
    ("XStateMismatch::PlatformEvent", "SX", true),
    ("XStateMismatch::TargetSet", "LSX", true),
    ("XStateMismatch::Extension", "X", false),
    ("XStateMismatch::EventlessOrder", "S", true),
    ("XStateMismatch::RegionInitial", "S", true),
    ("XStateMismatch::RestoredInitial", "S", true),
];

#[test]
fn every_refusal_is_a_variant_its_entries_document() {
    let import = include_str!("../src/xstate/import.rs");
    let export = include_str!("../src/xstate/export.rs");
    let module = include_str!("../src/xstate.rs");
    let named = |name: &str| REFUSALS.iter().find(|(n, _, _)| *n == name);
    // Each construction is in the table, under a letter of its file.
    let mut built: Vec<String> = Vec::new();
    for (source, letters) in [(import, "LS"), (export, "X")] {
        for name in constructions(source) {
            let (_, entries, _) =
                named(&name).unwrap_or_else(|| panic!("{name} is built and not in the table"));
            assert!(
                entries.chars().any(|e| letters.contains(e)),
                "{name} is built in a file of no entry of {entries}"
            );
            built.push(name);
        }
    }
    let lenient = documented_refusals(import, "parse_xstate");
    let strict = documented_refusals(import, "parse_xstate_untrusted");
    let writers = documented_refusals(export, "to_xstate");
    // The section of the module documentation that names the refusals of
    // machines XState runs.
    let differ = module
        .split("# Where the two formats differ")
        .nth(1)
        .and_then(|rest| rest.split("These the readers read").next())
        .expect("the module documentation names the refusals of valid XState");
    for (name, entries, valid) in REFUSALS {
        assert!(
            built.iter().any(|b| b == name),
            "{name} is in the table and built nowhere"
        );
        for (letter, list) in [('L', &lenient), ('X', &writers)] {
            if entries.contains(letter) {
                assert!(
                    list.iter().any(|n| n == name),
                    "{name} is not in the refusals of {letter}"
                );
            }
        }
        if entries.contains('S') {
            assert!(
                strict.iter().chain(&lenient).any(|n| n == name),
                "{name} is not in the refusals of S"
            );
        }
        // The column is checked against the module documentation.
        assert_eq!(
            differ.contains(&format!("`{name}`")),
            *valid,
            "{name}: the module documentation and the table part on whether it refuses valid XState"
        );
    }
    for name in lenient.iter().chain(&strict).chain(&writers) {
        assert!(
            named(name).is_some(),
            "{name} is documented and not in the table"
        );
    }
}

/// The name of a refusal: the variant's name, followed for `XStateMismatch`
/// by its gap's value and for `LimitExceeded` by its quantity. Every match
/// is exhaustive, so a later variant or value fails to compile here.
fn refusal_name(err: &ScxmlError) -> String {
    use scxml::{Limit, XStateGap};
    let name = match err {
        ScxmlError::Xml(_) => "Xml",
        ScxmlError::Json(_) => "Json",
        ScxmlError::MissingAttribute { .. } => "MissingAttribute",
        ScxmlError::InvalidAttribute { .. } => "InvalidAttribute",
        ScxmlError::XState(_) => "XState",
        ScxmlError::Archive(_) => "Archive",
        ScxmlError::OutputRefused => "OutputRefused",
        ScxmlError::ForbiddenDeclaration => "ForbiddenDeclaration",
        ScxmlError::UnexpectedElement { .. } => "UnexpectedElement",
        ScxmlError::UnexpectedAttribute { .. } => "UnexpectedAttribute",
        ScxmlError::MissingElement { .. } => "MissingElement",
        ScxmlError::UnexpectedKey { .. } => "UnexpectedKey",
        ScxmlError::MissingKey { .. } => "MissingKey",
        ScxmlError::InvalidValue { .. } => "InvalidValue",
        ScxmlError::XStateMismatch { gap, .. } => {
            let gap = match gap {
                XStateGap::EventKey { .. } => "EventKey",
                XStateGap::MatchOrder { .. } => "MatchOrder",
                XStateGap::WildcardBelowDelay { .. } => "WildcardBelowDelay",
                XStateGap::Domain { .. } => "Domain",
                XStateGap::Delay { .. } => "Delay",
                XStateGap::DelayCollision { .. } => "DelayCollision",
                XStateGap::KeyOrder { .. } => "KeyOrder",
                XStateGap::MachineId { .. } => "MachineId",
                XStateGap::Initial { .. } => "Initial",
                XStateGap::EventWithDelay => "EventWithDelay",
                XStateGap::Quorum => "Quorum",
                XStateGap::DataSrc { .. } => "DataSrc",
                XStateGap::DataValue { .. } => "DataValue",
                XStateGap::StateData { .. } => "StateData",
                XStateGap::RepeatedParam { .. } => "RepeatedParam",
                XStateGap::ReservedAction { .. } => "ReservedAction",
                XStateGap::ChartAttribute { .. } => "ChartAttribute",
                XStateGap::NoReenter { .. } => "NoReenter",
                XStateGap::UnusableId { .. } => "UnusableId",
                XStateGap::ChartScript => "ChartScript",
                XStateGap::DoneData { .. } => "DoneData",
                XStateGap::DatamodelLanguage => "DatamodelLanguage",
                XStateGap::Completion { .. } => "Completion",
                XStateGap::HistoryDefault { .. } => "HistoryDefault",
                XStateGap::PlatformEvent { .. } => "PlatformEvent",
                XStateGap::TargetSet { .. } => "TargetSet",
                XStateGap::WildcardTakesDelay { .. } => "WildcardTakesDelay",
                XStateGap::Extension { .. } => "Extension",
                XStateGap::EventlessOrder { .. } => "EventlessOrder",
                XStateGap::RegionInitial { .. } => "RegionInitial",
                XStateGap::RestoredInitial { .. } => "RestoredInitial",
            };
            return format!("XStateMismatch::{gap}");
        }
        ScxmlError::DepthLimitExceeded { .. } => "DepthLimitExceeded",
        ScxmlError::LimitExceeded { what, .. } => {
            let what = match what {
                Limit::InputBytes => "InputBytes",
                Limit::States => "States",
                Limit::Transitions => "Transitions",
                Limit::Actions => "Actions",
                Limit::ActionNesting => "ActionNesting",
                Limit::EffectiveTransitions => "EffectiveTransitions",
                Limit::InheritedActions => "InheritedActions",
                Limit::InheritedTargets => "InheritedTargets",
                Limit::Targets => "Targets",
                Limit::TransitionTargets => "TransitionTargets",
                Limit::AttributeBytes => "AttributeBytes",
                Limit::NameBytes => "NameBytes",
                Limit::NamespaceBindings => "NamespaceBindings",
                Limit::ElementNesting => "ElementNesting",
                Limit::JsonNesting => "JsonNesting",
                Limit::EntryIds => "EntryIds",
                Limit::HistorySteps => "HistorySteps",
            };
            return format!("LimitExceeded::{what}");
        }
        ScxmlError::UnsafeIdentifier { .. } => "UnsafeIdentifier",
        ScxmlError::UnsafeText { .. } => "UnsafeText",
        ScxmlError::UnknownTarget { .. } => "UnknownTarget",
        ScxmlError::DuplicateStateId { .. } => "DuplicateStateId",
        ScxmlError::InvalidInitial(_) => "InvalidInitial",
        ScxmlError::UnknownInitial { .. } => "UnknownInitial",
        ScxmlError::InitialNotDescendant { .. } => "InitialNotDescendant",
        ScxmlError::IllegalInitialSet { .. } => "IllegalInitialSet",
        ScxmlError::IllegalTargetSet { .. } => "IllegalTargetSet",
        ScxmlError::FinalHasTransitions(_) => "FinalHasTransitions",
        ScxmlError::CompoundNoInitial(_) => "CompoundNoInitial",
        ScxmlError::ParallelWithoutRegion(_) => "ParallelWithoutRegion",
        ScxmlError::FinalInParallel { .. } => "FinalInParallel",
        ScxmlError::OrphanHistory(_) => "OrphanHistory",
        ScxmlError::ChildrenNotAllowed(_) => "ChildrenNotAllowed",
        ScxmlError::InitialNotAllowed(_) => "InitialNotAllowed",
        ScxmlError::InitialActionsWithoutTarget(_) => "InitialActionsWithoutTarget",
        ScxmlError::HistoryHasActions(_) => "HistoryHasActions",
        ScxmlError::ContentNotAllowed { .. } => "ContentNotAllowed",
        ScxmlError::EmptyStateId { .. } => "EmptyStateId",
        ScxmlError::InvalidDelay { .. } => "InvalidDelay",
        ScxmlError::EmptyEventDescriptor { .. } => "EmptyEventDescriptor",
        ScxmlError::InternalTargetNotDescendant { .. } => "InternalTargetNotDescendant",
        ScxmlError::ZeroQuorum { .. } => "ZeroQuorum",
        ScxmlError::ConflictingTransitions { .. } => "ConflictingTransitions",
        ScxmlError::HistorySeveralTransitions(_) => "HistorySeveralTransitions",
        ScxmlError::HistoryTransitionConditional(_) => "HistoryTransitionConditional",
        ScxmlError::HistoryTransitionWithoutTarget(_) => "HistoryTransitionWithoutTarget",
        ScxmlError::HistoryTargetOutsideParent { .. } => "HistoryTargetOutsideParent",
        ScxmlError::HistoryDefaultCycle(_) => "HistoryDefaultCycle",
        ScxmlError::DuplicateId { .. } => "DuplicateId",
        ScxmlError::BlankIfCondition { .. } => "BlankIfCondition",
        ScxmlError::Unreachable(_) => "Unreachable",
        ScxmlError::Deadlock(_) => "Deadlock",
        ScxmlError::ErrorsOmitted { .. } => "ErrorsOmitted",
        ScxmlError::Ir(_) => "Ir",
        ScxmlError::SimNoTransition { .. } => "SimNoTransition",
        ScxmlError::SimFinal { .. } => "SimFinal",
        ScxmlError::SimGuardBlocked { .. } => "SimGuardBlocked",
        ScxmlError::SimQuorumBlocked { .. } => "SimQuorumBlocked",
        ScxmlError::SimStep(_) => "SimStep",
    };
    name.to_string()
}

/// The refusal of `result`, which must be the one named `name` (see
/// `refusal_name`).
fn refused<T: std::fmt::Debug>(result: scxml::Result<T>, name: &str) -> ScxmlError {
    let err = result.expect_err(name);
    assert_eq!(refusal_name(&err), name, "{err:?}");
    err
}

/// The JSON Pointer a refusal of a reader carries.
fn pointer_of(err: &ScxmlError) -> Option<&str> {
    match err {
        ScxmlError::UnexpectedKey { pointer, .. }
        | ScxmlError::MissingKey { pointer, .. }
        | ScxmlError::InvalidValue { pointer, .. } => Some(pointer),
        ScxmlError::XStateMismatch { pointer, .. } => pointer.as_deref(),
        _ => None,
    }
}

/// A machine with a parallel state `P` (regions `r1` with `a` and `b`, `r2`
/// with `x` and `y`) and a state `s` whose `GO` names `targets`.
fn machine_with_targets(targets: &str) -> String {
    format!(
        r##"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"GO":{{"target":{targets}}}}}}},"P":{{"id":"P","type":"parallel","on":{{"OUT":"s"}},"states":{{"r1":{{"initial":"a","states":{{"a":{{"id":"a","on":{{"N1":"b"}}}},"b":{{"id":"b","on":{{"N1":"a"}}}}}}}},"r2":{{"id":"r2","initial":"x","states":{{"x":{{"id":"x","on":{{"N2":"y"}}}},"y":{{"id":"y","on":{{"N2":"x"}}}}}}}}}}}}}}}}"##
    )
}

#[test]
fn targets_xstate_does_not_enter_as_one_configuration_are_refused() {
    // Two states of one compound state: see
    // `two_states_of_one_compound_state_are_refused_by_every_entry_and_the_writers`.
    // A target above another: the lenient entries refuse it too, but for a
    // parallel state listed after every target below it (see
    // `the_lenient_entries_drop_a_parallel_state_listed_after_the_targets_below_it_with_a_warning`).
    for targets in [
        r##"["#y","#P"]"##,
        r##"["#b","#y","#P"]"##,
        r##"["#P","#y"]"##,
        r##"["#b","#P","#y"]"##,
        r##"["#r2","#y"]"##,
        r##"["#y","#r2"]"##,
    ] {
        refused(
            untrusted(&machine_with_targets(targets)),
            "XStateMismatch::TargetSet",
        );
    }
    for targets in [
        r##"["#b","#y"]"##,
        r##"["#y","#y"]"##,
        r##"["#y"]"##,
        r##"["#P"]"##,
    ] {
        let json = machine_with_targets(targets);
        let chart = untrusted(&json).unwrap_or_else(|e| panic!("{targets}: {e}"));
        to_xstate(&chart).unwrap_or_else(|e| panic!("{targets}: {e}"));
    }
    // A history default is held to the same rule.
    let json = r##"{"id":"m","initial":"x","states":{"x":{"on":{"GO":"p.h"}},"p":{"initial":"a","on":{"OUT":"x"},"states":{"a":{"on":{"N":"b"}},"b":{"on":{"N":"a"}},"h":{"type":"history","target":["a","b"]}}}}}"##;
    refused(untrusted(json), "XStateMismatch::TargetSet");
}

/// [`machine_with_targets`]'s machine with the history state `h`, of the
/// kind `history` (`"shallow"` or `"deep"`), a child of the parallel state
/// `P`, and the row of `s` on `GO` naming `targets`.
fn machine_with_history_of_p(history: &str, targets: &str) -> String {
    machine_with_targets(targets).replacen(
        r#""states":{"r1":"#,
        &format!(r#""states":{{"h":{{"id":"h","type":"history","history":"{history}"}},"r1":"#),
        1,
    )
}

#[test]
fn the_lenient_entries_read_a_history_state_beside_a_state_of_its_parallel_parent_and_validation_refuses_it()
 {
    // A deep history of `P` beside `y`: a record may run through `x`, the
    // other state of `y`'s region, so the list is no legal state
    // specification in that run. The lenient entries read the machine as
    // written, and validation refuses what they hand back; the strict
    // entry refuses it through its validation; the writer writes it.
    for (targets, first, second) in [
        (r##"["#h","#y"]"##, "h", "y"),
        (r##"["#y","#h"]"##, "y", "h"),
    ] {
        let json = machine_with_history_of_p("deep", targets);
        let expected = ScxmlError::IllegalTargetSet {
            state: "s".into(),
            transition: 0,
            first: first.into(),
            second: second.into(),
        };
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        let limits = InputLimits::default();
        let (chart, _) =
            parse_xstate_with_warnings(&json).unwrap_or_else(|e| panic!("{targets}: {e}"));
        let read = [
            Ok(chart.clone()),
            parse_xstate(&json),
            parse_xstate_with(&json, &limits).map(|(c, _)| c),
            parse_xstate_value(value.clone()),
            parse_xstate_value_with_warnings(value.clone()).map(|(c, _)| c),
            parse_xstate_value_with(value, &limits).map(|(c, _)| c),
        ];
        for (entry, read) in read.into_iter().enumerate() {
            let read = read.unwrap_or_else(|e| panic!("{targets}, entry {entry}: {e}"));
            assert_eq!(
                scxml::validate(&read),
                Err(expected.clone()),
                "{targets}, entry {entry}"
            );
        }
        assert_eq!(untrusted(&json), Err(expected), "{targets}");
        to_xstate(&chart).unwrap_or_else(|e| panic!("{targets}: {e}"));
    }
    // A shallow history of `P` beside a region: every record and the
    // default hold every region, so every entry reads it and validation
    // admits it.
    for targets in [r##"["#h","#r2"]"##, r##"["#r2","#h"]"##] {
        let json = machine_with_history_of_p("shallow", targets);
        let chart = untrusted(&json).unwrap_or_else(|e| panic!("{targets}: {e}"));
        assert_eq!(scxml::validate(&chart), Ok(()), "{targets}");
        let (lenient, _) =
            parse_xstate_with_warnings(&json).unwrap_or_else(|e| panic!("{targets}: {e}"));
        assert_eq!(scxml::validate(&lenient), Ok(()), "{targets}");
        to_xstate(&chart).unwrap_or_else(|e| panic!("{targets}: {e}"));
    }
}

#[test]
fn the_exporter_writes_the_targets_of_the_chart_and_adds_none() {
    // The exporter never adds a target to a transition, such as the parallel
    // state above a target, and never moves one: every transition it writes
    // holds the chart's targets, each as `#id`, in the chart's order.
    fn check(states: &[State], json: &serde_json::Value) {
        for state in states {
            let node = &json[state.id.as_str()];
            let mut written: Vec<Vec<String>> = Vec::new();
            let mut collect = |value: &serde_json::Value| {
                let items = match value {
                    serde_json::Value::Array(items) => items.clone(),
                    other => vec![other.clone()],
                };
                for item in items {
                    let target = match &item {
                        serde_json::Value::String(text) => serde_json::json!(text),
                        object => object["target"].clone(),
                    };
                    written.push(match target {
                        serde_json::Value::Null => vec![],
                        serde_json::Value::String(text) => vec![text],
                        other => other
                            .as_array()
                            .unwrap()
                            .iter()
                            .map(|t| t.as_str().unwrap().to_string())
                            .collect(),
                    });
                }
            };
            for key in ["on", "after"] {
                for value in node[key].as_object().into_iter().flat_map(|o| o.values()) {
                    collect(value);
                }
            }
            if !node["always"].is_null() {
                collect(&node["always"]);
            }
            if matches!(state.kind, StateKind::History(_)) && !node["target"].is_null() {
                collect(&serde_json::json!({ "target": node["target"] }));
            }
            let mut expected: Vec<Vec<String>> = Vec::new();
            for t in &state.transitions {
                let targets: Vec<String> = t.targets.iter().map(|id| format!("#{id}")).collect();
                // A transition with several event descriptors is written
                // under each of them.
                let times = t
                    .event
                    .as_deref()
                    .map_or(1, |e| e.split_whitespace().count());
                expected.extend(std::iter::repeat_n(targets, times));
            }
            written.sort();
            expected.sort();
            assert_eq!(written, expected, "state {}: {node}", state.id);
            check(&state.children, &node["states"]);
        }
    }
    let mut charts: Vec<Statechart> = Vec::new();
    for targets in [r##"["#b","#y"]"##, r##"["#y","#y"]"##, r##"["#P"]"##] {
        charts.push(parse_xstate(&machine_with_targets(targets)).unwrap());
    }
    for file in [
        "document_lifecycle.xstate.json",
        "onboarding_approval.xstate.json",
    ] {
        charts.push(parse_xstate(&example(file)).unwrap());
    }
    // From inside the parallel state, from the parallel state itself, into
    // a history state, internal and delayed transitions, and a history
    // default.
    charts.push(parse_xstate(r##"{"id":"m","initial":"P","states":{"P":{"id":"P","type":"parallel","on":{"R":{"target":["#b","#y"],"reenter":true},"OUT":"q"},"states":{"r1":{"initial":"a","states":{"a":{"id":"a","on":{"GO":{"target":"#b"},"N1":"b"},"after":{"1000":[{"guard":"g","target":"b"},{"target":"#b"}]}},"b":{"id":"b","always":{"guard":"g","target":"a"}}}},"r2":{"id":"r2","initial":"x","on":{"IN":".y"},"states":{"x":{"id":"x","on":{"N2":"y"}},"y":{"id":"y","on":{"N2":"x"}},"h":{"type":"history","history":"deep","target":"y"}}}}},"q":{"on":{"BACK":"P.r2.h","BOTH":{"target":["#b","P.r2.h"]}}}}}"##).unwrap());
    for chart in &charts {
        let json = json_of(chart);
        check(&chart.states, &json["states"]);
    }
    // A transition that would need another target to run as in SCXML, one
    // between regions, is refused, not rewritten.
    let json = r##"{"id":"m","initial":"P","states":{"P":{"type":"parallel","states":{"r1":{"initial":"a","states":{"a":{"on":{"GO":"#y"}}}},"r2":{"initial":"x","states":{"x":{},"y":{"id":"y"}}}}}}}"##;
    refused(parse_xstate(json), "XStateMismatch::Domain");
}

#[test]
fn the_empty_state_key_and_the_empty_initial_are_refused_by_the_strict_entry() {
    // XState asks a region for no transition while a state with the empty
    // key is its active child.
    let json = r##"{"id":"m","initial":"p","states":{"p":{"type":"parallel","on":{"STOP":"end"},"states":{"r1":{"initial":"a","states":{"a":{"on":{"GO":"#e1"}},"":{"id":"e1","on":{"E":{"actions":["act"]}}}}},"r2":{"initial":"x","states":{"x":{"on":{"GO2":"#e2"}},"":{"id":"e2"}}}}},"end":{"type":"final"}}}"##;
    let err = refused(untrusted(json), "UnexpectedKey");
    assert!(
        matches!(&err, ScxmlError::UnexpectedKey { key, .. } if key.is_empty()),
        "{err:?}"
    );
    parse_xstate(json).unwrap();
    // An initial that is the empty string is no initial to XState, which
    // then refuses the machine.
    let state = r##"{"id":"m","initial":"c","states":{"c":{"initial":"","states":{"z":{"type":"history"},"a":{"on":{"GO":"#j"}},"b":{}}},"j":{"id":"j","type":"final"}}}"##;
    let err = refused(untrusted(state), "InvalidValue");
    assert_eq!(pointer_of(&err), Some("/states/c/initial"));
    let chart = parse_xstate(state).unwrap();
    assert_eq!(chart.states[0].initial, ["a"]);
    let machine =
        r#"{"id":"m","initial":"","states":{"a":{"on":{"GO":"b"}},"b":{"type":"final"}}}"#;
    let err = refused(untrusted(machine), "InvalidValue");
    assert_eq!(pointer_of(&err), Some("/initial"));
    refused(parse_xstate(machine), "MissingKey");
    // The object form names the state with the empty key.
    let object = r#"{"id":"m","initial":{"target":""},"states":{"":{"on":{"GO":"b"}},"b":{"type":"final"}}}"#;
    assert_eq!(parse_xstate(object).unwrap().initial, [""]);
    refused(untrusted(object), "UnexpectedKey");
}

#[test]
fn node_ids_xstate_reads_as_wildcards_are_refused() {
    // A node id that is `*` or ends in `.*` is a wildcard in the node's own
    // delay and completion events; without an id the key ends the default
    // id. A `*` elsewhere is literal text.
    let region = |key: &str, id: Option<&str>| {
        let id = id.map(|i| format!(r#""id":"{i}","#)).unwrap_or_default();
        format!(
            r#"{{"id":"m","initial":"p","states":{{"p":{{"type":"parallel","states":{{"q":{{"after":{{"1000":{{"actions":["a"]}}}}}},"{key}":{{{id}"after":{{"1000":{{"actions":["b"]}}}}}}}}}}}}}}"#
        )
    };
    for (key, id) in [
        ("k", Some("*")),
        ("k", Some("x.*")),
        ("k", Some("a.b.*")),
        ("*", None),
        ("x.*", None),
    ] {
        refused(untrusted(&region(key, id)), "XStateMismatch::UnusableId");
        parse_xstate(&region(key, id)).unwrap();
    }
    for id in ["a*b", "*.a", "a.*.b", "x.**", "*a"] {
        untrusted(&region("k", Some(id))).unwrap();
    }
    // The exporter writes the chart id as the node id.
    for id in ["*", "x.*"] {
        let chart = Statechart::new("s", vec![State::atomic("s"), State::atomic(id)]);
        let err = refused(to_xstate(&chart), "XStateMismatch::UnusableId");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::UnusableId { id: i }) if i == id),
            "{id}: {err:?}"
        );
    }
    for id in ["a*b", "*.a", "a.*.b"] {
        let chart = Statechart::new("s", vec![State::atomic("s"), State::atomic(id)]);
        to_xstate(&chart).unwrap();
    }
}

#[test]
fn every_item_of_an_exported_transition_array_is_an_object() {
    // XState takes a string inside an array under `after` as a transition
    // with no target, so the exporter writes no bare target there, in any
    // position, and writes arrays under `on` and `always` the same way.
    let make = |target: &str, guard: bool, key: &str| {
        let t = match key {
            "on" => Transition::new("go", target),
            "after" => Transition::eventless(target).with_delay("PT1S"),
            _ => Transition::eventless(target),
        };
        if guard { t.with_guard("g") } else { t }
    };
    let cases: [(&str, &[(&str, bool)]); 4] = [
        ("first", &[("y", false), ("x", true)]),
        ("last", &[("x", true), ("y", false)]),
        ("middle", &[("x", true), ("y", false), ("x", true)]),
        ("both", &[("y", false), ("x", false)]),
    ];
    for (name, items) in cases {
        for key in ["after", "on", "always"] {
            let transitions = items
                .iter()
                .map(|(target, guard)| make(target, *guard, key))
                .collect();
            let chart = Statechart::new(
                "s",
                vec![
                    {
                        let mut s = State::atomic("s");
                        s.transitions = transitions;
                        s
                    },
                    State::atomic("x"),
                    State::atomic("y"),
                ],
            );
            let json = json_of(&chart);
            let s = &json["states"]["s"];
            let items = match key {
                "after" => &s["after"]["1000"],
                "on" => &s["on"]["go.*"],
                _ => &s["always"],
            };
            let items = items
                .as_array()
                .unwrap_or_else(|| panic!("{name} {key}: {s}"));
            for item in items {
                assert!(item.is_object(), "{name} {key}: {item}");
            }
            assert!(
                items
                    .iter()
                    .any(|i| i == &serde_json::json!({"target": "#y"})),
                "{name} {key}: {s}"
            );
        }
    }
    // One transition alone keeps the short form.
    let chart = Statechart::new(
        "s",
        vec![
            {
                let mut s = State::atomic("s");
                s.transitions = vec![make("y", false, "after")];
                s
            },
            State::atomic("y"),
        ],
    );
    assert_eq!(json_of(&chart)["states"]["s"]["after"]["1000"], "#y");
}

#[test]
fn a_string_inside_an_after_array_is_no_target() {
    // XState takes it as a transition with no target or action, which hides
    // the items after it; under `on`, `always` and `onDone` it is a target.
    let json = r##"{"id":"m","initial":"s","states":{"s":{"after":{"1000":[{"target":"#x","guard":"g"},"#y",{"target":"#x"}]}},"x":{"id":"x"},"y":{"id":"y"}}}"##;
    let err = refused(untrusted(json), "InvalidValue");
    assert!(
        matches!(&err, ScxmlError::InvalidValue { pointer, value } if pointer == "/states/s/after/1000/1" && value == "\"#y\""),
        "{err:?}"
    );
    let chart = parse_xstate(json).unwrap();
    let delayed = &chart.states[0].transitions;
    assert_eq!(delayed.len(), 3);
    assert!(delayed[1].targets.is_empty() && delayed[1].guard.is_none());
    assert!(delayed[1].actions.is_empty());
    assert_eq!(delayed[2].targets.as_slice(), ["x"]);
    for json in [
        r##"{"id":"m","initial":"s","states":{"s":{"on":{"e":[{"target":"#x","guard":"g"},"#y"]}},"x":{"id":"x","type":"final"},"y":{"id":"y","type":"final"}}}"##,
        r##"{"id":"m","initial":"s","states":{"s":{"always":[{"target":"#x","guard":"g"},"#y"]},"x":{"id":"x","type":"final"},"y":{"id":"y","type":"final"}}}"##,
        r##"{"id":"m","initial":"p","states":{"p":{"initial":"a","onDone":[{"target":"#x","guard":"g"},"#y"],"states":{"a":{"on":{"fin":"f"}},"f":{"type":"final"}}},"x":{"id":"x","type":"final"},"y":{"id":"y","type":"final"}}}"##,
    ] {
        let chart = untrusted(json).unwrap();
        let last = chart.states[0].transitions.last().unwrap();
        assert_eq!(last.targets.as_slice(), ["y"], "{json}");
    }
}

#[test]
fn state_keys_follow_javascript_order_at_the_array_index_bound() {
    // Object.keys lists canonical array indices ("0" to "4294967294")
    // first, ascending, and every other key after them in insertion order.
    let json = r#"{"id":"m","initial":"b","states":{"b":{},"4294967295":{},"00":{},"4294967294":{},"-1":{},"0":{},"1e3":{}," 1":{},"1.0":{}}}"#;
    let chart = parse_xstate(json).unwrap();
    let ids: Vec<&str> = chart.states.iter().map(|s| s.id.as_str()).collect();
    assert_eq!(
        ids,
        [
            "0",
            "4294967294",
            "b",
            "4294967295",
            "00",
            "-1",
            "1e3",
            " 1",
            "1.0"
        ]
    );
    let pair = |first: &str, second: &str| {
        Statechart::new(first, vec![State::atomic(first), State::atomic(second)])
    };
    for (first, second) in [
        ("4294967294", "0"),
        ("b", "0"),
        ("4294967295", "4294967294"),
        ("00", "0"),
    ] {
        refused(to_xstate(&pair(first, second)), "XStateMismatch::KeyOrder");
    }
    for (first, second) in [
        ("0", "4294967294"),
        ("4294967294", "b"),
        ("b", "4294967295"),
        ("4294967295", "00"),
        ("00", "b"),
    ] {
        to_xstate(&pair(first, second)).unwrap();
    }
}

#[test]
fn an_exact_key_beside_a_wildcard_key_of_equal_length_is_refused() {
    // getCandidates takes the exact key's transitions first for `a`, and
    // only the wildcard's for `a.b`, which the exact key reads as SCXML
    // takes too: every entry refuses the machine.
    let json =
        r#"{"id":"m","initial":"s","states":{"s":{"on":{"a.*":"y","a":"x"}},"x":{},"y":{}}}"#;
    let value: serde_json::Value = serde_json::from_str(json).unwrap();
    for result in [
        parse_xstate(json),
        parse_xstate_value(value),
        untrusted(json),
    ] {
        let err = refused(result, "XStateMismatch::MatchOrder");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::MatchOrder { first, second }) if first == "a" && second == "a.*"),
            "{err:?}"
        );
    }
}

#[test]
fn an_internal_transition_inside_a_region_is_written() {
    // Its domain is the region, not the parallel state.
    let chart = Statechart::new(
        "p",
        vec![State::parallel(
            "p",
            vec![
                {
                    let mut s =
                        State::compound("r1", "a", vec![State::atomic("a"), State::atomic("b")]);
                    s.transitions = vec![Transition::new("GO", "b").internal()];
                    s
                },
                State::compound("r2", "c", vec![State::atomic("c")]),
            ],
        )],
    );
    let back = parse_xstate(&to_xstate(&chart).unwrap()).unwrap();
    let r1 = back.find_state("r1").unwrap();
    assert_eq!(r1.transitions[0].transition_type, TransitionType::Internal);
    assert_eq!(targets_of(&back, "r1"), [vec!["b"]]);
}

#[test]
fn a_state_with_the_default_machine_id_is_refused_without_a_chart_name() {
    let chart = Statechart::new("(machine)", vec![State::atomic("(machine)")]);
    let err = refused(to_xstate(&chart), "XStateMismatch::MachineId");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::MachineId { id }) if id == "(machine)"),
        "{err:?}"
    );
    to_xstate(&chart.clone().with_name("m")).unwrap();
}

// ── Completions, history rows and depth ────────────────────────────────

#[test]
fn completions_of_parallel_states_and_their_regions_are_refused() {
    // The completion of a parallel state, and of a region of one, is
    // refused whatever the chart's shape: XState counts a final child of a
    // parallel state as a complete region.
    let nested = r#"{"id":"m","initial":"P","states":{"P":{"type":"parallel","onDone":"end","states":{"r3":{"initial":"f3","states":{"f3":{"type":"final"}}},"Q":{"type":"parallel","states":{"r1":{"initial":"a1","states":{"a1":{"on":{"go":"f1"}},"f1":{"type":"final"}}},"r2":{"initial":"f2","states":{"f2":{"type":"final"}}}}}}},"end":{"type":"final"}}}"#;
    // A region's completion, through an `on` key of its parallel parent.
    let region = r##"{"id":"m","initial":"P","states":{"P":{"type":"parallel","on":{"xstate.done.state.m.P.r1":"end"},"states":{"r1":{"initial":"a","states":{"a":{"on":{"go":"f"}},"f":{"type":"final"}}},"r2":{"initial":"b","states":{"b":{"on":{"stop":"#m.end"}}}}}},"end":{"type":"final"}}}"##;
    for json in [nested, region] {
        for result in [parse_xstate(json), untrusted(json)] {
            refused(result, "XStateMismatch::Completion");
        }
    }
    let chart = Statechart::new(
        "P",
        vec![
            {
                let mut s = State::parallel(
                    "P",
                    vec![
                        State::compound("r3", "f3", vec![State::final_state("f3")]),
                        State::parallel(
                            "Q",
                            vec![
                                State::compound(
                                    "r1",
                                    "a1",
                                    vec![
                                        {
                                            let mut s = State::atomic("a1");
                                            s.transitions = vec![Transition::new("go", "f1")];
                                            s
                                        },
                                        State::final_state("f1"),
                                    ],
                                ),
                                State::compound("r2", "f2", vec![State::final_state("f2")]),
                            ],
                        ),
                    ],
                );
                s.transitions = vec![Transition::new("done.state.P", "end")];
                s
            },
            State::final_state("end"),
        ],
    );
    refused(to_xstate(&chart), "XStateMismatch::Completion");
    // A final child of a parallel state: no SCXML form, and XState counts it
    // as a complete region.
    let final_child = Statechart::new(
        "P",
        vec![State::parallel(
            "P",
            vec![
                State::final_state("F"),
                State::compound("R", "a", vec![State::atomic("a")]),
            ],
        )],
    );
    refused(to_xstate(&final_child), "XStateMismatch::Completion");
    let json = r#"{"id":"m","initial":"P","states":{"P":{"type":"parallel","states":{"F":{"type":"final"},"R":{"initial":"a","states":{"a":{"on":{"go":"f"}},"f":{"type":"final"}}}}}}}"#;
    refused(untrusted(json), "XStateMismatch::Completion");
}

#[test]
fn a_completion_is_refused_only_when_a_state_that_can_complete_extends_its_id() {
    // editing and done are atomic and final: they raise no completion.
    let json = r#"{"id":"m","initial":"step1","states":{"step1":{"initial":"editing","onDone":"step2","states":{"editing":{"on":{"NEXT":"done"}},"done":{"type":"final"}}},"step2":{"initial":"editing","states":{"editing":{"on":{"NEXT":"done"}},"done":{"type":"final"}}}}}"#;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        let step1 = chart.find_state("step1").unwrap();
        assert_eq!(
            step1.transitions[0].event.as_deref(),
            Some("done.state.step1")
        );
    }
    let order = Statechart::new(
        "order",
        vec![
            {
                let mut s = State::compound(
                    "order",
                    "order.open",
                    vec![
                        {
                            let mut s = State::atomic("order.open");
                            s.transitions = vec![Transition::new("close", "order.closed")];
                            s
                        },
                        State::final_state("order.closed"),
                    ],
                );
                s.transitions = vec![Transition::new("done.state.order", "end")];
                s
            },
            State::final_state("end"),
        ],
    );
    let value = json_of(&order);
    assert_eq!(
        value["states"]["order"]["on"]["xstate.done.state.order"],
        "#end"
    );
}

#[test]
fn an_empty_on_done_or_always_is_no_transition() {
    // XState tests both for truth.
    let json = r##"{"id":"m","initial":"p","states":{"p":{"initial":"a","onDone":"","on":{"xstate.done.state.m.p":"q"},"states":{"a":{"on":{"GO":"f","SKIP":"#m.q"}},"f":{"type":"final"}}},"q":{"type":"final"}}}"##;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        assert_eq!(targets_of(&chart, "p"), [vec!["q"]]);
    }
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","always":"q","states":{"a":{"always":""}}},"q":{}}}"#;
    let chart = parse_xstate(json).unwrap();
    assert!(chart.find_state("a").unwrap().transitions.is_empty());
}

#[test]
fn a_completion_descriptor_is_not_built_from_an_id_with_an_empty_token() {
    for key in ["p.", "wait here"] {
        let json = format!(
            r#"{{"id":"m","initial":"{key}","states":{{"{key}":{{"initial":"p","onDone":"end","states":{{"p":{{"initial":"x","states":{{"x":{{"on":{{"go":"f"}}}},"f":{{"type":"final"}}}}}}}}}},"end":{{"type":"final"}}}}}}"#
        );
        refused(parse_xstate(&json), "XStateMismatch::Completion");
    }
}

#[test]
fn a_history_default_that_names_a_history_state_is_refused() {
    let json = r##"{"id":"m","initial":"p","states":{"p":{"initial":"c","states":{"h":{"type":"history","target":"h2"},"h2":{"type":"history","history":"deep","target":"c.s"},"c":{"initial":"s","states":{"s":{"exit":["leaveS"],"on":{"GO":"#m.p.h"}}}}}}}}"##;
    for result in [parse_xstate(json), untrusted(json)] {
        refused(result, "XStateMismatch::HistoryDefault");
    }
    let chart = scxml::parse_xml(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p"><state id="p" initial="c"><history id="h"><transition target="h2"/></history><history id="h2" type="deep"><transition target="s y"/></history><parallel id="c"><state id="r1" initial="s"><state id="s"><transition event="go" target="h"/></state></state><state id="r2" initial="y"><state id="y"/></state></parallel></state></scxml>"#).unwrap();
    refused(to_xstate(&chart), "XStateMismatch::HistoryDefault");
}

#[test]
fn the_lenient_entries_read_nothing_of_a_history_state_but_its_default() {
    let json = r#"{"id":"m","initial":"q","states":{"q":{"on":{"BACK":"p.h"}},"p":{"initial":"a","on":{"OUT":"q"},"states":{"a":{},"ghost":{},"h":{"type":"history","target":"a","on":{"NEVER":"ghost"},"after":{"100":"ghost"},"entry":["x"]}}}}}"#;
    let chart = parse_xstate(json).unwrap();
    let h = chart.find_state("h").unwrap();
    assert_eq!(targets_of(&chart, "h"), [vec!["a"]]);
    assert!(h.on_entry.is_empty());
    to_xstate(&chart).unwrap();
}

#[test]
fn a_history_target_that_names_no_id_is_walked_as_a_path() {
    // getStateNodeByPath tries the id `a.b`, then walks `#a.b` as a segment.
    let json = r##"{"id":"m","initial":"X","states":{"X":{"id":"a","initial":"b","states":{"b":{"on":{"N":"c"}},"c":{"on":{"H":{"target":"h","reenter":true}}},"h":{"type":"history","target":"#a\\.b"}}}}}"##;
    for chart in [parse_xstate(json).unwrap(), untrusted(json).unwrap()] {
        assert_eq!(targets_of(&chart, "h"), [vec!["b"]]);
    }
}

#[test]
fn an_internal_transition_into_a_deep_history_keeps_its_source() {
    // p > (deep history h, s > (a, b)); s has an internal transition to h.
    let chart = |default: &str, kind: HistoryKind| {
        Statechart::new(
            "p",
            vec![State::compound(
                "p",
                "s",
                vec![
                    {
                        let mut s = State::history("h", kind);
                        s.transitions = vec![Transition::eventless(default)];
                        s
                    },
                    {
                        let mut s =
                            State::compound("s", "a", vec![State::atomic("a"), State::atomic("b")]);
                        s.transitions = vec![Transition::new("back", "h").internal()];
                        s
                    },
                ],
            )],
        )
    };
    let value = json_of(&chart("a", HistoryKind::Deep));
    assert_eq!(
        value["states"]["p"]["states"]["s"]["on"]["back.*"],
        serde_json::json!("#h"),
        "{value}"
    );
    let back = parse_xstate(&value.to_string()).unwrap();
    assert_eq!(
        back.find_state("s").unwrap().transitions[0].transition_type,
        TransitionType::Internal
    );
    // The strict entry refuses the transition under its XState form: the
    // chart's check would name an internal transition the JSON never wrote.
    let err = refused(untrusted(&value.to_string()), "XStateMismatch::NoReenter");
    assert!(
        matches!(&err, ScxmlError::XStateMismatch { pointer: Some(p), gap: scxml::XStateGap::NoReenter { state }, .. } if p == "/states/p/states/s/on/back.*" && state == "s"),
        "{err:?}"
    );
    let err = refused(
        to_xstate(&chart("s", HistoryKind::Deep)),
        "XStateMismatch::HistoryDefault",
    );
    assert!(
        matches!(&err, ScxmlError::XStateMismatch { state: Some(s), transition: Some(_), .. } if s == "s"),
        "{err:?}"
    );
    // Into a shallow history state the transition is written with reenter:
    // the child it restores can be the source.
    let value = json_of(&chart("s", HistoryKind::Shallow));
    assert_eq!(
        value["states"]["p"]["states"]["s"]["on"]["back.*"],
        serde_json::json!({ "target": "#h", "reenter": true }),
        "{value}"
    );
}

/// The machine of the filed case `compound-state-into-a-deep-history-state-above-it`:
/// `s` takes `BACK` into the deep history `h` of its parent `p`, without
/// `reenter`.
const ROW_INTO_A_DEEP_HISTORY_ABOVE: &str = r##"{"id":"m","initial":"p","states":{"p":{"initial":"s","on":{"OUT":"q"},"states":{"h":{"history":"deep","target":"s.a"},"s":{"initial":"a","entry":["enterS"],"exit":["exitS"],"on":{"BACK":"#m.p.h"},"states":{"a":{"on":{"N":"b"}},"b":{"on":{"P":"a"}}}}}},"q":{"on":{"IN":"p"}}}}"##;

#[test]
fn a_compound_states_row_into_a_deep_history_above_it_is_internal_to_the_lenient_entries_and_refused_by_the_strict_one()
 {
    let value: serde_json::Value = serde_json::from_str(ROW_INTO_A_DEEP_HISTORY_ABOVE).unwrap();
    for chart in [
        parse_xstate(ROW_INTO_A_DEEP_HISTORY_ABOVE).unwrap(),
        parse_xstate_value(value).unwrap(),
    ] {
        let back = &chart.find_state("s").unwrap().transitions[0];
        assert_eq!(back.targets, ["h"]);
        assert_eq!(back.transition_type, TransitionType::Internal);
    }
    let err = refused(
        untrusted(ROW_INTO_A_DEEP_HISTORY_ABOVE),
        "XStateMismatch::NoReenter",
    );
    assert!(
        matches!(&err, ScxmlError::XStateMismatch { pointer: Some(p), gap: scxml::XStateGap::NoReenter { state }, .. } if p == "/states/p/states/s/on/BACK" && state == "s"),
        "{err:?}"
    );
}

/// A machine whose `b1` takes `again` into the history state `h` of `P`,
/// with the parallel state `Q` between them; `reenter` as given.
fn row_into_a_history_across_a_parallel_state(history: &str, reenter: bool) -> String {
    let again = if reenter {
        r##"{"target":"#h","reenter":true}"##
    } else {
        r##""#h""##
    };
    format!(
        r##"{{"id":"root","initial":"s0","states":{{"s0":{{"on":{{"go":"#a1"}}}},"P":{{"id":"P","initial":"Q","on":{{"quit":"#end"}},"states":{{"h":{{"type":"history","history":"{history}","target":"Q.R2.b1","id":"h"}},"Q":{{"type":"parallel","states":{{"R1":{{"initial":"a2","states":{{"a1":{{"id":"a1"}},"a2":{{}}}}}},"R2":{{"initial":"b1","states":{{"b1":{{"on":{{"again":{again},"next":"b2"}}}},"b2":{{}}}}}}}}}}}}}},"end":{{"id":"end","type":"final"}}}}}}"##
    )
}

#[test]
fn a_history_row_from_inside_its_parent_across_a_parallel_state_is_refused_on_reading_and_writing()
{
    for (reenter, name) in [
        (false, "XStateMismatch::NoReenter"),
        (true, "XStateMismatch::Domain"),
    ] {
        let json = row_into_a_history_across_a_parallel_state("deep", reenter);
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        for result in [
            parse_xstate(&json),
            parse_xstate_value(value),
            untrusted(&json),
        ] {
            refused(result, name);
        }
    }
    // A shallow history state's default must name children of its parent.
    for reenter in [false, true] {
        let json = row_into_a_history_across_a_parallel_state("shallow", reenter);
        refused(untrusted(&json), "HistoryTargetOutsideParent");
    }
    let chart = scxml::parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0">
          <state id="s0"><transition event="go" target="a1"/></state>
          <state id="P">
            <transition event="quit" target="end"/>
            <history id="h" type="deep"><transition target="b1"/></history>
            <parallel id="Q">
              <state id="R1" initial="a2"><state id="a1"/><state id="a2"/></state>
              <state id="R2">
                <state id="b1"><transition event="again" target="h"/><transition event="next" target="b2"/></state>
                <state id="b2"/>
              </state>
            </parallel>
          </state>
          <final id="end"/>
        </scxml>"#,
    )
    .unwrap();
    let err = refused(to_xstate(&chart), "XStateMismatch::Domain");
    assert_eq!(to_xstate_value(&chart).unwrap_err(), err);
}

#[test]
fn a_history_state_under_the_machine_is_refused_by_name() {
    // SCXML has no history state as a child of the chart. The lenient
    // entries read one, and to_xstate refuses the chart they make.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"on":{"BACK":"h","NEXT":"b"}},"b":{"on":{"BACK":{"target":"h","reenter":true}}},"h":{"type":"history"}}}"#;
    let err = refused(untrusted(json), "OrphanHistory");
    assert!(
        matches!(&err, ScxmlError::OrphanHistory(id) if id == "h"),
        "{err:?}"
    );
    let chart = parse_xstate(json).unwrap();
    assert_eq!(targets_of(&chart, "h"), [vec!["a"]]);
    assert_eq!(
        to_xstate(&chart).unwrap_err(),
        ScxmlError::OrphanHistory("h".into())
    );
}

#[test]
fn state_ids_xstate_cannot_use_are_refused() {
    let with_state = |id: &str| {
        Statechart::new(
            "s",
            vec![
                {
                    let mut s = State::atomic("s");
                    s.transitions = vec![Transition::new("go", id)];
                    s
                },
                State::atomic(id),
            ],
        )
    };
    for (id, name) in [
        ("", "EmptyStateId"),
        ("#a", "XStateMismatch::UnusableId"),
        ("__proto__", "XStateMismatch::UnusableId"),
    ] {
        refused(to_xstate(&with_state(id)), name);
    }
    // XState runs a state under any other property name of Object.prototype
    // as under any other name, so the exporter writes it; as the id of a
    // history state every one of the names fails in XState.
    let names = [
        "constructor",
        "hasOwnProperty",
        "isPrototypeOf",
        "propertyIsEnumerable",
        "toLocaleString",
        "toString",
        "valueOf",
        "__proto__",
        "__defineGetter__",
        "__defineSetter__",
        "__lookupGetter__",
        "__lookupSetter__",
    ];
    for id in names {
        if id != "__proto__" {
            let json = json_of(&with_state(id));
            assert_eq!(json["states"][id]["id"], id);
        }
        let history = {
            let mut s = State::atomic(id);
            s.kind = StateKind::History(HistoryKind::Shallow);
            s
        };
        let chart = Statechart::new(
            "s",
            vec![
                {
                    let mut s = State::atomic("s");
                    s.transitions = vec![Transition::new("go", id)];
                    s
                },
                State::compound("p", "a", vec![State::atomic("a"), history]),
            ],
        );
        refused(to_xstate(&chart), "XStateMismatch::UnusableId");
        // The strict entry: the name as a state key and as a node id is
        // read, as the key or the id of a history state it is refused.
        let state = format!(
            r##"{{"id":"m","initial":"s","states":{{"s":{{"on":{{"GO":"{id}","END":"#{id}"}}}},"{id}":{{"on":{{"BACK":"s"}}}},"k":{{"id":"{id}","type":"final"}}}}}}"##
        );
        if id == "__proto__" {
            refused(untrusted(&state), "XStateMismatch::UnusableId");
        } else {
            let chart = untrusted(&state).unwrap();
            assert_eq!(chart.states[1].id.as_str(), id);
            to_xstate(&chart).unwrap();
        }
        for node in [
            format!(r#""{id}":{{"type":"history"}}"#),
            format!(r#""h":{{"type":"history","id":"{id}"}}"#),
        ] {
            let json = format!(
                r##"{{"id":"m","initial":"x","states":{{"x":{{"on":{{"GO":"p"}}}},"p":{{"initial":"a","on":{{"OUT":"x"}},"states":{{"a":{{}},{node}}}}}}}}}"##
            );
            refused(untrusted(&json), "XStateMismatch::UnusableId");
        }
    }
    // An empty chart name is no name: XState then names the machine
    // (machine).
    let chart = Statechart::new("(machine)", vec![State::atomic("(machine)")]).with_name("");
    let err = refused(to_xstate(&chart), "XStateMismatch::MachineId");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::MachineId { id }) if id == "(machine)"),
        "{err:?}"
    );
    // Import: a key that starts with #, and on the strict entry a history id
    // XState's records by id inherit.
    let json = r##"{"id":"m","initial":"#a","states":{"#a":{"on":{"GO":"b"}},"x":{"id":"a","on":{"GO":"c"}},"b":{},"c":{}}}"##;
    for result in [parse_xstate(json), untrusted(json)] {
        refused(result, "XStateMismatch::UnusableId");
    }
    let json = r##"{"id":"m","initial":"q","states":{"q":{"on":{"BACK":"#toString"}},"p":{"initial":"a","on":{"OUT":"q"},"states":{"a":{},"b":{},"h":{"id":"toString","type":"history","target":"b"}}}}}"##;
    refused(untrusted(json), "XStateMismatch::UnusableId");
}

#[test]
fn the_strict_entry_reads_to_the_nesting_its_own_depth_limit_allows() {
    // Twice the depth limit plus 172: 212 at the default limits, whose depth
    // is 20.
    let context = |levels: usize| {
        format!(
            r#"{{"id":"m","initial":"a","context":{{"x":{}0{}}},"states":{{"a":{{"type":"final"}}}}}}"#,
            "[".repeat(levels - 2),
            "]".repeat(levels - 2)
        )
    };
    untrusted(&context(212)).unwrap();
    let err = refused(untrusted(&context(213)), "LimitExceeded::JsonNesting");
    assert!(
        matches!(
            err,
            ScxmlError::LimitExceeded {
                limit: 212,
                actual: 213,
                ..
            }
        ),
        "{err:?}"
    );
    parse_xstate(&context(213)).unwrap();
}

/// A machine with a top-level state `q` written as `beside` and a chain of
/// compound states `s0` to `s{depth}`, each with its own id, the deepest one
/// written as `deepest`.
fn chain_beside(depth: usize, beside: &str, deepest: &str) -> String {
    let mut text = format!(r#"{{"id":"m","initial":"q","states":{{"q":{beside},"s0":"#);
    for i in 0..depth {
        let next = i + 1;
        text += &format!(r#"{{"id":"s{i}","initial":"s{next}","states":{{"s{next}":"#);
    }
    text += deepest;
    for _ in 0..depth {
        text += "}}";
    }
    text += "}}";
    text
}

#[test]
fn the_strict_entry_refuses_clashing_targets_at_every_depth_its_limit_admits() {
    // A compound state and a state far below it: XState enters both, so the
    // strict entry refuses the pair in either order, however deep the lower
    // state lies under the caller's depth limit. The lower state is final,
    // so that the chart passes every other check.
    let limits = InputLimits::default().with_max_depth(Depth::new(100).unwrap());
    for depth in [10, 70, 100] {
        let deepest = format!(r#"{{"id":"s{depth}","type":"final"}}"#);
        for targets in [
            format!(r##"["#s1","#s{depth}"]"##),
            format!(r##"["#s{depth}","#s1"]"##),
        ] {
            let beside = format!(r#"{{"on":{{"GO":{{"target":{targets}}}}}}}"#);
            let json = chain_beside(depth, &beside, &deepest);
            let err = refused(
                parse_xstate_untrusted(&json, &limits),
                "XStateMismatch::TargetSet",
            );
            assert!(
                matches!(gap_of(&err), Some(scxml::XStateGap::TargetSet { first, second }) if first == "s1" && second == &format!("s{depth}")),
                "{err:?}"
            );
        }
        let beside = format!(r##"{{"on":{{"GO":{{"target":["#s{depth}"]}}}}}}"##);
        let json = chain_beside(depth, &beside, &deepest);
        parse_xstate_untrusted(&json, &limits).unwrap();
    }
}

#[test]
fn the_strict_entry_refuses_overlapping_descriptors_below_a_deep_parallel_state() {
    // A descriptor in a region of a parallel state that matches an event
    // the parallel state's own descriptor matches: the strict entry refuses
    // it however deep the parallel state lies under the caller's depth limit.
    // The top-level state `q` and the parallel state lead to each other, so
    // that the chart passes every other check.
    let limits = InputLimits::default().with_max_depth(Depth::new(100).unwrap());
    let parallel = |depth: usize, inner: &str| {
        format!(
            r##"{{"id":"s{depth}","type":"parallel","on":{{"GO":"#q"}},"states":{{"r1":{{"initial":"a","states":{{"a":{{"on":{{"{inner}":"b"}}}},"b":{{}}}}}},"r2":{{}}}}}}"##
        )
    };
    for depth in [10, 70, 98] {
        let beside = format!(r##"{{"id":"q","on":{{"ENTER":"#s{depth}"}}}}"##);
        let json = chain_beside(depth, &beside, &parallel(depth, "GO"));
        let err = refused(
            parse_xstate_untrusted(&json, &limits),
            "XStateMismatch::MatchOrder",
        );
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::MatchOrder { first, second }) if first == "GO" && second == "GO"),
            "{err:?}"
        );
        let json = chain_beside(depth, &beside, &parallel(depth, "STEP"));
        parse_xstate_untrusted(&json, &limits).unwrap();
    }
}

#[test]
fn a_history_default_with_no_target_and_a_null_target_are_refused() {
    let json = r#"{"id":"m","initial":"x","states":{"x":{"on":{"GO":"p.h"}},"p":{"initial":"a","states":{"a":{},"h":{"type":"history","target":[]}}}}}"#;
    for result in [parse_xstate(json), untrusted(json)] {
        let err = refused(result, "InvalidValue");
        assert_eq!(pointer_of(&err), Some("/states/p/states/h/target"));
    }
    let json = r#"{"id":"m","initial":"a","states":{"a":{"on":{"E":{"target":null}}},"b":{}}}"#;
    let err = refused(untrusted(json), "InvalidValue");
    assert_eq!(pointer_of(&err), Some("/states/a/on/E/target"));
    assert!(
        parse_xstate(json).unwrap().states[0].transitions[0]
            .targets
            .is_empty()
    );
    // A history target that is null: XState fails when the history state is
    // entered before a record exists. The lenient entry reads it as absent.
    let json = r#"{"id":"m","initial":"x","states":{"x":{"on":{"GO":"p.h"}},"p":{"initial":"a","on":{"OUT":"x"},"states":{"a":{},"h":{"type":"history","target":null}}}}}"#;
    let err = refused(untrusted(json), "InvalidValue");
    assert_eq!(pointer_of(&err), Some("/states/p/states/h/target"));
    let chart = parse_xstate(json).unwrap();
    let history = &chart.states[1].children[1];
    assert_eq!(history.transitions[0].targets.as_slice(), ["a"]);
    // The empty string and the absent key are the parent's initial state.
    for target in [r#","target":"""#, ""] {
        let json = format!(
            r#"{{"id":"m","initial":"x","states":{{"x":{{"on":{{"GO":"p.h"}}}},"p":{{"initial":"a","on":{{"OUT":"x"}},"states":{{"a":{{}},"h":{{"type":"history"{target}}}}}}}}}}}"#
        );
        let chart = untrusted(&json).unwrap();
        let history = &chart.states[1].children[1];
        assert_eq!(history.transitions[0].targets.as_slice(), ["a"], "{json}");
    }
}

// ── Forms held by a test of their own ──────────────────────────────────

/// A parallel state p with regions r1 (x, with a transition on `lower` that
/// has no target) and r2 (y), inside `levels` compound states, the outermost
/// of which has a transition on `upper` to `out`.
fn overlap_above_a_parallel_state(upper: &str, lower: &str, levels: usize) -> Statechart {
    let p = State::parallel(
        "p",
        vec![
            State::compound(
                "r1",
                "x",
                vec![{
                    let mut s = State::atomic("x");
                    s.transitions = vec![Transition {
                        targets: Vec::new(),
                        actions: vec![Action::raise("noted")],
                        ..Transition::new(lower, "x")
                    }];
                    s
                }],
            ),
            State::compound("r2", "y", vec![State::atomic("y")]),
        ],
    );
    let mut inner = p;
    for level in 0..levels {
        let id = format!("above{level}");
        let child = inner.id.clone();
        inner = State::compound(id, child, vec![inner]);
    }
    inner.transitions = vec![Transition::new(upper, "out")];
    let initial = inner.id.clone();
    Statechart::new(initial, vec![inner, State::atomic("out")])
}

#[test]
fn a_descriptor_above_a_parallel_state_and_one_below_it_are_refused() {
    // SCXML reaches the ancestor's transition from the region that selected
    // nothing; XState asks the ancestors only when no region selected.
    for levels in [1, 2] {
        for (upper, lower) in [
            ("go", "go"),
            ("go", "go.now"),
            ("go.now", "go"),
            ("*", "go"),
            ("go", "*"),
        ] {
            refused(
                to_xstate(&overlap_above_a_parallel_state(upper, lower, levels)),
                "XStateMismatch::MatchOrder",
            );
        }
        // Descriptors that cannot match one event pass.
        to_xstate(&overlap_above_a_parallel_state("leave", "go", levels)).unwrap();
    }
    // The same machine as XState JSON, on the strict entry.
    let mirror = r#"{"id":"m","initial":"s","states":{"s":{"initial":"p","on":{"go":"out"},"states":{"p":{"type":"parallel","states":{"r1":{"initial":"x","states":{"x":{"on":{"go":{"actions":["log"]}}}}},"r2":{"initial":"y","states":{"y":{}}}}}}},"out":{"type":"final"}}}"#;
    parse_xstate(mirror).unwrap();
    let err = refused(untrusted(mirror), "XStateMismatch::MatchOrder");
    assert_eq!(
        pointer_of(&err),
        Some("/states/s/states/p/states/r1/states/x"),
        "{err:?}"
    );
}

#[test]
fn a_parallel_state_in_a_parallel_state_is_asked_for_the_descriptors_above_both() {
    // The states below the inner parallel state are compared with what lies
    // on it and above it, the outer parallel state included.
    let nested = |outer: &str, inner: &str, lower: &str| {
        format!(
            r##"{{"id":"m","initial":"q","states":{{"q":{{"type":"parallel","on":{{"{outer}":"out"}},"states":{{"k":{{"initial":"k1","states":{{"k1":{{"on":{{"turn":"k1"}}}}}}}},"p":{{"type":"parallel","on":{{"{inner}":"#m.out"}},"states":{{"r1":{{"initial":"x","states":{{"x":{{"on":{{"{lower}":"x"}}}}}}}},"r2":{{"initial":"y","states":{{"y":{{"on":{{"spin":"y"}}}}}}}}}}}}}}}},"out":{{"type":"final"}}}}}}"##
        )
    };
    for (outer, inner, lower) in [("go.*", "stop.*", "go.*"), ("stop.*", "go.*", "go.*")] {
        refused(
            untrusted(&nested(outer, inner, lower)),
            "XStateMismatch::MatchOrder",
        );
    }
    // The inner parallel state's own descriptor against the outer one's.
    let err = refused(
        untrusted(&nested("go.*", "go.*", "walk.*")),
        "XStateMismatch::MatchOrder",
    );
    assert_eq!(pointer_of(&err), Some("/states/q/states/p"), "{err:?}");
    untrusted(&nested("leave.*", "stop.*", "go.*")).unwrap();
}

/// A region of two sibling states: the first with a delayed transition to
/// the second when `delay`, the second with a `*` transition without a
/// target when `star`.
fn delay_and_star_region(id: &str, delay: bool, star: bool) -> State {
    let (first, second) = (format!("{id}a"), format!("{id}b"));
    let mut a = State::atomic(first.as_str());
    a.transitions.push(if delay {
        Transition::eventless(second.as_str()).with_delay("PT1S")
    } else {
        Transition::new(format!("next_{id}"), second.as_str())
    });
    let mut b = State::atomic(second.as_str());
    if star {
        b.transitions.push(Transition {
            targets: Vec::new(),
            actions: vec![Action::raise("noted")],
            ..Transition::new("*", first.as_str())
        });
    }
    State::compound(id, first.as_str(), vec![a, b])
}

#[test]
fn a_region_with_a_star_and_a_delay_hides_no_other_region() {
    let chart = |first: (bool, bool), second: (bool, bool)| {
        Statechart::new(
            "p",
            vec![State::parallel(
                "p",
                vec![
                    delay_and_star_region("r1", first.0, first.1),
                    delay_and_star_region("r2", second.0, second.1),
                ],
            )],
        )
    };
    // A second region with a delay, with a star, and with both; and the
    // plain case of one region with each.
    for second in [(true, false), (false, true), (true, true)] {
        refused(
            to_xstate(&chart((true, true), second)),
            "XStateMismatch::WildcardTakesDelay",
        );
    }
    refused(
        to_xstate(&chart((true, false), (false, true))),
        "XStateMismatch::WildcardTakesDelay",
    );
    // One region with both, in sibling states, is written: XState asks one
    // state of the region.
    to_xstate(&chart((true, true), (false, false))).unwrap();
}

#[test]
fn to_xstate_refuses_the_completion_of_a_region_on_its_parallel_state() {
    let chart = Statechart::new(
        "P",
        vec![
            {
                let mut s = State::parallel(
                    "P",
                    vec![
                        State::compound(
                            "r1",
                            "a",
                            vec![
                                {
                                    let mut s = State::atomic("a");
                                    s.transitions = vec![Transition::new("go", "f")];
                                    s
                                },
                                State::final_state("f"),
                            ],
                        ),
                        State::compound("r2", "b", vec![State::atomic("b")]),
                    ],
                );
                s.transitions = vec![Transition::new("done.state.r1", "end")];
                s
            },
            State::final_state("end"),
        ],
    );
    refused(to_xstate(&chart), "XStateMismatch::Completion");
}

#[test]
fn to_xstate_refuses_a_history_default_outside_its_parent() {
    // p > (history h, a > a1), beside q.
    let chart = |kind: HistoryKind, default: &str| {
        Statechart::new(
            "p",
            vec![
                State::compound(
                    "p",
                    "a",
                    vec![
                        {
                            let mut s = State::history("h", kind);
                            s.transitions = vec![Transition::eventless(default)];
                            s
                        },
                        State::compound(
                            "a",
                            "a1",
                            vec![{
                                let mut s = State::atomic("a1");
                                s.transitions = vec![Transition::new("go", "h")];
                                s
                            }],
                        ),
                    ],
                ),
                State::atomic("q"),
            ],
        )
    };
    for (kind, default) in [(HistoryKind::Shallow, "a1"), (HistoryKind::Deep, "q")] {
        assert_eq!(
            to_xstate(&chart(kind, default)).unwrap_err(),
            ScxmlError::HistoryTargetOutsideParent {
                state: "h".into(),
                target: default.into()
            },
            "{default}"
        );
    }
    to_xstate(&chart(HistoryKind::Shallow, "a")).unwrap();
    to_xstate(&chart(HistoryKind::Deep, "a1")).unwrap();
}

#[test]
fn the_default_xstate_takes_for_a_history_state_may_not_be_a_history_state() {
    // A history state without target takes its parent's initial, and under
    // the machine the machine's initial; XState enters a history state named
    // there as a state.
    let under_a_state = r##"{"id":"m","initial":"a","states":{"a":{"on":{"GO":"#m.p.h"}},"p":{"initial":"h2","on":{"back":"#m.a"},"states":{"h":{"type":"history"},"h2":{"type":"history","target":"x"},"x":{}}}}}"##;
    let under_the_machine = r#"{"id":"m","initial":"h2","states":{"h":{"type":"history"},"h2":{"type":"history","target":"a"},"a":{"on":{"go":"h"}}}}"#;
    for result in [
        parse_xstate(under_a_state),
        untrusted(under_a_state),
        parse_xstate(under_the_machine),
    ] {
        refused(result, "XStateMismatch::HistoryDefault");
    }
    // The strict entry refuses a history state under the machine before it
    // reads a default.
    refused(untrusted(under_the_machine), "OrphanHistory");
}

#[test]
fn the_lenient_entries_do_not_read_exit_of_a_history_state() {
    // XState never enters a history node, so its exit actions never run.
    let json = r#"{"id":"m","initial":"q","states":{"q":{"on":{"BACK":"p.h"}},"p":{"initial":"a","on":{"OUT":"q"},"states":{"a":{},"h":{"type":"history","target":"a","entry":["x"],"exit":["y"]}}}}}"#;
    let chart = parse_xstate(json).unwrap();
    let h = chart.find_state("h").unwrap();
    assert!(h.on_entry.is_empty(), "{h:?}");
    assert!(h.on_exit.is_empty(), "{h:?}");
    assert_eq!(targets_of(&chart, "h"), [vec!["a"]]);
    assert_eq!(
        untrusted(json).unwrap_err(),
        ScxmlError::HistoryHasActions("h".into())
    );
}

#[test]
fn to_xstate_value_refuses_a_refused_descriptor_and_a_refused_id_as_to_xstate_does() {
    // Both writers refuse a descriptor and an id XState reads otherwise,
    // with one error.
    for event in [
        "error.execution",
        "done",
        "done.state",
        "done.state.ghost",
        "done.invoke.x",
        "xstate.foo",
        "error.*",
        "xstate.foo.*",
        "done.state.*",
    ] {
        let chart = one_state(vec![Transition::new(event, "x")]);
        let err = to_xstate(&chart).unwrap_err();
        assert!(
            matches!(&err, ScxmlError::XStateMismatch { pointer: None, .. }),
            "{event}: {err:?}"
        );
        assert_eq!(to_xstate_value(&chart).unwrap_err(), err, "{event}");
    }
    let chart = Statechart::new("__proto__", vec![State::atomic("__proto__")]);
    let err = to_xstate(&chart).unwrap_err();
    assert_eq!(to_xstate_value(&chart).unwrap_err(), err);
}

#[test]
fn a_completion_descriptor_is_not_built_from_an_id_with_an_empty_token_on_the_strict_entry() {
    // The same refusal as on the lenient entry, before the chart's check.
    for key in ["p.", "a..b"] {
        let json = format!(
            r#"{{"id":"m","initial":"{key}","states":{{"{key}":{{"initial":"p","onDone":"end","states":{{"p":{{"initial":"x","states":{{"x":{{"on":{{"go":"f"}}}},"f":{{"type":"final"}}}}}}}}}},"end":{{"type":"final"}}}}}}"#
        );
        refused(untrusted(&json), "XStateMismatch::Completion");
    }
}

#[test]
fn the_refusal_of_a_star_and_a_delay_in_two_regions_stays_short() {
    let mut regions: Vec<State> = (0..2_000)
        .map(|i| State::atomic(format!("region-{i:060}")))
        .collect();
    let first = regions[0].id.clone();
    regions[0]
        .transitions
        .push(Transition::eventless(first.clone()).with_delay("PT1S"));
    regions[1].transitions.push(Transition::new("*", first));
    let chart = Statechart::new("p", vec![State::parallel("p", regions)]);
    let err = refused(to_xstate(&chart), "XStateMismatch::WildcardTakesDelay");
    let message = err.to_string();
    assert!(message.len() < 1_000, "{} bytes", message.len());
}

#[test]
fn an_exact_key_is_refused_beside_a_shorter_wildcard_key_of_another_region() {
    let machine = |exact: &str, wild: &str| {
        format!(
            r#"{{"id":"m","initial":"p","states":{{"p":{{"type":"parallel","states":{{"r1":{{"initial":"x","states":{{"x":{{"on":{{"{exact}":"y"}}}},"y":{{}}}}}},"r2":{{"initial":"u","states":{{"u":{{"on":{{"{wild}":"v"}}}},"v":{{}}}}}}}}}}}}}}"#
        )
    };
    for (exact, wild) in [("a.b", "a.*"), ("a.b.c", "a.*"), ("a", "*")] {
        let json = machine(exact, wild);
        for result in [parse_xstate(&json), untrusted(&json)] {
            let err = refused(result, "XStateMismatch::MatchOrder");
            assert!(
                matches!(gap_of(&err), Some(scxml::XStateGap::MatchOrder { first, second }) if first == exact && second == wild),
                "{exact} {wild}: {err:?}"
            );
        }
    }
    // A key that extends the exact key by a token is refused by the
    // machine-wide pass, under its own phrase.
    refused(
        untrusted(&machine("a", "a.b.*")),
        "XStateMismatch::MatchOrder",
    );
    // The refusal names the exact key whichever key the pass meets first:
    // here the wildcard key lies below the exact key's state.
    let below = r#"{"id":"m","initial":"c","states":{"c":{"initial":"c1","on":{"go":"out"},"states":{"c1":{"on":{"go.*":"c1"}}}},"out":{"type":"final"}}}"#;
    let err = refused(untrusted(below), "XStateMismatch::MatchOrder");
    assert!(
        matches!(&err, ScxmlError::XStateMismatch { state: Some(s), gap: scxml::XStateGap::MatchOrder { first, second }, .. } if s == "c1" && first == "go" && second == "go.*"),
        "{err:?}"
    );
    // A star below a parallel state against any descriptor above it.
    let star = refused(
        to_xstate(&overlap_above_a_parallel_state("go", "*", 1)),
        "XStateMismatch::MatchOrder",
    );
    assert!(
        matches!(&star, ScxmlError::XStateMismatch { state: Some(s), gap: scxml::XStateGap::MatchOrder { first, second }, .. } if s == "x" && first == "*" && second == "go"),
        "{star:?}"
    );
}

#[test]
fn action_params_the_chart_cannot_hold_are_refused_by_the_strict_entry() {
    // The chart holds a param as text and the exporter writes a string, so
    // any other value would come back to XState as another value, and
    // params that are null or empty as no params.
    let machine = |action: &str| {
        format!(
            r#"{{"id":"m","initial":"a","states":{{"a":{{"entry":[{action}],"on":{{"go":"b"}}}},"b":{{"type":"final"}}}}}}"#
        )
    };
    for action in [
        r#"{"type":"notify","params":{"count":3}}"#,
        r#"{"type":"notify","params":{"on":true}}"#,
        r#"{"type":"notify","params":{"to":null}}"#,
        r#"{"type":"notify","params":{"deep":{"k":[1]}}}"#,
        r#"{"type":"notify","params":{}}"#,
        r#"{"type":"notify","params":null}"#,
    ] {
        let json = machine(action);
        parse_xstate(&json).unwrap();
        refused(untrusted(&json), "InvalidValue");
    }
    for action in [
        r#"{"type":"notify","params":{"count":"3"}}"#,
        r#"{"type":"notify"}"#,
        r#""notify""#,
    ] {
        let chart = untrusted(&machine(action)).unwrap();
        let back = &json_of(&chart)["states"]["a"]["entry"][0];
        let written: serde_json::Value = serde_json::from_str(action).unwrap();
        let expected = match written.get("params") {
            Some(_) => written.clone(),
            None => serde_json::json!("notify"),
        };
        assert_eq!(*back, expected, "{action}");
    }
}

#[test]
fn an_empty_always_or_on_done_on_the_machine_is_absent() {
    // XState tests both for truth on the machine as on a state.
    for key in ["always", "onDone"] {
        let json = format!(
            r#"{{"id":"m","initial":"a","{key}":"","states":{{"a":{{"on":{{"go":"b"}}}},"b":{{"type":"final"}}}}}}"#
        );
        let chart = parse_xstate(&json).unwrap();
        assert_eq!(chart.states.len(), 2);
        let json = format!(
            r#"{{"id":"m","initial":"a","{key}":"b","states":{{"a":{{"on":{{"go":"b"}}}},"b":{{"type":"final"}}}}}}"#
        );
        let err = refused(parse_xstate(&json), "UnexpectedKey");
        assert!(
            matches!(&err, ScxmlError::UnexpectedKey { pointer, key: k } if pointer.is_empty() && k == key),
            "{key}: {err:?}"
        );
    }
}

// ── Event attributes ───────────────────────────────────────────────────

#[test]
fn an_event_attribute_is_split_on_xml_white_space_only() {
    let value = json_of(&one_state(vec![Transition::new("a\tb", "x")]));
    let on = &value["states"]["s"]["on"];
    assert_eq!(on["a.*"], "#x", "{on}");
    assert_eq!(on["b.*"], "#x", "{on}");
    let chart = one_state(vec![Transition::new("go\u{00A0}on", "x")]);
    for result in [
        to_xstate(&chart).map(|_| ()),
        to_xstate_value(&chart).map(|_| ()),
    ] {
        assert_eq!(
            result.unwrap_err(),
            ScxmlError::XStateMismatch {
                state: Some("s".into()),
                transition: Some(0),
                pointer: None,
                gap: scxml::XStateGap::EventKey {
                    key: "go\u{00A0}on".into()
                },
            }
        );
    }
}

// ── The one duration grammar ───────────────────────────────────────────

#[test]
fn delays_are_exported_through_the_one_duration_grammar() {
    let with_delay = |delay: &str| one_state(vec![Transition::eventless("x").with_delay(delay)]);
    for (delay, ms) in [
        ("PT1.5S", "1500"),
        ("PT0.001S", "1"),
        ("P1DT1H", "90000000"),
        ("P1W", "604800000"),
        (" PT5S ", "5000"),
    ] {
        let value = json_of(&with_delay(delay));
        assert_eq!(value["states"]["s"]["after"][ms], "#x", "{delay}: {value}");
    }
    for delay in ["PT1,5S", "P1.5D", "PT1.5M", "PT0.0005S", "P1M"] {
        let chart = with_delay(delay);
        let err = refused(to_xstate(&chart), "XStateMismatch::Delay");
        assert!(
            matches!(&err, ScxmlError::XStateMismatch { state: Some(s), transition: Some(0), pointer: None, .. } if s == "s"),
            "{delay}: {err:?}"
        );
        assert_eq!(to_xstate_value(&chart).unwrap_err(), err, "{delay}");
    }
}

// ── The pointer of an import refusal ───────────────────────────────────

#[test]
fn import_refusals_carry_the_pointer_of_the_input() {
    let cases = [
        (
            r#"{"id":"m","initial":"a","states":{"a":{"entry":[{"type":"scxml.log","params":{"label":"l","mystery":1}}]}}}"#,
            "UnexpectedKey",
            "/states/a/entry/0/params",
        ),
        (
            r#"{"id":"m","initial":"a","states":{"a":{"entry":[{"params":{"k":"v"}}]}}}"#,
            "MissingKey",
            "/states/a/entry/0",
        ),
        (
            r#"{"id":"m","initial":"a","states":{"a":{"after":{"1000":[{"target":"b"},7]}},"b":{}}}"#,
            "InvalidValue",
            "/states/a/after/1000/1",
        ),
        (
            r#"{"id":"m","initial":"a","states":{"a":{"after":{"001000":"b","01000":"b"}},"b":{}}}"#,
            "XStateMismatch::DelayCollision",
            "/states/a/after/01000",
        ),
        (
            r#"{"id":"m","initial":"a","states":{"a~1b":{"on":{"go":"x","go.*":"y"}},"a":{"on":{"z":"a~1b"}},"x":{},"y":{}}}"#,
            "XStateMismatch::MatchOrder",
            "/states/a~01b/on/go",
        ),
        (
            r##"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"a/b":{"initial":"x","states":{"x":{"on":{"go":"#y"}}}},"r2":{"initial":"y","states":{"y":{"id":"y"}}}}}}}"##,
            "XStateMismatch::Domain",
            "/states/p/states/a~1b/states/x/on/go",
        ),
    ];
    for (json, name, pointer) in cases {
        let value: serde_json::Value = serde_json::from_str(json).unwrap();
        for result in [parse_xstate(json), parse_xstate_value(value)] {
            let err = refused(result, name);
            assert_eq!(pointer_of(&err), Some(pointer), "{json}");
        }
    }
    // An unknown key two levels down, on the strict entry.
    let json = r#"{"id":"m","initial":"a","states":{"a":{"initial":"b","states":{"b":{"on":{"go":"c"},"mystery":1},"c":{}}}}}"#;
    let err = refused(untrusted(json), "UnexpectedKey");
    assert!(
        matches!(&err, ScxmlError::UnexpectedKey { pointer, key } if pointer == "/states/a/states/b" && key == "mystery"),
        "{err:?}"
    );
}

#[test]
fn strict_checks_name_states_by_their_chart_id() {
    // The key `x` names two states, so each gets the keys of its path.
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"x","states":{"x":{"initial":"y","states":{}}}},"q":{"initial":"x","states":{"x":{}}}}}"#;
    assert_eq!(
        untrusted(json).unwrap_err(),
        ScxmlError::InitialNotAllowed("p.x".into())
    );
}

// ── Depth ──────────────────────────────────────────────────────────────

/// A chart whose states nest one in the other, `levels` below the top
/// state, built without recursion.
fn deep_chart(levels: usize) -> Statechart {
    let mut node = State::atomic(format!("s{levels}"));
    node.transitions.push(Transition::new("go", "s0"));
    for level in (0..levels).rev() {
        let child = node.id.clone();
        node = State::compound(format!("s{level}"), child, vec![node]);
    }
    Statechart::new("s0", vec![node])
}

#[test]
fn the_writers_write_every_level_to_the_depth_limit_and_refuse_below_it() {
    let limit = scxml::DEFAULT_MAX_DEPTH;
    let chart = deep_chart(limit);
    let value = to_xstate_value(&chart).unwrap();
    let text = to_xstate(&chart).unwrap();
    // The text nests past serde_json's default recursion limit, so the value
    // is compared as the text it prints.
    assert_eq!(serde_json::to_string_pretty(&value).unwrap(), text);
    assert_eq!(parse_xstate(&text).unwrap(), chart);
    let deeper = deep_chart(limit + 1);
    for result in [
        to_xstate(&deeper).map(|_| ()),
        to_xstate_value(&deeper).map(|_| ()),
    ] {
        assert_eq!(
            result.unwrap_err(),
            ScxmlError::DepthLimitExceeded {
                state: format!("s{}", limit + 1),
                limit
            }
        );
    }
}

#[test]
fn the_writers_refuse_a_deep_chart_without_recursion() {
    let chart = deep_chart(100_000);
    let refused = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(move || {
            let results = (
                to_xstate(&chart).map(|_| ()),
                to_xstate_value(&chart).map(|_| ()),
            );
            std::mem::forget(chart);
            results
        })
        .unwrap()
        .join()
        .expect("the writers return on a small stack");
    for result in [refused.0, refused.1] {
        assert!(
            matches!(
                result,
                Err(ScxmlError::DepthLimitExceeded { limit: 64, .. })
            ),
            "{result:?}"
        );
    }
}

#[test]
fn a_5_level_chart_comes_back_complete() {
    use scxml::builder::StatechartBuilder;
    let chart = StatechartBuilder::new("s0")
        .compound("s0", "s1", |c| {
            c.compound("s1", "s2", |c| {
                c.compound("s2", "s3", |c| {
                    c.compound("s3", "s4", |c| {
                        c.compound("s4", "s5", |c| {
                            c.state("s5", |s| {
                                s.on_event("go", "s0");
                            });
                        });
                    });
                });
            });
        })
        .build();
    let back = parse_xstate(&to_xstate(&chart).unwrap()).unwrap();
    assert_eq!(back, chart);
    assert!(back.find_state("s5").is_some());
}

// ── The reserved form ──────────────────────────────────────────────────

/// An if with two elseifs and an else, each with an action.
fn if_with_branches() -> Action {
    Action {
        kind: ActionKind::If {
            cond: "c1".into(),
            actions: vec![Action::raise("one")],
            else_ifs: vec![
                ElseIf {
                    cond: "c2".into(),
                    actions: vec![Action::raise("two")],
                },
                ElseIf {
                    cond: "c3".into(),
                    actions: vec![],
                },
            ],
            else_actions: Some(vec![Action::custom("other")]),
        },
    }
}

#[test]
fn the_exporter_writes_an_if_in_the_order_of_its_branches() {
    let chart = Statechart::new(
        "s",
        vec![{
            let mut s = State::atomic("s");
            s.on_entry = vec![if_with_branches()];
            s
        }],
    );
    let (value, back) = from_model(&chart);
    let branches = &value["states"]["s"]["entry"][0]["params"]["branches"];
    assert_eq!(
        *branches,
        serde_json::json!([
            { "cond": "c1", "actions": [{ "type": "scxml.raise", "params": { "event": "one" } }] },
            { "cond": "c2", "actions": [{ "type": "scxml.raise", "params": { "event": "two" } }] },
            { "cond": "c3", "actions": [] },
            { "actions": ["other"] },
        ]),
        "{value}"
    );
    assert_eq!(back, chart);
}

#[test]
fn an_empty_else_and_no_else_stay_apart() {
    let with_else = |else_actions: Option<Vec<Action>>| {
        Statechart::new(
            "s",
            vec![{
                let mut s = State::atomic("s");
                s.on_entry = vec![Action {
                    kind: ActionKind::If {
                        cond: "c".into(),
                        actions: vec![],
                        else_ifs: vec![],
                        else_actions,
                    },
                }];
                s
            }],
        )
    };
    let none = with_else(None);
    let empty = with_else(Some(vec![]));
    let (none_value, none_back) = from_model(&none);
    let (empty_value, empty_back) = from_model(&empty);
    assert_ne!(none_value, empty_value);
    assert_eq!(none_back, none);
    assert_eq!(empty_back, empty);
}

#[test]
fn the_reserved_form_refuses_what_the_model_cannot_hold() {
    let machine = |action: &str| {
        format!(r#"{{"id":"m","initial":"a","states":{{"a":{{"entry":[{action}]}}}}}}"#)
    };
    for (action, name, pointer) in [
        (
            r#"{"type":"scxml.jump"}"#,
            "InvalidValue",
            "/states/a/entry/0/type",
        ),
        // An action after an invocation, which would come back before it.
        (
            r#"{"type":"scxml.invoke","params":{"src":"s"}},"later""#,
            "InvalidValue",
            "/states/a/entry/1",
        ),
        (
            r#"{"type":"scxml.raise","params":{"event":"e","extra":"x"}}"#,
            "UnexpectedKey",
            "/states/a/entry/0/params",
        ),
        (
            r#"{"type":"scxml.raise","params":{}}"#,
            "MissingKey",
            "/states/a/entry/0/params",
        ),
        // Without params, the place is the action, which the input has.
        (
            r#"{"type":"scxml.raise"}"#,
            "MissingKey",
            "/states/a/entry/0",
        ),
        (
            r#"{"type":"scxml.if","params":null}"#,
            "MissingKey",
            "/states/a/entry/0",
        ),
        (r#""scxml.cancel""#, "MissingKey", "/states/a/entry/0"),
        (
            r#"{"type":"scxml.send","params":{"event":"e","eventexpr":"x"}}"#,
            "UnexpectedKey",
            "/states/a/entry/0/params",
        ),
        (
            r#"{"type":"scxml.send","params":{"event":"e","content":{"expr":"x"}}}"#,
            "UnexpectedKey",
            "/states/a/entry/0/params",
        ),
        (
            r#"{"type":"scxml.send","params":{"event":7}}"#,
            "InvalidValue",
            "/states/a/entry/0/params/event",
        ),
        (
            r#"{"type":"scxml.if","params":{"branches":[]}}"#,
            "MissingKey",
            "/states/a/entry/0/params/branches",
        ),
        (
            r#"{"type":"scxml.if","params":{"branches":[{"actions":[]},{"cond":"c","actions":[]}]}}"#,
            "MissingKey",
            "/states/a/entry/0/params/branches/0",
        ),
        (
            r#"{"type":"scxml.if","params":{"branches":[{"cond":"c"},{"actions":[]},{"actions":[]}]}}"#,
            "MissingKey",
            "/states/a/entry/0/params/branches/1",
        ),
        (
            r#"{"type":"scxml.foreach","params":{"array":"xs","item":"x","actions":"no"}}"#,
            "InvalidValue",
            "/states/a/entry/0/params/actions",
        ),
        (
            r#"{"type":"scxml.if","params":{"branches":[{"cond":"c","actions":[{"type":"scxml.invoke"}]}]}}"#,
            "InvalidValue",
            "/states/a/entry/0/params/branches/0/actions/0",
        ),
    ] {
        let json = machine(action);
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        for result in [
            parse_xstate(&json),
            parse_xstate_value(value),
            untrusted(&json),
        ] {
            let err = refused(result, name);
            assert_eq!(pointer_of(&err), Some(pointer), "{action}");
        }
    }
}

// ── The action bound ───────────────────────────────────────────────────

/// `levels` ifs, each in the one branch of the one above, the deepest with
/// no action, as the reserved form.
fn nested_if_json(levels: usize) -> String {
    let mut action =
        String::from(r#"{"type":"scxml.if","params":{"branches":[{"cond":"c","actions":[]}]}}"#);
    for _ in 1..levels {
        action = format!(
            r#"{{"type":"scxml.if","params":{{"branches":[{{"cond":"c","actions":[{action}]}}]}}}}"#
        );
    }
    format!(r#"{{"id":"m","initial":"a","states":{{"a":{{"type":"final","entry":[{action}]}}}}}}"#)
}

/// The value of a JSON text nested deeper than serde_json's default
/// recursion limit of 128, read with the limit lifted.
fn deep_value(text: &str) -> serde_json::Value {
    let mut reader = serde_json::Deserializer::from_str(text);
    reader.disable_recursion_limit();
    serde::Deserialize::deserialize(&mut reader).unwrap()
}

/// `levels` ifs nested through the branch `how` picks, built without
/// recursion.
fn nested_if(levels: usize, how: usize) -> Action {
    let mut action = Action::custom("inner");
    for _ in 0..levels {
        action = Action {
            kind: match how {
                0 => ActionKind::If {
                    cond: "c".into(),
                    actions: vec![],
                    else_ifs: vec![ElseIf {
                        cond: "d".into(),
                        actions: vec![action],
                    }],
                    else_actions: None,
                },
                1 => ActionKind::If {
                    cond: "c".into(),
                    actions: vec![],
                    else_ifs: vec![],
                    else_actions: Some(vec![action]),
                },
                _ => ActionKind::Foreach {
                    array: "xs".into(),
                    item: "x".into(),
                    index: None,
                    actions: vec![action],
                },
            },
        };
    }
    action
}

#[test]
fn every_entry_refuses_actions_nested_past_the_bound() {
    let bound = scxml::MAX_ACTION_DEPTH;
    let past = ScxmlError::LimitExceeded {
        what: scxml::Limit::ActionNesting,
        limit: 32,
        actual: 33,
    };
    // MAX_ACTION_DEPTH levels below the top-level if are read; one more is
    // refused, by every reader.
    let within = nested_if_json(bound + 1);
    let over = nested_if_json(bound + 2);
    for result in [parse_xstate(&within), untrusted(&within)] {
        result.unwrap();
    }
    parse_xstate_value(deep_value(&within)).unwrap();
    for result in [
        parse_xstate(&over),
        parse_xstate_value(deep_value(&over)),
        untrusted(&over),
    ] {
        assert_eq!(result.unwrap_err(), past);
    }
    // The writers: an if nested through elseifs, through the else, through a
    // foreach, and in an invocation's finalize.
    for how in 0..3 {
        for (levels, ok) in [(bound, true), (bound + 1, false)] {
            let chart = Statechart::new(
                "s",
                vec![{
                    let mut s = State::atomic("s");
                    s.on_entry = vec![nested_if(levels, how)];
                    s
                }],
            );
            if ok {
                assert_eq!(parse_xstate(&to_xstate(&chart).unwrap()).unwrap(), chart);
            } else {
                assert_eq!(to_xstate(&chart).unwrap_err(), past);
                assert_eq!(to_xstate_value(&chart).unwrap_err(), past);
            }
        }
    }
    let mut chart = Statechart::new("s", vec![State::atomic("s")]);
    chart.states[0].invokes.push(scxml::Invoke {
        finalize: vec![nested_if(bound + 1, 0)],
        ..scxml::Invoke::new()
    });
    assert_eq!(to_xstate(&chart).unwrap_err(), past);
}

#[test]
fn the_bridge_bounds_actions_without_recursion() {
    let (writers, reader) = std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let mut chart = Statechart::new("s", vec![State::atomic("s")]);
            chart.states[0].on_entry = vec![nested_if(100_000, 0)];
            let writers = (
                to_xstate(&chart).map(|_| ()),
                to_xstate_value(&chart).map(|_| ()),
            );
            // A value of 100,000 nested reserved ifs, built by hand.
            let mut action = serde_json::Value::Null;
            for _ in 0..100_000 {
                let mut branch = serde_json::Map::new();
                branch.insert("cond".into(), "c".into());
                branch.insert("actions".into(), serde_json::Value::Array(vec![action]));
                let mut params = serde_json::Map::new();
                params.insert(
                    "branches".into(),
                    serde_json::Value::Array(vec![serde_json::Value::Object(branch)]),
                );
                let mut object = serde_json::Map::new();
                object.insert("type".into(), "scxml.if".into());
                object.insert("params".into(), serde_json::Value::Object(params));
                action = serde_json::Value::Object(object);
            }
            let mut state = serde_json::Map::new();
            state.insert("entry".into(), serde_json::Value::Array(vec![action]));
            let mut states = serde_json::Map::new();
            states.insert("a".into(), serde_json::Value::Object(state));
            let mut machine = serde_json::Map::new();
            machine.insert("initial".into(), "a".into());
            machine.insert("states".into(), serde_json::Value::Object(states));
            let reader = parse_xstate_value(serde_json::Value::Object(machine)).map(|_| ());
            std::mem::forget(chart);
            (writers, reader)
        })
        .unwrap()
        .join()
        .expect("the bridge returns on a small stack");
    for result in [writers.0, writers.1] {
        assert!(
            matches!(
                result,
                Err(ScxmlError::LimitExceeded {
                    what: scxml::Limit::ActionNesting,
                    ..
                })
            ),
            "{result:?}"
        );
    }
    assert!(
        matches!(
            reader,
            Err(ScxmlError::LimitExceeded {
                what: scxml::Limit::JsonNesting,
                ..
            })
        ),
        "{reader:?}"
    );
}

/// The deepest nesting of arrays and objects in a JSON text.
fn nesting_of(text: &str) -> usize {
    let (mut depth, mut deepest, mut in_string, mut escaped) = (0usize, 0usize, false, false);
    for b in text.bytes() {
        if in_string {
            match (escaped, b) {
                (true, _) => escaped = false,
                (false, b'\\') => escaped = true,
                (false, b'"') => in_string = false,
                _ => {}
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b'{' | b'[' => {
                depth += 1;
                deepest = deepest.max(depth);
            }
            b'}' | b']' => depth -= 1,
            _ => {}
        }
    }
    deepest
}

#[test]
fn the_json_bound_is_the_deepest_text_the_exporter_writes() {
    for (depth, entry) in [
        (scxml::DEFAULT_MAX_DEPTH, "parse_xstate"),
        (20, "parse_xstate_untrusted"),
    ] {
        let mut chart = deep_chart(depth);
        // The deepest state: two transitions on one event, so the key holds
        // an array, the first with actions nested to the bound through
        // elseifs, the deepest an if whose one branch holds no action.
        let mut deepest = &mut chart.states[0];
        while !deepest.children.is_empty() {
            deepest = &mut deepest.children[0];
        }
        let mut action = Action {
            kind: ActionKind::If {
                cond: "c".into(),
                actions: vec![],
                else_ifs: vec![],
                else_actions: None,
            },
        };
        for _ in 0..scxml::MAX_ACTION_DEPTH {
            action = Action {
                kind: ActionKind::If {
                    cond: "c".into(),
                    actions: vec![action],
                    else_ifs: vec![],
                    else_actions: None,
                },
            };
        }
        let mut first = Transition::new("go", "s0").with_action(action);
        first.targets.clear();
        let mut second = Transition::new("go", "s0").with_guard("g");
        second.targets.clear();
        deepest.transitions = vec![first, second];
        let text = to_xstate(&chart).unwrap();
        let bound = 2 * depth + 172;
        assert_eq!(nesting_of(&text), bound, "{entry}");
        let limits = InputLimits::default();
        let back = if entry == "parse_xstate" {
            parse_xstate(&text).unwrap()
        } else {
            parse_xstate_untrusted(&text, &limits).unwrap()
        };
        assert_eq!(back, chart, "{entry}");
        // One level deeper is refused for its nesting.
        let deeper = format!(
            r#"{{"id":"m","initial":"a","context":{{"x":{}0{}}},"states":{{"a":{{}}}}}}"#,
            "[".repeat(bound - 1),
            "]".repeat(bound - 1)
        );
        let result = if entry == "parse_xstate" {
            parse_xstate(&deeper)
        } else {
            parse_xstate_untrusted(&deeper, &limits)
        };
        assert_eq!(
            result.unwrap_err(),
            ScxmlError::LimitExceeded {
                what: scxml::Limit::JsonNesting,
                limit: bound,
                actual: bound + 1
            },
            "{entry}"
        );
    }
}

// ── Initials ───────────────────────────────────────────────────────────

#[test]
fn several_initial_targets_are_refused_by_the_writers() {
    // A valid SCXML initial set: one state in each region of a parallel child.
    let mut state = Statechart::new(
        "c",
        vec![State::compound(
            "c",
            "a",
            vec![State::parallel(
                "p",
                vec![
                    State::compound("r1", "a", vec![State::atomic("a")]),
                    State::compound("r2", "b", vec![State::atomic("b")]),
                ],
            )],
        )],
    );
    state.states[0].initial = vec!["a".into(), "b".into()];
    let mut chart = Statechart::new("x", vec![State::atomic("x"), State::atomic("y")]);
    chart.initial = vec!["x".into(), "y".into()];
    for (chart, place) in [(state, Some("c")), (chart, None)] {
        for result in [
            to_xstate(&chart).map(|_| ()),
            to_xstate_value(&chart).map(|_| ()),
        ] {
            assert_eq!(
                result.unwrap_err(),
                ScxmlError::XStateMismatch {
                    state: place.map(str::to_string),
                    transition: None,
                    pointer: None,
                    gap: scxml::XStateGap::Initial {
                        target: if place.is_some() { "b" } else { "y" }.into()
                    },
                }
            );
        }
    }
    // An empty chart list is the default entry, which is written.
    let mut chart = Statechart::new("x", vec![State::atomic("x"), State::atomic("y")]);
    chart.initial = vec![];
    assert_eq!(json_of(&chart)["initial"], "x");
}

#[test]
fn initial_content_survives_the_round_trip() {
    let mut chart = Statechart::new(
        "p",
        vec![State::compound(
            "p",
            "a",
            vec![State::atomic("a"), State::atomic("b")],
        )],
    );
    chart.states[0].initial_actions = vec![Action::raise("started"), Action::custom("log")];
    let (value, back) = from_model(&chart);
    assert_eq!(
        value["states"]["p"]["initial"],
        serde_json::json!({ "target": "a", "actions": [{ "type": "scxml.raise", "params": { "event": "started" } }, "log"] }),
        "{value}"
    );
    assert_eq!(back, chart);
}

#[test]
fn a_history_state_without_a_default_under_an_initial_with_actions_is_refused() {
    // XState enters a history node without a target and without a record
    // through its parent's initial, with the initial's actions; the chart
    // enters the parent's default entry for a history state without a
    // default, and runs no initial content for it.
    let json = r##"{"id":"m","initial":"o","states":{"o":{"on":{"in":"p.h"}},"p":{"initial":{"target":"a","actions":["first"]},"states":{"a":{"on":{"out":"#m.o"}},"h":{"type":"history"}}}}}"##;
    let value: serde_json::Value = serde_json::from_str(json).unwrap();
    for result in [
        parse_xstate(json),
        parse_xstate_value(value),
        untrusted(json),
    ] {
        assert_eq!(
            result.unwrap_err(),
            ScxmlError::XStateMismatch {
                state: Some("h".into()),
                transition: None,
                pointer: Some("/states/p/states/h".into()),
                gap: scxml::XStateGap::HistoryDefault { state: "h".into() },
            },
            "{json}"
        );
    }
    // The chart of the same form, written.
    let mut p = State::compound(
        "p",
        "a",
        vec![
            {
                let mut a = State::atomic("a");
                a.transitions = vec![Transition::new("out", "o")];
                a
            },
            State::history("h", HistoryKind::Shallow),
        ],
    );
    p.initial_actions = vec![Action::custom("first")];
    let mut o = State::atomic("o");
    o.transitions = vec![Transition::new("in", "h")];
    let chart = Statechart::new("o", vec![o, p]);
    let err = refused(to_xstate(&chart), "XStateMismatch::HistoryDefault");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::HistoryDefault { state }) if state == "h"),
        "{err:?}"
    );
    assert_eq!(to_xstate_value(&chart).unwrap_err(), err);
    // Without actions on the initial, the default is the initial's target.
    let plain = r##"{"id":"m","initial":"o","states":{"o":{"on":{"in":"p.h"}},"p":{"initial":"a","states":{"a":{"on":{"out":"#m.o"}},"h":{"type":"history"}}}}}"##;
    let chart = parse_xstate(plain).unwrap();
    assert_eq!(chart.states[1].children[1].transitions[0].targets, ["a"]);
    untrusted(plain).unwrap();
}

#[test]
fn a_history_state_that_enters_a_state_with_initial_actions_is_refused() {
    // XState enters a history node's targets without their initial's
    // actions; the chart enters them by default and runs them.
    let p = r#""p":{"initial":{"target":"x","actions":["in_p"]},"states":{"x":{"on":{"n":"y"}},"y":{"on":{"n":"x"}}}}"#;
    for (history, initial) in [
        (r#"{"type":"history"}"#, "p"),
        (r#"{"type":"history","target":"p"}"#, "z"),
        (r#"{"type":"history","history":"deep","target":"p"}"#, "z"),
    ] {
        let json = format!(
            r#"{{"id":"m","initial":"a","states":{{"a":{{"on":{{"go":"q.h"}}}},"q":{{"initial":"{initial}","on":{{"out":"a"}},"states":{{"h":{history},{p},"z":{{"on":{{"zz":"p"}}}}}}}}}}}}"#
        );
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        for result in [
            parse_xstate(&json),
            parse_xstate_value(value),
            untrusted(&json),
        ] {
            assert_eq!(
                result.unwrap_err(),
                ScxmlError::XStateMismatch {
                    state: Some("h".into()),
                    transition: None,
                    pointer: Some("/states/q/states/h".into()),
                    gap: scxml::XStateGap::HistoryDefault { state: "h".into() },
                },
                "{json}"
            );
        }
    }
    // A deep history state whose default is an atomic state reads.
    let deep = format!(
        r#"{{"id":"m","initial":"a","states":{{"a":{{"on":{{"go":"q.h"}}}},"q":{{"initial":"z","on":{{"out":"a"}},"states":{{"h":{{"type":"history","history":"deep"}},{p},"z":{{"on":{{"zz":"p"}}}}}}}}}}}}"#
    );
    untrusted(&deep).unwrap();
    // The chart of the second form, written.
    let mut p = State::compound("p", "x", vec![State::atomic("x")]);
    p.initial_actions = vec![Action::custom("in_p")];
    p.children[0].transitions = vec![Transition::new("n", "x")];
    let mut h = State::history("h", HistoryKind::Shallow);
    h.transitions = vec![Transition::eventless("p")];
    let mut z = State::atomic("z");
    z.transitions = vec![Transition::new("zz", "p")];
    let mut q = State::compound("q", "z", vec![h, p, z]);
    q.transitions = vec![Transition::new("out", "a")];
    let mut a = State::atomic("a");
    a.transitions = vec![Transition::new("go", "h")];
    let chart = Statechart::new("a", vec![a, q]);
    let err = refused(to_xstate(&chart), "XStateMismatch::HistoryDefault");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::HistoryDefault { state }) if state == "h"),
        "{err:?}"
    );
}

/// A machine whose parallel state `gg` has the compound region `c` and the
/// parallel region `g`, every region completing at once, with a `*` key
/// with the action `star` on the state `star`.
fn star_beside_a_nested_completion(star: &str) -> String {
    let on = |id: &str| {
        if id == star {
            r#","on":{"*":{"actions":["star"]}}"#
        } else {
            ""
        }
    };
    format!(
        r#"{{"id":"m","initial":"top","states":{{"top":{{"initial":"gg"{top},"states":{{"gg":{{"type":"parallel"{gg},"states":{{"c":{{"initial":"c1"{c},"states":{{"c1":{{"always":"cf"}},"cf":{{"type":"final"}}}}}},"g":{{"type":"parallel","states":{{"a":{{"initial":"a1","states":{{"a1":{{"always":"af"}},"af":{{"type":"final"}}}}}},"b":{{"initial":"b1","states":{{"b1":{{"always":"bf"}},"bf":{{"type":"final"}}}}}}}}}}}}}}}}}},"z":{{"always":"gg"{z}}}}}}}"#,
        top = on("top"),
        gg = on("gg"),
        c = on("c"),
        z = on("z"),
    )
}

#[test]
fn a_star_key_beside_a_parallel_state_that_completes_through_a_parallel_child_is_read() {
    // XState raises the completion of g and then of gg when g's last region
    // completes, and so does the chart, so `*` takes both in the same runs.
    for star in ["top", "gg", "c", "z"] {
        let json = star_beside_a_nested_completion(star);
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        let chart = parse_xstate(&json).unwrap_or_else(|e| panic!("{star}: {e:?}"));
        assert_eq!(parse_xstate_value(value), Ok(chart.clone()), "{star}");
        to_xstate(&chart).unwrap_or_else(|e| panic!("{star}: {e:?}"));
    }
    // The chart of the oracle's case, written.
    let chart = scxml::parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="top" name="m"><state id="top" initial="gg"><transition event="*"><log label="log"/></transition><parallel id="gg"><state id="c" initial="c1"><state id="c1"><transition target="cf"/></state><final id="cf"/></state><parallel id="g"><state id="a" initial="a1"><state id="a1"><transition target="af"/></state><final id="af"/></state><state id="b" initial="b1"><state id="b1"><transition target="bf"/></state><final id="bf"/></state></parallel></parallel></state></scxml>"#,
    )
    .unwrap();
    to_xstate(&chart).unwrap();
    to_xstate_value(&chart).unwrap();
}

/// A machine whose parallel state `gg` has the compound region `c` and the
/// final child `f`, with a `*` key with the action `star` on the state
/// `star`.
fn star_beside_a_final_child(star: &str) -> String {
    let on = |id: &str| {
        if id == star {
            r#","on":{"*":{"actions":["star"]}}"#
        } else {
            ""
        }
    };
    format!(
        r#"{{"id":"m","initial":"top","states":{{"top":{{"initial":"gg"{top},"states":{{"gg":{{"type":"parallel"{gg},"states":{{"c":{{"initial":"c1"{c},"states":{{"c1":{{}},"cf":{{"type":"final"}}}}}},"f":{{"type":"final"}}}}}}}}}},"z":{{"always":"top"{z}}}}}}}"#,
        top = on("top"),
        gg = on("gg"),
        c = on("c"),
        z = on("z"),
    )
}

#[test]
fn a_star_key_beside_a_parallel_state_with_a_final_child_is_refused() {
    // The chart completes gg when f is entered, with gg; XState counts f as
    // a complete region and completes gg only when c completes, which it
    // never does here, so `*` takes that completion in other runs.
    for (star, pointer) in [
        ("top", "/states/top/on/*"),
        ("gg", "/states/top/states/gg/on/*"),
        ("c", "/states/top/states/gg/states/c/on/*"),
    ] {
        let json = star_beside_a_final_child(star);
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        for result in [parse_xstate(&json), parse_xstate_value(value)] {
            assert_eq!(
                result.unwrap_err(),
                ScxmlError::XStateMismatch {
                    state: Some(star.into()),
                    transition: None,
                    pointer: Some(pointer.into()),
                    gap: scxml::XStateGap::Completion { state: "gg".into() },
                },
                "{json}"
            );
        }
    }
    // A state no active configuration holds beside gg takes no completion
    // of gg; without a `*` key the lenient entry reads the final child, and
    // the strict entry refuses it.
    parse_xstate(&star_beside_a_final_child("z")).unwrap();
    let json = star_beside_a_final_child("");
    parse_xstate(&json).unwrap();
    let err = refused(untrusted(&json), "XStateMismatch::Completion");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::Completion { state }) if state == "gg"),
        "{err:?}"
    );
}

// ── Wildcards below a delay ────────────────────────────────────────────

#[test]
fn every_entry_refuses_a_wildcard_key_below_a_delay() {
    let star = r#"{"id":"m","initial":"p","states":{"p":{"initial":"c","after":{"1000":"x"},"states":{"c":{"on":{"*":"y"}}}},"x":{},"y":{}}}"#;
    let two_down = r#"{"id":"m","initial":"p","states":{"p":{"initial":"c","after":{"1000":"x"},"states":{"c":{"initial":"d","states":{"d":{"on":{"xstate.after.*":"y"}}}}}},"x":{},"y":{}}}"#;
    for (json, state, pointer) in [
        (star, "c", "/states/p/states/c/on/*"),
        (
            two_down,
            "d",
            "/states/p/states/c/states/d/on/xstate.after.*",
        ),
    ] {
        let value: serde_json::Value = serde_json::from_str(json).unwrap();
        for result in [
            parse_xstate(json),
            parse_xstate_value(value),
            untrusted(json),
        ] {
            assert_eq!(
                result.unwrap_err(),
                ScxmlError::XStateMismatch {
                    state: Some(state.into()),
                    transition: None,
                    pointer: Some(pointer.into()),
                    gap: scxml::XStateGap::WildcardBelowDelay {
                        delayed: "p".into()
                    },
                },
                "{json}"
            );
        }
    }
    // A `*` beside the delayed state is read by the lenient entries.
    let beside = r#"{"id":"m","initial":"p","states":{"p":{"after":{"1000":"x"}},"q":{"on":{"*":"y"}},"x":{},"y":{}}}"#;
    parse_xstate(beside).unwrap();
}

// ── Description and the dropped keys ───────────────────────────────────

#[test]
fn description_is_refused_by_the_strict_entry_and_dropped_with_a_warning() {
    let json = r#"{"id":"m","initial":"a","description":"d","states":{"a":{"description":"d","on":{"GO":{"target":"b","description":"d"}}},"b":{"type":"final"}}}"#;
    let err = refused(untrusted(json), "UnexpectedKey");
    assert!(
        matches!(&err, ScxmlError::UnexpectedKey { pointer, key } if pointer.is_empty() && key == "description"),
        "{err:?}"
    );
    let dropped = |pointer: &str| scxml::Warning::DroppedKey {
        pointer: pointer.into(),
        key: "description".into(),
    };
    let expected = [
        dropped(""),
        dropped("/states/a"),
        dropped("/states/a/on/GO"),
    ];
    let (chart, warnings) = parse_xstate_with_warnings(json).unwrap();
    assert_eq!(warnings, expected);
    assert_eq!(chart, parse_xstate(json).unwrap());
    let value: serde_json::Value = serde_json::from_str(json).unwrap();
    let (from_value, warnings) = parse_xstate_value_with_warnings(value).unwrap();
    assert_eq!(warnings.len(), 3);
    assert_eq!(from_value, chart);
    for (strict, pointer) in [
        (
            r#"{"id":"m","initial":"a","states":{"a":{"description":"d","on":{"GO":"b"}},"b":{"type":"final"}}}"#,
            "/states/a",
        ),
        (
            r#"{"id":"m","initial":"a","states":{"a":{"on":{"GO":{"target":"b","description":"d"}}},"b":{"type":"final"}}}"#,
            "/states/a/on/GO",
        ),
    ] {
        let err = refused(untrusted(strict), "UnexpectedKey");
        assert_eq!(pointer_of(&err), Some(pointer));
    }
}

#[test]
fn the_lenient_entries_report_every_key_they_drop() {
    let json = r#"{"id":"m","initial":"p","states":{"p":{"initial":"a","meta":1,"states":{"a":{"target":"b","initial":"x","on":{"GO":"b"}},"b":{},"h":{"type":"history","target":"a","on":{"X":"a"}}}}}}"#;
    let (_, warnings) = parse_xstate_with_warnings(json).unwrap();
    let dropped = |pointer: &str, key: &str| scxml::Warning::DroppedKey {
        pointer: pointer.into(),
        key: key.into(),
    };
    assert_eq!(
        warnings,
        [
            dropped("/states/p", "meta"),
            dropped("/states/p/states/a", "target"),
            dropped("/states/p/states/a", "initial"),
            dropped("/states/p/states/h", "on"),
        ]
    );
    assert!(untrusted(json).is_err());
}

/// The named machines kept as data in `tests/xstate_named`, each with
/// what the strict entry must do with it: checked here without XState. The
/// entry column of the refusal table is checked with them by what the
/// entries do: a refusal the table gives to the strict entry alone is not
/// the lenient entries' refusal of the same machine, and a machine the
/// strict entry carries is read by the lenient ones.
#[test]
fn the_named_machines_are_carried_or_refused_as_the_refusal_table_says() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/xstate_named");
    let folder = std::fs::read_dir(&root).unwrap_or_else(|e| panic!("{}: {e}", root.display()));
    let mut strict_alone: Vec<String> = Vec::new();
    let mut seen = 0;
    for file in folder
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|e| e == "json"))
    {
        let text = std::fs::read_to_string(&file).unwrap();
        let list: Vec<serde_json::Value> = serde_json::from_str(&text).unwrap();
        for entry in list {
            let name = entry["name"].as_str().unwrap();
            let machine = entry["machine"].as_str().unwrap();
            let strict = untrusted(machine);
            let lenient = parse_xstate(machine);
            seen += 1;
            let Some(refusal) = entry["expect"].as_str().unwrap().strip_prefix("Refused: ") else {
                strict.unwrap_or_else(|e| panic!("{name}: {e:?}"));
                lenient.unwrap_or_else(|e| panic!("{name}: the lenient entry: {e:?}"));
                continue;
            };
            let err = strict.expect_err(name);
            assert_eq!(refusal_name(&err), refusal, "{name}: {err:?}");
            // A refusal of the chart's check is not one of the table.
            let Some((_, entries, _)) = REFUSALS.iter().find(|(n, _, _)| *n == refusal) else {
                continue;
            };
            assert!(entries.contains('S'), "{name}: {refusal}");
            if !entries.contains('L') {
                strict_alone.push(refusal.to_string());
                assert!(
                    !lenient.as_ref().is_err_and(|e| refusal_name(e) == refusal),
                    "{name}: the lenient entry makes a refusal of the strict entry alone: {lenient:?}"
                );
            }
        }
    }
    assert!(seen > 0);
    strict_alone.sort_unstable();
    strict_alone.dedup();
    println!(
        "{seen} named machines; refusals of the strict entry alone with a machine: {}",
        strict_alone.join("; ")
    );
}

/// XState selects eventless transitions over the active atomic states in
/// the order they were entered, SCXML in document order, so once one region
/// of a parallel state has moved and another has not, XState runs the
/// actions of eventless transitions in two regions in another order, and of
/// two that conflict takes the other. The strict entry refuses a parallel
/// state with eventless transitions in two regions that both have actions,
/// or that both have targets with one leaving its region; the lenient
/// entries read it, and the writers write its chart.
#[test]
fn eventless_transitions_in_two_regions_that_xstate_selects_in_another_order_are_refused_by_the_strict_entry()
 {
    // `d` leaves the parallel state and conflicts with `a` and `b`.
    let leaving = r##"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"r1":{"initial":"a","states":{"a":{"always":"b"},"b":{"always":"c"},"c":{"entry":"seen","on":{"reset":"a"}}}},"r2":{"initial":"d","states":{"d":{"always":"#m.out"}}}}},"out":{"type":"final"}}}"##;
    // `b` and `d` stay in their regions and both have actions.
    let acting = r##"{"id":"m","initial":"p","states":{"p":{"type":"parallel","states":{"r1":{"initial":"a","states":{"a":{"on":{"go":"b"}},"b":{"always":{"target":"c","actions":["fromB"]}},"c":{}}},"r2":{"initial":"d","states":{"d":{"always":{"target":"e","guard":"onGo","actions":["fromD"]}},"e":{}}}}}}}"##;
    for json in [leaving, acting] {
        let err = refused(untrusted(json), "XStateMismatch::EventlessOrder");
        assert_eq!(
            err,
            ScxmlError::XStateMismatch {
                state: Some("p".into()),
                transition: None,
                pointer: Some("/states/p".into()),
                gap: scxml::XStateGap::EventlessOrder { state: "p".into() },
            },
            "{json}"
        );
        let chart = parse_xstate(json).unwrap_or_else(|e| panic!("{json}: {e}"));
        parse_xstate_value(serde_json::from_str(json).unwrap()).unwrap();
        to_xstate(&chart).unwrap();
    }
    // Eventless transitions in two regions that stay in their regions and
    // run no action, and eventless transitions with actions in one region
    // only, run alike.
    let inside = r##"{"id":"m","initial":"o","states":{"o":{"on":{"go":"p"}},"p":{"type":"parallel","on":{"out":"o"},"states":{"r1":{"initial":"a","states":{"a":{"always":"b"},"b":{"on":{"back":"a"}}}},"r2":{"initial":"d","states":{"d":{"always":{"target":"e","guard":"onGo"}},"e":{"on":{"again":"d"}}}}}}}}"##;
    let one = r##"{"id":"m","initial":"o","states":{"o":{"on":{"go":"p"}},"p":{"type":"parallel","on":{"out":"o"},"states":{"r1":{"initial":"a","states":{"a":{"always":{"target":"b","actions":["fromA"]}},"b":{"on":{"back":"a"}}}},"r2":{"initial":"d","states":{"d":{"always":{"target":"e","guard":"onGo"}},"e":{"on":{"again":"d"}}}}}}}}"##;
    for json in [inside, one] {
        untrusted(json).unwrap_or_else(|e| panic!("{json}: {e}"));
    }
}

/// XState runs the actions of a compound state's `initial` only for a state
/// it enters as a target or as its parent's default, so a region of a
/// parallel state that a transition enters beside a target in another
/// region runs none; SCXML enters the region by default and runs them. The
/// strict entry refuses the region; the lenient entries read it, and the
/// writers write its chart.
#[test]
fn a_region_whose_initial_holds_actions_entered_beside_a_target_in_another_region_is_refused_by_the_strict_entry()
 {
    let json = r##"{"id":"m","initial":"a","states":{"a":{"on":{"go":"#m.p.r1.y"}},"p":{"type":"parallel","states":{"r1":{"initial":"x","states":{"x":{},"y":{"entry":["enY"]}}},"r2":{"initial":{"target":"u","actions":["initR2"]},"entry":["enR2"],"states":{"u":{"entry":["enU"]}}}}}}}"##;
    let err = refused(untrusted(json), "XStateMismatch::RegionInitial");
    assert_eq!(
        err,
        ScxmlError::XStateMismatch {
            state: Some("r2".into()),
            transition: None,
            pointer: Some("/states/p/states/r2/initial".into()),
            gap: scxml::XStateGap::RegionInitial { state: "r2".into() },
        }
    );
    let chart = parse_xstate(json).unwrap();
    parse_xstate_value(serde_json::from_str(json).unwrap()).unwrap();
    to_xstate(&chart).unwrap();
    // The parallel state entered by default, a target in the region itself,
    // and a transition inside the other region run alike.
    let default = r##"{"id":"m","initial":"a","states":{"a":{"on":{"go":"p"}},"p":{"type":"parallel","on":{"out":"a"},"states":{"r1":{"initial":"x","states":{"x":{"on":{"n":"y"}},"y":{"on":{"n":"x"}}}},"r2":{"initial":{"target":"u","actions":["initR2"]},"states":{"u":{"on":{"k":"v"}},"v":{"on":{"k":"u"}}}}}}}}"##;
    let into_it = r##"{"id":"m","initial":"a","states":{"a":{"on":{"go":"#m.p.r2.v"}},"p":{"type":"parallel","on":{"out":"a"},"states":{"r1":{"initial":"x","states":{"x":{"on":{"n":"y"}},"y":{"on":{"n":"x"}}}},"r2":{"initial":{"target":"u","actions":["initR2"]},"states":{"u":{"on":{"k":"v"}},"v":{"on":{"k":"u"}}}}}}}}"##;
    for json in [default, into_it] {
        untrusted(json).unwrap_or_else(|e| panic!("{json}: {e}"));
    }
}

/// XState restores a shallow history's record without running the
/// restored state's initial actions; SCXML enters it by default and runs
/// them. The strict entry refuses a shallow history state beside a compound
/// state whose `initial` holds actions; the lenient entries read it, and
/// the writers write its chart. A deep history records atomic states,
/// whose ancestors both formats enter without their initial's actions.
#[test]
fn a_shallow_history_state_beside_a_state_whose_initial_holds_actions_is_refused_by_the_strict_entry()
 {
    let json = r##"{"id":"m","initial":"q","states":{"q":{"initial":"c","entry":["enQ"],"states":{"h":{"type":"history","target":"d"},"c":{"initial":{"target":"c1","actions":["initC"]},"entry":["enC"],"states":{"c1":{"entry":["enC1"],"on":{"next":"c2"}},"c2":{"entry":["enC2"]}}},"d":{}},"on":{"out":"o"}},"o":{"on":{"back":"#m.q.h"}}}}"##;
    let err = refused(untrusted(json), "XStateMismatch::RestoredInitial");
    assert_eq!(
        err,
        ScxmlError::XStateMismatch {
            state: Some("h".into()),
            transition: None,
            pointer: Some("/states/q/states/h".into()),
            gap: scxml::XStateGap::RestoredInitial { state: "c".into() },
        }
    );
    let chart = parse_xstate(json).unwrap();
    parse_xstate_value(serde_json::from_str(json).unwrap()).unwrap();
    to_xstate(&chart).unwrap();
    let deep = r##"{"id":"m","initial":"q","states":{"q":{"initial":"c","on":{"out":"o"},"states":{"h":{"type":"history","history":"deep","target":"d"},"c":{"initial":{"target":"c1","actions":["initC"]},"states":{"c1":{"on":{"next":"c2"}},"c2":{"on":{"next":"c1"}}}},"d":{"on":{"next":"c"}}}},"o":{"on":{"back":"#m.q.h"}}}}"##;
    untrusted(deep).unwrap_or_else(|e| panic!("{deep}: {e}"));
}

/// The Recommendation (3.11) requires the targets of a transition to be a
/// legal state specification, in which no state is an ancestor of another.
/// XState enters a parallel state listed after a state below it as one
/// configuration, but the chart such a machine reads to holds no legal
/// target list, so the strict entry and the writers refuse it, in either
/// order, as they refuse the parallel state listed first.
#[test]
fn a_target_list_with_a_state_and_a_state_below_it_is_refused_by_the_strict_entry_and_the_writers()
{
    for (targets, below) in [(r##"["#y","#P"]"##, "y"), (r##"["#b","#y","#P"]"##, "b")] {
        let json = machine_with_targets(targets);
        let err = refused(untrusted(&json), "XStateMismatch::TargetSet");
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::TargetSet { first, second }) if first == "P" && second == below),
            "{targets}: {err:?}"
        );
        assert!(
            pointer_of(&err).is_some_and(|p| p.starts_with("/states/s/on/GO")),
            "{targets}: {err:?}"
        );
    }
    // From the parallel state itself, with reenter.
    let json = r##"{"id":"m","initial":"P","states":{"P":{"id":"P","type":"parallel","on":{"R":{"target":["#y","#P"],"reenter":true},"OUT":"q"},"states":{"r1":{"initial":"a","states":{"a":{"on":{"N1":"b"}},"b":{"on":{"N1":"a"}}}},"r2":{"initial":"x","states":{"x":{"on":{"N2":"y"}},"y":{"id":"y","on":{"N2":"x"}}}}}},"q":{"on":{"BACK":"P"}}}}"##;
    refused(untrusted(json), "XStateMismatch::TargetSet");
    // A chart written with the state below first.
    let mut a = State::atomic("a");
    a.transitions = vec![Transition::new("GO", "y")];
    a.transitions[0].targets.push("P".into());
    let chart = Statechart::new(
        "s",
        vec![
            {
                let mut s = State::atomic("s");
                s.transitions = vec![Transition::new("IN", "P")];
                s
            },
            State::parallel(
                "P",
                vec![
                    State::compound("r1", "a", vec![a, State::atomic("b")]),
                    State::compound("r2", "x", vec![State::atomic("x"), State::atomic("y")]),
                ],
            ),
        ],
    );
    let err = refused(to_xstate(&chart), "XStateMismatch::TargetSet");
    assert_eq!(to_xstate_value(&chart).unwrap_err(), err);
}

/// The lenient entries drop a parallel state listed after every target
/// below it, which XState enters as the configuration the other targets
/// name, and name it in a `Warning::RedundantTarget`; every other list with
/// a state and a state below it, which XState enters as two children of one
/// compound state, they refuse, as they refuse a list that still holds two
/// states of one compound state once the parallel state is dropped. The
/// leniency may be withdrawn in a later minor release; this test group goes
/// with it.
#[test]
fn the_lenient_entries_drop_a_parallel_state_listed_after_the_targets_below_it_with_a_warning() {
    for (targets, kept, dropped) in [
        (r##"["#y","#P"]"##, &["y"][..], &["P"][..]),
        (r##"["#b","#y","#P"]"##, &["b", "y"][..], &["P"][..]),
        (r##"["#b","#y","#P","#P"]"##, &["b", "y"][..], &["P"][..]),
    ] {
        let json = machine_with_targets(targets);
        let (chart, warnings) =
            parse_xstate_with_warnings(&json).unwrap_or_else(|e| panic!("{targets}: {e}"));
        assert_eq!(chart.states[0].transitions[0].targets, kept, "{targets}");
        let named: Vec<&str> = warnings
            .iter()
            .filter_map(|w| match w {
                scxml::Warning::RedundantTarget { pointer, target } => {
                    assert!(
                        pointer.starts_with("/states/s/on/GO"),
                        "{targets}: {pointer}"
                    );
                    Some(target.as_str())
                }
                _ => None,
            })
            .collect();
        assert_eq!(named, dropped, "{targets}");
        // The value form reads the states in sorted order, and drops alike.
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        let (sorted, again) = parse_xstate_value_with_warnings(value).unwrap();
        let s = sorted.states.iter().find(|st| st.id == "s").unwrap();
        assert_eq!(s.transitions[0].targets, kept, "{targets}");
        assert_eq!(again, warnings, "{targets}");
        // The chart's list is one the writers write.
        to_xstate(&chart).unwrap_or_else(|e| panic!("{targets}: {e}"));
    }
    // A parallel state listed before a target below it, and a compound
    // state in either order: XState enters two children of one compound
    // state, so the lenient entries refuse the list as the strict one does.
    for (targets, first, second) in [
        (r##"["#P","#y"]"##, "P", "y"),
        (r##"["#b","#P","#y"]"##, "P", "b"),
        (r##"["#a","#P","#y"]"##, "P", "a"),
        (r##"["#y","#P","#b"]"##, "P", "y"),
        (r##"["#r2","#y"]"##, "r2", "y"),
        (r##"["#y","#r2"]"##, "r2", "y"),
    ] {
        let json = machine_with_targets(targets);
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        for result in [parse_xstate(&json), parse_xstate_value(value)] {
            let err = refused(result, "XStateMismatch::TargetSet");
            assert!(
                matches!(gap_of(&err), Some(scxml::XStateGap::TargetSet { first: f, second: s }) if f == first && s == second),
                "{targets}: {err:?}"
            );
        }
    }
    // Two states of one compound state are left once the parallel state
    // above them is dropped.
    let json = machine_with_targets(r##"["#x","#y","#P"]"##);
    let err = refused(parse_xstate(&json), "XStateMismatch::TargetSet");
    assert!(
        matches!(gap_of(&err), Some(scxml::XStateGap::TargetSet { first, second }) if first == "x" && second == "y"),
        "{err:?}"
    );
    // A list with no target above another gives no such warning.
    let (_, warnings) =
        parse_xstate_with_warnings(&machine_with_targets(r##"["#b","#y"]"##)).unwrap();
    assert!(warnings.is_empty(), "{warnings:?}");
}

/// Two states of one compound state (or two top-level states) in one
/// target list: the Recommendation allows no such list, and XState enters
/// both, a configuration no chart can hold, so every entry refuses it and
/// the writers refuse a chart that holds it.
#[test]
fn two_states_of_one_compound_state_are_refused_by_every_entry_and_the_writers() {
    for (targets, first, second) in [
        (r##"["#x","#y"]"##, "x", "y"),
        (r##"["#m.s","#y"]"##, "s", "y"),
    ] {
        let json = machine_with_targets(targets);
        let value: serde_json::Value = serde_json::from_str(&json).unwrap();
        for result in [
            untrusted(&json),
            parse_xstate(&json),
            parse_xstate_value(value),
        ] {
            let err = refused(result, "XStateMismatch::TargetSet");
            assert!(
                matches!(gap_of(&err), Some(scxml::XStateGap::TargetSet { first: f, second: s }) if f == first && s == second),
                "{targets}: {err:?}"
            );
            assert!(
                pointer_of(&err).is_some_and(|p| p.starts_with("/states/s/on/GO")),
                "{targets}: {err:?}"
            );
        }
    }
    // A history default is held to the same rule on every entry.
    let json = r##"{"id":"m","initial":"x","states":{"x":{"on":{"GO":"p.h"}},"p":{"initial":"a","on":{"OUT":"x"},"states":{"a":{"on":{"N":"b"}},"b":{"on":{"N":"a"}},"h":{"type":"history","target":["a","b"]}}}}}"##;
    refused(untrusted(json), "XStateMismatch::TargetSet");
    refused(parse_xstate(json), "XStateMismatch::TargetSet");
    // A chart that holds such a list is refused by both writers.
    let mut s = State::atomic("s");
    s.transitions = vec![Transition::new("GO", "x")];
    s.transitions[0].targets.push("y".into());
    let chart = Statechart::new(
        "s",
        vec![
            s,
            State::compound("r", "x", vec![State::atomic("x"), State::atomic("y")]),
        ],
    );
    let err = refused(to_xstate(&chart), "XStateMismatch::TargetSet");
    assert_eq!(to_xstate_value(&chart).unwrap_err(), err);
}

/// The lenient drop of a parallel state listed after every target below it
/// walks up from each target as far as the depth limit the machine was read
/// under, so a parallel state far above its target under a caller's limit is
/// dropped as one near it is. Part of the lenient drop's test group.
#[test]
fn the_lenient_drop_reaches_a_parallel_state_at_every_depth_its_limit_admits() {
    let limits = InputLimits::default().with_max_depth(Depth::new(100).unwrap());
    for depth in [10, 70, 99] {
        let mut chain = String::new();
        for i in 1..depth {
            let next = i + 1;
            chain += &format!(r#"{{"id":"s{i}","initial":"s{next}","states":{{"s{next}":"#);
        }
        chain += &format!(r#"{{"id":"s{depth}","type":"final"}}"#);
        chain += &"}}".repeat(depth - 1);
        let json = format!(
            r##"{{"id":"m","initial":"q","states":{{"q":{{"on":{{"GO":{{"target":["#s{depth}","#p"]}}}}}},"p":{{"id":"p","type":"parallel","states":{{"r":{{"initial":"x","states":{{"x":{{}}}}}},"s1":{chain}}}}}}}}}"##
        );
        let (chart, warnings) = scxml::xstate::parse_xstate_with(&json, &limits)
            .unwrap_or_else(|e| panic!("{depth}: {e}"));
        assert_eq!(
            chart.states[0].transitions[0].targets,
            [format!("s{depth}")],
            "{depth}"
        );
        assert_eq!(
            warnings,
            [scxml::Warning::RedundantTarget {
                pointer: "/states/q/on/GO".into(),
                target: "p".into(),
            }],
            "{depth}"
        );
    }
}

/// The value reader that takes an `InputLimits` reads as
/// `parse_xstate_value_with_warnings` does under the limits' depth limit, in
/// place of the default of 64, and gives what the text reader with limits
/// gives for the same machine; the byte bound does not apply to a value
/// already parsed.
#[test]
fn the_value_reader_with_limits_reads_under_their_depth_limit() {
    use scxml::xstate::{parse_xstate_value_with, parse_xstate_with};
    // A chain of 81 states, the innermost at depth 80, built as a value
    // (serde_json's own reader stops at 128 levels of nesting) and written
    // as text for the text reader.
    let mut machine = serde_json::json!({ "id": "s80" });
    for level in (0..80).rev() {
        let child = format!("s{}", level + 1);
        machine = serde_json::json!({ "initial": child.clone(), "states": { child: machine } });
    }
    let machine = serde_json::json!({ "id": "m", "initial": "s0", "states": { "s0": machine } });
    let json = serde_json::to_string(&machine).unwrap();
    let value = || machine.clone();
    assert!(matches!(
        parse_xstate_value_with_warnings(value()),
        Err(ScxmlError::DepthLimitExceeded { limit: 64, .. })
    ));
    let deep = InputLimits::default().with_max_depth(Depth::new(100).unwrap());
    let read = parse_xstate_value_with(value(), &deep).unwrap();
    assert_eq!(scxml::stats(&read.0).max_depth, 80);
    assert_eq!(read, parse_xstate_with(&json, &deep).unwrap());
    // The byte bound counts text, and a value has none.
    let tiny = deep.with_max_input_bytes(16);
    assert_eq!(parse_xstate_value_with(value(), &tiny).unwrap(), read);
    // A shallower limit refuses the chain.
    let shallow = InputLimits::default().with_max_depth(Depth::new(20).unwrap());
    assert!(matches!(
        parse_xstate_value_with(value(), &shallow),
        Err(ScxmlError::DepthLimitExceeded { limit: 20, .. })
    ));
    // A shallow machine with a dropped key reads, warnings and all, as the
    // value reader without limits reads it.
    let flat = r#"{"id":"m","initial":"a","states":{"a":{"on":{"go":"b"},"tags":["x"]},"b":{}}}"#;
    let flat_value = serde_json::from_str::<serde_json::Value>(flat).unwrap();
    assert_eq!(
        parse_xstate_value_with(flat_value.clone(), &InputLimits::default()).unwrap(),
        parse_xstate_value_with_warnings(flat_value).unwrap()
    );
}

/// The lenient entries refuse a state and a state far below it that is not
/// the one list they drop from, a compound state in either order or a
/// parallel state listed before the state below it, however deep the lower
/// state lies under the caller's depth limit, as the strict entry does.
#[test]
fn the_lenient_entries_refuse_clashing_targets_at_every_depth_their_limit_admits() {
    use scxml::xstate::parse_xstate_with;
    let limits = InputLimits::default().with_max_depth(Depth::new(100).unwrap());
    for depth in [10, 70, 100] {
        let deepest = format!(r#"{{"id":"s{depth}","type":"final"}}"#);
        for targets in [
            format!(r##"["#s1","#s{depth}"]"##),
            format!(r##"["#s{depth}","#s1"]"##),
        ] {
            let beside = format!(r#"{{"on":{{"GO":{{"target":{targets}}}}}}}"#);
            let json = chain_beside(depth, &beside, &deepest);
            let err = refused(
                parse_xstate_with(&json, &limits),
                "XStateMismatch::TargetSet",
            );
            assert!(
                matches!(gap_of(&err), Some(scxml::XStateGap::TargetSet { first, second }) if first == "s1" && second == &format!("s{depth}")),
                "{depth}: {err:?}"
            );
        }
    }
    for depth in [10, 70, 99] {
        let mut chain = String::new();
        for i in 1..depth {
            let next = i + 1;
            chain += &format!(r#"{{"id":"s{i}","initial":"s{next}","states":{{"s{next}":"#);
        }
        chain += &format!(r#"{{"id":"s{depth}","type":"final"}}"#);
        chain += &"}}".repeat(depth - 1);
        let json = format!(
            r##"{{"id":"m","initial":"q","states":{{"q":{{"on":{{"GO":{{"target":["#p","#s{depth}"]}}}}}},"p":{{"id":"p","type":"parallel","states":{{"r":{{"initial":"x","states":{{"x":{{}}}}}},"s1":{chain}}}}}}}}}"##
        );
        let err = refused(
            parse_xstate_with(&json, &limits),
            "XStateMismatch::TargetSet",
        );
        assert!(
            matches!(gap_of(&err), Some(scxml::XStateGap::TargetSet { first, second }) if first == "p" && second == &format!("s{depth}")),
            "{depth}: {err:?}"
        );
    }
}

// ── The place of a transition among the children ───────────────────────

/// `to_xstate` writes no place of a transition among its state's children:
/// the export of a chart that places transitions after child states is the
/// export of the chart with every transition before them, and reads back so.
#[test]
fn to_xstate_writes_no_place_of_a_transition_among_the_children() {
    fn unplace(state: &mut State) {
        state
            .transitions
            .iter_mut()
            .for_each(|t| t.children_before = 0);
        state.children.iter_mut().for_each(unplace);
    }
    fn placed(state: &State) -> bool {
        state.transitions.iter().any(|t| t.children_before > 0) || state.children.iter().any(placed)
    }
    let chart = scxml::parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
             <parallel id="p">
               <state id="a" initial="a1">
                 <state id="a1"><transition event="go" target="a2"/></state>
                 <state id="a2"/>
               </state>
               <state id="b"><state id="b1"/></state>
               <transition event="stop" target="done"/>
             </parallel>
             <final id="done"/>
           </scxml>"#,
    )
    .unwrap();
    assert_eq!(chart.states[0].transitions[0].children_before, 2);
    let mut unplaced = chart.clone();
    unplaced.states.iter_mut().for_each(unplace);
    let exported = to_xstate(&chart).unwrap();
    assert_eq!(exported, to_xstate(&unplaced).unwrap());
    let back = parse_xstate(&exported).unwrap();
    assert!(!back.states.iter().any(placed), "{exported}");
}
