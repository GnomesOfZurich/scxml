//! The JSON form of the IR against `schema/resolved-chart.layout-1.schema.json`.
#![cfg(feature = "json")]

// Public, so that the validator's items this file does not use are not dead
// code here.
#[path = "common/json_schema.rs"]
pub mod json_schema;

// Public for the same reason: the examples of `examples/`, listed when a test
// runs, and the chart of every form.
#[path = "common/examples.rs"]
pub mod examples;

// Public for the same reason: the one rule of the goldens.
#[path = "common/golden.rs"]
pub mod golden;

// Public for the same reason: the hostile charts of the IR.
#[path = "common/hostile_ir.rs"]
pub mod hostile_ir;

use scxml::{
    Action, ActionKind, Content, ElseIf, Invoke, InvokeData, InvokeSource, Param, ParamValue,
    ResolvedChart, SendMessage, State, Statechart, Transition, ValueOrExpr, resolve,
};
use serde_json::Value;

fn schema() -> Value {
    let path = format!(
        "{}/schema/resolved-chart.layout-1.schema.json",
        env!("CARGO_MANIFEST_DIR")
    );
    serde_json::from_str(&std::fs::read_to_string(path).expect("schema readable"))
        .expect("schema is JSON")
}

/// Each schema file under `schema/` is the file its `$id` names (the last
/// segment of the `$id` is the file's name), and `RESOLVED_CHART_SCHEMA` is the
/// text of the file of layout 1.
#[test]
fn every_schema_file_is_the_file_its_id_names() {
    let dir = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("schema");
    let mut names = Vec::new();
    for entry in std::fs::read_dir(&dir).expect("schema/ is read") {
        let path = entry.expect("an entry of schema/").path();
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .expect("a file name")
            .to_owned();
        if !name.ends_with(".json") {
            continue;
        }
        let text = std::fs::read_to_string(&path).expect("the schema is read");
        let schema: Value = serde_json::from_str(&text).expect("the schema is JSON");
        assert_eq!(
            schema["$id"],
            format!("https://github.com/GnomesOfZurich/scxml/schema/{name}"),
            "the $id of schema/{name} names that file"
        );
        names.push(name);
    }
    names.sort();
    assert_eq!(
        names,
        [
            "configuration.schema.json",
            "resolved-chart.layout-1.schema.json",
            "state-graph.layout-1.schema.json",
        ],
        "the schema files"
    );
    let layout_1 = std::fs::read_to_string(dir.join("resolved-chart.layout-1.schema.json"))
        .expect("the schema of layout 1 is read");
    assert_eq!(
        scxml::RESOLVED_CHART_SCHEMA,
        layout_1,
        "RESOLVED_CHART_SCHEMA is the text of the schema of layout 1"
    );
}

/// A chart that carries every action kind, so the schema's `oneOf` is exercised
/// beyond what the examples use.
fn every_action_chart() -> ResolvedChart {
    resolve(&every_action_statechart()).expect("resolves")
}

/// The chart of [`every_action_chart`] before it is resolved.
fn every_action_statechart() -> Statechart {
    let actions = vec![
        Action::raise("e"),
        Action::send_to("e", "#_parent"),
        Action::assign("x", "1"),
        Action::log(Some("l".into()), None),
        Action::cancel("id"),
        Action::script("s"),
        Action {
            kind: ActionKind::Custom {
                name: "c".into(),
                params: vec![("k".into(), "v".into())],
            },
        },
        Action {
            kind: ActionKind::Foreach {
                array: "xs".into(),
                item: "x".into(),
                index: None,
                actions: vec![Action::raise("inner")],
            },
        },
        Action {
            kind: ActionKind::If {
                cond: " g ".into(),
                actions: vec![Action::raise("then")],
                else_ifs: vec![ElseIf {
                    cond: "h".into(),
                    actions: vec![Action::raise("other")],
                }],
                else_actions: Some(Vec::new()),
            },
        },
    ];
    let mut a = State::atomic("a");
    // Every arm of a send, a cancel and an invocation.
    a.on_entry = vec![
        Action {
            kind: ActionKind::Send {
                message: SendMessage::Event {
                    event: ValueOrExpr::Expr("name".into()),
                    namelist: vec!["n".into()],
                    params: vec![Param {
                        name: "p".into(),
                        value: ParamValue::Location("l".into()),
                    }],
                },
                target: Some(ValueOrExpr::Expr("t".into())),
                send_type: Some(ValueOrExpr::Value("scxml".into())),
                id: Some(ValueOrExpr::Expr("ids.x".into())),
                delay: Some(ValueOrExpr::Expr("d".into())),
            },
        },
        Action {
            kind: ActionKind::Send {
                message: SendMessage::Content(Content::Inline("<x/>".into())),
                target: None,
                send_type: None,
                id: None,
                delay: None,
            },
        },
        Action {
            kind: ActionKind::Cancel {
                sendid: ValueOrExpr::Expr("ids.x".into()),
            },
        },
    ];
    a.invokes = vec![
        Invoke {
            id: Some(ValueOrExpr::Value("i".into())),
            invoke_type: Some(ValueOrExpr::Value("scxml".into())),
            source: Some(InvokeSource::Src(ValueOrExpr::Expr("where".into()))),
            autoforward: true,
            data: InvokeData::Params(vec![Param {
                name: "q".into(),
                value: ParamValue::Expr("1".into()),
            }]),
            finalize: vec![Action::raise("finalized")],
        },
        Invoke {
            source: Some(InvokeSource::Content(Content::Expr("doc".into()))),
            data: InvokeData::Namelist(vec!["m".into()]),
            ..Invoke::new()
        },
    ];
    let mut t = Transition::new("go", "b");
    t.actions = actions;
    t.delay = Some("PT5S".into());
    t.quorum = Some(2);
    a.transitions.push(t);
    Statechart::new(
        "a",
        vec![
            a,
            State::final_state("b"),
            // A compound state holds a child that is not a history state,
            // which resolve and the structural check of the reader ask.
            State::compound(
                "c",
                "h",
                vec![
                    State::history("h", scxml::HistoryKind::Deep),
                    State::atomic("c1"),
                ],
            ),
        ],
    )
}

fn errors(chart: &ResolvedChart) -> Vec<String> {
    json_schema::errors(&schema(), &chart.to_json().expect("exports"))
}

#[test]
fn every_example_conforms_to_the_schema() {
    for (name, chart) in examples::all_resolved() {
        assert!(!chart.states.is_empty(), "{name}: population is empty");
        assert_eq!(errors(&chart), Vec::<String>::new(), "{name}");
    }
}

#[test]
fn a_chart_with_every_action_kind_and_history_conforms() {
    let chart = every_action_chart();
    // The nine kinds on the transition, the three sends and cancels on entry,
    // and the finalize action of the first invocation.
    assert_eq!(chart.actions.len(), 13, "population: every action kind");
    assert_eq!(chart.invokes.len(), 2, "population: both invocations");
    assert_eq!(errors(&chart), Vec::<String>::new());
}

#[test]
fn the_validator_refuses_a_document_that_breaks_the_schema() {
    let root = schema();
    let good = examples::resolved("settlement").to_json().expect("exports");

    let mut extra = good.clone();
    extra["chart"]["surprise"] = Value::Bool(true);
    let mut missing = good.clone();
    missing["chart"]
        .as_object_mut()
        .expect("object")
        .remove("guards");
    let mut wrong_type = good.clone();
    wrong_type["chart"]["states"][0]["depth"] = Value::String("zero".into());
    let mut bad_enum = good;
    bad_enum["chart"]["transitions"][0]["transition_type"] = Value::String("sideways".into());

    for (label, doc) in [
        ("extra property", extra),
        ("missing property", missing),
        ("wrong type", wrong_type),
        ("bad enum", bad_enum),
    ] {
        assert!(
            !json_schema::errors(&root, &doc).is_empty(),
            "{label} was accepted"
        );
    }
}

#[test]
fn json_round_trips_to_an_equal_ir_and_fingerprint() {
    for chart in examples::all_resolved()
        .into_iter()
        .map(|(_, chart)| chart)
        .chain([every_action_chart()])
    {
        let text = chart.to_json_string().expect("exports");
        let back = ResolvedChart::from_json(&text).expect("reads back");
        assert_eq!(back, chart);
        assert_eq!(back.fingerprint(), chart.fingerprint());
    }
}

#[test]
fn a_compound_whose_only_child_is_a_history_state_is_refused() {
    // The fixture without `c1`: `c`'s initial names its history state, its
    // only child, so its default entry has no state to rest in, and resolve
    // writes no IR of it for the reader to refuse.
    let mut chart = every_action_statechart();
    let c = chart
        .states
        .iter_mut()
        .find(|s| s.id == "c")
        .expect("the fixture holds c");
    c.children.retain(|s| s.id != "c1");
    assert_eq!(
        resolve(&chart).map(|_| ()),
        Err(scxml::ScxmlError::CompoundNoInitial("c".into()))
    );
}

/// A stored chart whose state id holds XML white space is refused on read,
/// as `resolve` refuses the chart it would come from: no target and no
/// initial list can name such a state, since every reader splits both at
/// white space.
#[test]
fn a_stored_state_id_that_holds_white_space_is_refused_on_read() {
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "b"));
    let ir = resolve(&Statechart::new("a", vec![a, State::final_state("b")])).expect("resolves");
    for id in ["b c", "b\tc", " b", "b\n", "\r"] {
        let mut stored = ir.clone();
        stored.states[1].id = id.into();
        let refusal = scxml::IrError::WhiteSpaceInId {
            state: scxml::StateId::new(1),
        };
        assert_eq!(stored.check(), Err(refusal.clone()), "{id:?}: check");
        let text = stored.to_json_string().expect("exports");
        assert_eq!(
            ResolvedChart::from_json(&text),
            Err(scxml::ScxmlError::Ir(refusal)),
            "{id:?}: from_json"
        );
    }
}

#[test]
fn a_chart_built_in_code_with_an_empty_id_is_refused_before_any_ir() {
    // Previously: resolve built an IR of it, whose envelope the reader
    // refused as `IrError::EmptyId`. Every IR resolve returns reads back.
    let atomic = |id: &str, target: &str| {
        let mut s = State::atomic(id);
        s.transitions.push(Transition::new("go", target));
        s
    };
    let chart = Statechart::new(
        "a",
        vec![atomic("a", ""), atomic("", "f"), State::final_state("f")],
    );
    if let Ok(ir) = resolve(&chart) {
        let text = ir.to_json_string().expect("exports");
        assert_eq!(ResolvedChart::from_json(&text), Ok(ir));
    }
    assert_eq!(
        resolve(&chart).map(|_| ()),
        Err(scxml::ScxmlError::EmptyStateId { index: 1 })
    );
}

/// Run `f` on its own thread and wait at most 60 seconds for its answer,
/// with the time the call took. This guards that the call ends; it asserts
/// nothing about its cost.
fn within_a_minute<T: Send + 'static>(
    what: &str,
    f: impl FnOnce() -> T + Send + 'static,
) -> (T, std::time::Duration) {
    let (tx, rx) = std::sync::mpsc::channel();
    std::thread::spawn(move || {
        let start = std::time::Instant::now();
        let answer = f();
        let _ = tx.send((answer, start.elapsed()));
    });
    match rx.recv_timeout(std::time::Duration::from_secs(60)) {
        Ok(answer) => answer,
        Err(e) => panic!("{what}: no answer within 60 seconds ({e})"),
    }
}

#[test]
fn from_json_refuses_each_hostile_chart_by_name() {
    let rows = hostile_ir::hostile();
    let full = rows
        .iter()
        .filter(|row| row.tier == hostile_ir::Tier::Full)
        .count();
    assert!(full >= 20, "population: {full} rows of the full tier");
    assert_eq!(hostile_ir::full_base().check(), Ok(()));
    assert_eq!(hostile_ir::base().check(), Ok(()));
    assert_eq!(hostile_ir::substituted_base().check(), Ok(()));
    let mut longest = (std::time::Duration::ZERO, "");
    for row in rows {
        let what = row.what;
        let refusal = row.refusal.clone();
        let (answers, took) = within_a_minute(what, move || {
            let checked = row.chart.check();
            let text = row
                .chart
                .to_json_string()
                .expect("a hostile chart is written");
            (checked, ResolvedChart::from_json(&text))
        });
        assert_eq!(answers.0, Err(refusal.clone()), "{what}: check");
        if what == hostile_ir::NESTED_PAST_THE_BOUND {
            // The reader refuses the document's action nesting before the
            // check.
            assert_eq!(
                answers.1,
                Err(scxml::ScxmlError::LimitExceeded {
                    what: scxml::Limit::ActionNesting,
                    limit: scxml::MAX_ACTION_DEPTH,
                    actual: scxml::MAX_ACTION_DEPTH + 1,
                }),
                "{what}: from_json"
            );
        } else {
            assert_eq!(
                answers.1,
                Err(scxml::ScxmlError::Ir(refusal)),
                "{what}: from_json"
            );
        }
        if took > longest.0 {
            longest = (took, what);
        }
    }
    eprintln!("the longest row: {:?} ({})", longest.0, longest.1);
}

/// The golden document of layout 1.
fn layout_1_path() -> std::path::PathBuf {
    std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/golden/ir/layout-1.json")
}

#[test]
fn the_layout_1_golden_document_reads_back() {
    let ir = resolve(&examples::every_form()).expect("the chart of every form resolves");
    let current = ir.to_json_string().expect("exports");
    let bless = std::env::var_os("SCXML_BLESS").is_some();
    if let Err(e) = golden::compare(&layout_1_path(), &current, golden::Marker::Beside, bless) {
        panic!("{e}");
    }
    let text = std::fs::read_to_string(layout_1_path()).expect("the golden is read");
    let back = ResolvedChart::from_json(&text).expect("the golden reads");
    assert_eq!(back, ir);
    let schema: Value = serde_json::from_str(scxml::RESOLVED_CHART_SCHEMA).expect("JSON");
    let doc: Value = serde_json::from_str(&text).expect("JSON");
    assert_eq!(json_schema::errors(&schema, &doc), Vec::<String>::new());
}

/// The variants of each enum the IR's JSON writes as a string.
const VARIANTS: &[&[&str]] = &[
    &["atomic", "compound", "parallel", "final"],
    &["shallow", "deep"],
    &["external", "internal"],
    &["early", "late"],
    &["targetless", "root", "state", "through_history"],
    &["written", "parents_default"],
    &["stored", "parents_default", "substituted_child"],
    &["any"],
];

/// Every document that differs from `doc` in one leaf under `at`: a string
/// replaced by another (each other variant of its enum, for an enum's
/// variant), a number plus one, a boolean flipped, a null replaced by 0,
/// and each element of each array dropped. Each with its JSON pointer.
fn mutants(doc: &Value, at: &str, out: &mut Vec<(String, Value)>) {
    match doc {
        Value::String(text) => {
            // A name two enums share takes the other variants of both.
            let mut others: Vec<&str> = VARIANTS
                .iter()
                .filter(|g| g.contains(&text.as_str()))
                .flat_map(|g| g.iter().copied())
                .filter(|v| *v != text.as_str())
                .collect();
            others.sort_unstable();
            others.dedup();
            for other in others {
                out.push((at.to_owned(), Value::String(other.to_owned())));
            }
            out.push((at.to_owned(), Value::String(format!("{text}x"))));
        }
        Value::Number(n) => {
            let more = n
                .as_u64()
                .and_then(|v| v.checked_add(1))
                .map(Value::from)
                .unwrap_or(Value::from(0));
            out.push((at.to_owned(), more));
        }
        Value::Bool(b) => out.push((at.to_owned(), Value::Bool(!b))),
        Value::Null => out.push((at.to_owned(), Value::from(0))),
        Value::Array(items) => {
            for i in 0..items.len() {
                let mut fewer = items.clone();
                fewer.remove(i);
                out.push((format!("{at}/{i} dropped"), Value::Array(fewer)));
            }
            for (i, item) in items.iter().enumerate() {
                let mut inner = Vec::new();
                mutants(item, &format!("{at}/{i}"), &mut inner);
                for (pointer, value) in inner {
                    let mut edited = items.clone();
                    edited[i] = value;
                    out.push((pointer, Value::Array(edited)));
                }
            }
        }
        Value::Object(members) => {
            for (key, member) in members {
                let mut inner = Vec::new();
                mutants(member, &format!("{at}/{key}"), &mut inner);
                for (pointer, value) in inner {
                    let mut edited = members.clone();
                    edited.insert(key.clone(), value);
                    out.push((pointer, Value::Object(edited)));
                }
            }
        }
    }
}

#[test]
fn every_leaf_of_the_ir_json_is_covered() {
    use scxml::resolve::IrError;

    let ir = resolve(&examples::every_form()).expect("the chart of every form resolves");
    let doc = ir.to_json().expect("exports");
    let original = ir.fingerprint();

    // The envelope's own leaves are refused by name.
    let refused = |edit: &dyn Fn(&mut Value)| {
        let mut edited = doc.clone();
        edit(&mut edited);
        match ResolvedChart::from_json(&edited.to_string()) {
            Err(scxml::ScxmlError::Ir(e)) => e,
            other => panic!("an edited envelope: {other:?}"),
        }
    };
    assert!(matches!(
        refused(&|d| d["format"] = Value::from("scxml-irx")),
        IrError::UnknownFormat { .. }
    ));
    assert!(matches!(
        refused(&|d| d["layout"] = Value::from(2)),
        IrError::UnknownLayout { found: 2 }
    ));
    // Version 1, which ordered the transitions by source state, is refused
    // by name.
    assert!(matches!(
        refused(&|d| d["fingerprint_version"] = Value::from(1)),
        IrError::UnknownFingerprintVersion { found: 1 }
    ));
    assert!(matches!(
        refused(&|d| d["fingerprint_version"] = Value::from(3)),
        IrError::UnknownFingerprintVersion { found: 3 }
    ));
    let flipped = {
        let hex = original.to_hex();
        let first = if hex.starts_with('0') { "1" } else { "0" };
        format!("{first}{}", &hex[1..])
    };
    assert!(matches!(
        refused(&|d| d["fingerprint"] = Value::from(flipped.clone())),
        IrError::FingerprintMismatch { .. }
    ));

    // Every leaf of the chart.
    let mut changed = Vec::new();
    mutants(&doc["chart"], "/chart", &mut changed);
    assert!(changed.len() > 500, "population: {} mutants", changed.len());
    let mut read = 0usize;
    for (pointer, chart) in changed {
        let mut edited = doc.clone();
        edited["chart"] = chart;
        if let Ok(back) = ResolvedChart::from_json_unchecked(&edited.to_string()) {
            read += 1;
            assert_ne!(
                back.fingerprint(),
                original,
                "{pointer}: read with the fingerprint unchanged"
            );
        }
    }
    eprintln!("mutants read back: {read}");
    assert!(read > 0, "population: some mutants read");
}

/// The positions of the states of the JSON form `doc` whose history default
/// holds a `field` of one of `kinds`. It only reads `doc`, so a state
/// without a default keeps its `null`.
fn history_defaults(doc: &Value, field: &str, kinds: &[&str]) -> Vec<usize> {
    doc["chart"]["states"]
        .as_array()
        .expect("the states")
        .iter()
        .enumerate()
        .filter(|(_, s)| {
            s.get("history_default")
                .and_then(|d| d.get(field))
                .and_then(|f| f.get("kind"))
                .and_then(Value::as_str)
                .is_some_and(|kind| kinds.contains(&kind))
        })
        .map(|(i, _)| i)
        .collect()
}

/// Whether `from_json` and `from_json_unchecked` both refuse `doc` as JSON
/// that is not of the form.
fn both_readers_refuse(doc: &Value) -> bool {
    let text = doc.to_string();
    matches!(
        ResolvedChart::from_json(&text),
        Err(scxml::ScxmlError::Json(_))
    ) && matches!(
        ResolvedChart::from_json_unchecked(&text),
        Err(scxml::ScxmlError::Json(_))
    )
}

#[test]
fn a_member_beside_the_parents_default_is_refused() {
    let ir = resolve(&examples::every_form()).expect("the chart of every form resolves");
    let doc = ir.to_json().expect("exports");
    assert_eq!(ResolvedChart::from_json(&doc.to_string()), Ok(ir));
    let at = history_defaults(&doc, "targets", &["parents_default"]);
    assert!(!at.is_empty(), "population: a parent's default");
    // One default at a time, and nothing else of the document changed.
    for i in at {
        let mut edited = doc.clone();
        edited["chart"]["states"][i]["history_default"]["targets"]["targets"] =
            Value::Array(Vec::new());
        assert!(both_readers_refuse(&edited), "state {i}");
    }
}

#[test]
fn a_set_beside_a_referring_entry_is_refused() {
    let ir = resolve(&examples::every_form()).expect("the chart of every form resolves");
    let doc = ir.to_json().expect("exports");
    assert_eq!(ResolvedChart::from_json(&doc.to_string()), Ok(ir));
    for kind in ["parents_default", "substituted_child"] {
        let at = history_defaults(&doc, "entry", &[kind]);
        assert!(!at.is_empty(), "population: an entry {kind}");
        // serde reads a unit variant of the adjacently tagged entry from a
        // `set` that holds null, and from the pair of its tag and null; the
        // writer writes neither, so the readers refuse both.
        for i in at {
            let mut with_null = doc.clone();
            with_null["chart"]["states"][i]["history_default"]["entry"]["set"] = Value::Null;
            assert!(
                both_readers_refuse(&with_null),
                "{kind} at state {i}, null set"
            );
            let mut as_pair = doc.clone();
            as_pair["chart"]["states"][i]["history_default"]["entry"] =
                Value::Array(vec![Value::from(kind), Value::Null]);
            assert!(both_readers_refuse(&as_pair), "{kind} at state {i}, pair");
        }
    }
    // A stored entry written as the pair of its tag and its set lacks the
    // `set` member that a null set beside a referring entry adds, so the two
    // edits together hold as many `set` members as the writer writes; the
    // pair also lacks the `kind` member, which no entry can hold twice.
    let stored = history_defaults(&doc, "entry", &["stored"]);
    let referring = history_defaults(&doc, "entry", &["parents_default", "substituted_child"]);
    assert!(!stored.is_empty(), "population: a stored entry");
    for &s in &stored {
        for &r in &referring {
            let mut edited = doc.clone();
            let entry = &mut edited["chart"]["states"][s]["history_default"]["entry"];
            let set = entry["set"].take();
            *entry = Value::Array(vec![Value::from("stored"), set]);
            edited["chart"]["states"][r]["history_default"]["entry"]["set"] = Value::Null;
            assert!(
                both_readers_refuse(&edited),
                "stored at state {s} as a pair, null set at state {r}"
            );
        }
    }
}

#[test]
fn an_inline_guard_is_refused() {
    let ir = resolve(&examples::every_form()).expect("the chart of every form resolves");
    let mut doc = ir.to_json().expect("exports");
    doc["chart"]["transitions"][0]["guard"] = Value::from("ok");
    assert!(matches!(
        ResolvedChart::from_json(&doc.to_string()),
        Err(scxml::ScxmlError::Json(_))
    ));
    assert!(matches!(
        ResolvedChart::from_json_unchecked(&doc.to_string()),
        Err(scxml::ScxmlError::Json(_))
    ));
}

/// The chart whose entry action nests `<if>` `levels` levels deep through
/// its own actions.
fn nested_ifs(levels: usize) -> ResolvedChart {
    let mut action = Action::raise("deep");
    for _ in 0..levels {
        action = Action {
            kind: ActionKind::If {
                cond: "c".into(),
                actions: vec![action],
                else_ifs: Vec::new(),
                else_actions: None,
            },
        };
    }
    let mut a = State::atomic("a");
    a.on_entry.push(action);
    a.transitions.push(Transition::new("go", "b"));
    resolve(&Statechart::new("a", vec![a, State::final_state("b")])).expect("resolves")
}

#[test]
fn the_schema_validator_is_linear_in_the_nesting() {
    let root = schema();
    let visits = |levels: usize| {
        let doc = nested_ifs(levels).to_json().expect("exports");
        let (errors, visits) = json_schema::counted(&root, &doc);
        assert_eq!(errors, Vec::<String>::new(), "{levels} levels");
        visits
    };
    let (eight, sixteen, thirty_two) = (visits(8), visits(16), visits(32));
    eprintln!("schema visits: {eight} at 8 levels, {sixteen} at 16, {thirty_two} at 32");
    // Linear growth adds the same visits per level: the sixteen levels from
    // 16 to 32 take at most twice the visits of the eight from 8 to 16. Any
    // growth faster than linear in the nesting, a quadratic one with a small
    // factor too, takes more.
    let (first, second) = (
        sixteen.saturating_sub(eight),
        thirty_two.saturating_sub(sixteen),
    );
    assert!(first > 0, "{eight} then {sixteen}: the nesting is visited");
    assert!(
        second <= 2 * first,
        "{eight}, {sixteen}, {thirty_two}: {first} visits for 8 more levels, then {second} for 16 more"
    );
}
