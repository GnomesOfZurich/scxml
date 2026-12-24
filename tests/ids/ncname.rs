//! Ids and the ids that name them, as the Recommendation types them: an id
//! or an id reference that is not an XML name without a colon (an NCName,
//! the form of `xsd:ID` and `xsd:IDREF`) is refused by the XML reader, by
//! `validate` and by the XML writer. The JSON readers and the XState
//! readers keep an id that is not one, the untrusted ones within their
//! ASCII rule for identifiers, and `resolve` refuses only an id that holds
//! XML white space.

use scxml::export::xml::to_xml;
use scxml::parse::sanitize::{InputLimits, parse_untrusted};
use scxml::{
    Action, ActionKind, DataItem, Field, Invoke, ScxmlError, State, Statechart, TextFault,
    Transition, ValueOrExpr, parse_xml, resolve, validate,
};

const NS: &str = "http://www.w3.org/2005/07/scxml";

fn untrusted(xml: &str) -> Result<Statechart, ScxmlError> {
    parse_untrusted(xml, &InputLimits::default())
}

fn doc(body: &str) -> String {
    format!(r#"<scxml xmlns="{NS}" version="1.0">{body}</scxml>"#)
}

/// Every state id of `chart`, in document order.
#[cfg(feature = "json")]
fn state_ids(chart: &Statechart) -> Vec<String> {
    let mut ids = Vec::new();
    let mut stack: Vec<std::slice::Iter<'_, State>> = vec![chart.states.iter()];
    while let Some(top) = stack.last_mut() {
        match top.next() {
            Some(state) => {
                ids.push(state.id.to_string());
                stack.push(state.children.iter());
            }
            None => {
                stack.pop();
            }
        }
    }
    ids
}

/// The refusal of `id` in the field `context`, held by `state`.
fn not_ncname(
    context: Field,
    state: Option<&str>,
    transition: Option<usize>,
    id: &str,
    character: char,
) -> ScxmlError {
    ScxmlError::UnsafeIdentifier {
        context,
        state: state.map(str::to_string),
        transition,
        id: id.to_string(),
        fault: TextFault::Character(character),
    }
}

// ── Ids and id references that are not NCNames ─────────────────────────

/// An id that starts with a digit is not an XML name: the XML reader and
/// the untrusted XML reader refuse it, naming the id and its first
/// character that breaks the rule.
#[test]
fn the_xml_readers_refuse_a_state_id_that_is_not_an_ncname() {
    for (id, bad) in [
        ("2", '2'),
        ("-a", '-'),
        (".a", '.'),
        ("a:b", ':'),
        ("a@b", '@'),
    ] {
        let xml = doc(&format!(
            r#"<state id="a0"><transition event="e" target="{id}"/></state><final id="{id}"/>"#
        ));
        let expected = not_ncname(Field::TransitionTarget, Some("a0"), Some(0), id, bad);
        assert_eq!(parse_xml(&xml), Err(expected.clone()), "{id}");
        assert_eq!(untrusted(&xml), Err(expected), "{id}");
        let xml = doc(&format!(r#"<final id="{id}"/>"#));
        let expected = not_ncname(Field::StateId, Some(id), None, id, bad);
        assert_eq!(parse_xml(&xml), Err(expected.clone()), "{id}");
        assert_eq!(untrusted(&xml), Err(expected), "{id}");
    }
}

/// The XML reader checks each id it reads, and each token of `initial`,
/// `target` and `sendid`.
#[test]
fn the_xml_reader_refuses_every_id_and_id_reference_that_is_not_an_ncname() {
    let cases: [(&str, ScxmlError); 7] = [
        (
            r#"<datamodel><data id="9"/></datamodel><final id="a"/>"#,
            not_ncname(Field::DataId, None, None, "9", '9'),
        ),
        (
            r#"<state id="p" initial="a 1x"><state id="a"/></state>"#,
            not_ncname(Field::StateInitial, Some("p"), None, "1x", '1'),
        ),
        (
            r#"<state id="p"><initial><transition target="1x"/></initial><state id="a"/></state>"#,
            not_ncname(Field::StateInitial, Some("p"), None, "1x", '1'),
        ),
        (
            r#"<state id="p"><history id="h"><transition target="1x"/></history><state id="a"/></state>"#,
            not_ncname(Field::TransitionTarget, Some("h"), Some(0), "1x", '1'),
        ),
        (
            r#"<state id="a"><onentry><send event="e" id="1x"/></onentry></state>"#,
            not_ncname(Field::SendId, Some("a"), None, "1x", '1'),
        ),
        (
            r#"<state id="a"><onentry><cancel sendid="1x"/></onentry></state>"#,
            not_ncname(Field::CancelSendId, Some("a"), None, "1x", '1'),
        ),
        (
            r#"<state id="a"><invoke id="1x" type="t"/></state>"#,
            not_ncname(Field::InvokeId, Some("a"), None, "1x", '1'),
        ),
    ];
    for (body, expected) in cases {
        assert_eq!(parse_xml(&doc(body)), Err(expected), "{body}");
    }
    let xml = format!(r#"<scxml xmlns="{NS}" version="1.0" initial="1x"><final id="a"/></scxml>"#);
    assert_eq!(
        parse_xml(&xml),
        Err(not_ncname(Field::ChartInitial, None, None, "1x", '1'))
    );
}

/// `validate` refuses an id that is not an NCName in a chart built in code,
/// which `parse_json` and `resolve` keep.
#[test]
fn validate_refuses_an_id_that_is_not_an_ncname() {
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("e", "2"));
    let chart = Statechart::new("a", vec![a, State::final_state("2")]);
    assert_eq!(
        validate(&chart),
        Err(not_ncname(Field::StateId, Some("2"), None, "2", '2'))
    );
    assert!(resolve(&chart).is_ok());

    let mut b = State::atomic("b");
    b.transitions.push(Transition::new("e", "f"));
    b.datamodel.items.push(DataItem::with_expr("9d", "1"));
    let chart = Statechart::new("b", vec![b.clone(), State::final_state("f")]);
    assert_eq!(
        validate(&chart),
        Err(not_ncname(Field::DataId, Some("b"), None, "9d", '9'))
    );

    let mut c = b;
    c.datamodel.items.clear();
    c.on_entry.push(Action {
        kind: ActionKind::Cancel {
            sendid: ValueOrExpr::Value("1s".into()),
        },
    });
    let chart = Statechart::new("b", vec![c.clone(), State::final_state("f")]);
    assert_eq!(
        validate(&chart),
        Err(not_ncname(Field::CancelSendId, Some("b"), None, "1s", '1'))
    );

    let mut d = c;
    d.on_entry.clear();
    d.invokes.push(Invoke {
        id: Some(ValueOrExpr::Value("1i".into())),
        ..Invoke::default()
    });
    let chart = Statechart::new("b", vec![d, State::final_state("f")]);
    assert_eq!(
        validate(&chart),
        Err(not_ncname(Field::InvokeId, Some("b"), None, "1i", '1'))
    );
}

/// `to_xml` refuses what the XML reader refuses: an id or an id reference
/// that is not an NCName would write a document the reader refuses.
#[test]
fn to_xml_refuses_an_id_that_is_not_an_ncname() {
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("e", "2"));
    let chart = Statechart::new("a", vec![a, State::final_state("2")]);
    let refused = to_xml(&chart);
    assert!(
        matches!(
            &refused,
            Err(ScxmlError::UnsafeIdentifier {
                id,
                fault: TextFault::Character('2'),
                ..
            }) if id == "2"
        ),
        "{refused:?}"
    );

    let mut b = State::atomic("b");
    b.on_entry.push(Action {
        kind: ActionKind::Cancel {
            sendid: ValueOrExpr::Value("x y".into()),
        },
    });
    let chart = Statechart::new("b", vec![b]);
    assert_eq!(
        to_xml(&chart),
        Err(not_ncname(Field::CancelSendId, Some("b"), None, "x y", ' '))
    );
}

/// `resolve`, and with it the interpreter and the code generator, refuses
/// an id that holds XML white space, which no `target` or `initial` can
/// name: the readers split both at white space.
#[test]
fn resolve_refuses_a_state_id_that_holds_white_space() {
    for (id, space) in [("a b", ' '), ("a\tb", '\t'), ("a\nb", '\n'), ("a\rb", '\r')] {
        let chart = Statechart::new(id, vec![State::final_state(id)]);
        assert_eq!(
            resolve(&chart).map(|_| ()),
            Err(not_ncname(Field::StateId, Some(id), None, id, space)),
            "{id:?}"
        );
    }
}

// ── No NCName is refused ───────────────────────────────────────────────

/// The first and the last character of each range of NameStartChar and
/// NameChar (XML 1.0, productions [4] and [4a]), but the colon, written
/// here from the productions, apart from the crate's own copy.
const NAME_START: [(char, char); 15] = [
    ('A', 'Z'),
    ('_', '_'),
    ('a', 'z'),
    ('\u{C0}', '\u{D6}'),
    ('\u{D8}', '\u{F6}'),
    ('\u{F8}', '\u{2FF}'),
    ('\u{370}', '\u{37D}'),
    ('\u{37F}', '\u{1FFF}'),
    ('\u{200C}', '\u{200D}'),
    ('\u{2070}', '\u{218F}'),
    ('\u{2C00}', '\u{2FEF}'),
    ('\u{3001}', '\u{D7FF}'),
    ('\u{F900}', '\u{FDCF}'),
    ('\u{FDF0}', '\u{FFFD}'),
    ('\u{10000}', '\u{EFFFF}'),
];

const NAME_ONLY: [(char, char); 6] = [
    ('-', '-'),
    ('.', '.'),
    ('0', '9'),
    ('\u{B7}', '\u{B7}'),
    ('\u{300}', '\u{36F}'),
    ('\u{203F}', '\u{2040}'),
];

/// Ids that are NCNames, from every bound of every range, and the ones the
/// Recommendation's types allow that an ASCII rule would refuse.
fn ncnames() -> Vec<String> {
    let mut ids: Vec<String> = ["é", "状態", "a·b", "a‿b", "e\u{301}", "Zustand_ä", "a-1.b"]
        .into_iter()
        .map(String::from)
        .collect();
    for (first, last) in NAME_START {
        for c in [first, last] {
            ids.push(format!("{c}"));
            ids.push(format!("{c}x"));
            ids.push(format!("x{c}"));
        }
    }
    for (first, last) in NAME_ONLY {
        for c in [first, last] {
            ids.push(format!("x{c}"));
            ids.push(format!("_{c}y"));
        }
    }
    ids
}

/// Every NCName reads through `parse_xml` as a state id, a target, an
/// initial id, a data id, a send id, a cancel's send id and an invoke id;
/// `validate` accepts the chart, and `to_xml` writes what reads back equal.
#[test]
fn no_ncname_is_refused_by_the_xml_reader_validate_or_to_xml() {
    for id in ncnames() {
        let xml = doc(&format!(
            concat!(
                r#"<datamodel><data id="d{0}"/></datamodel>"#,
                r#"<state id="p" initial="{0}"><state id="{0}">"#,
                r#"<onentry><send event="s" id="s{0}" delay="PT1S"/><cancel sendid="s{0}"/></onentry>"#,
                r#"<transition event="e" target="f{0}"/><invoke id="i{0}" type="t"/></state></state>"#,
                r#"<final id="f{0}"/>"#,
            ),
            id
        ));
        let chart = parse_xml(&xml).unwrap_or_else(|e| panic!("{id:?}: {e}"));
        assert_eq!(chart.states[0].children[0].id, id.as_str());
        assert_eq!(validate(&chart), Ok(()), "{id:?}");
        let written = to_xml(&chart).unwrap_or_else(|e| panic!("{id:?}: {e}"));
        assert_eq!(parse_xml(&written).unwrap(), chart, "{id:?}");
    }
}

/// The characters each production excludes next to its ranges, so that the
/// reference above is not looser than the rule.
#[test]
fn a_character_next_to_the_ranges_is_refused() {
    for (id, bad) in [
        ("\u{D7}", '\u{D7}'),
        ("\u{F7}", '\u{F7}'),
        ("\u{37E}", '\u{37E}'),
        ("\u{2000}", '\u{2000}'),
        ("x\u{D7}", '\u{D7}'),
        ("x\u{2041}", '\u{2041}'),
        ("\u{B7}", '\u{B7}'),
        ("\u{300}", '\u{300}'),
        ("0", '0'),
    ] {
        let xml = doc(&format!(r#"<final id="{id}"/>"#));
        assert_eq!(
            parse_xml(&xml),
            Err(not_ncname(Field::StateId, Some(id), None, id, bad)),
            "{id:?}"
        );
    }
}

/// The untrusted readers keep their ASCII rule for identifiers: they refuse
/// an NCName such as `é` (a departure the README lists).
#[test]
fn the_untrusted_reader_refuses_a_non_ascii_ncname() {
    let xml = doc(r#"<final id="é"/>"#);
    assert!(parse_xml(&xml).is_ok());
    assert!(
        matches!(
            untrusted(&xml),
            Err(ScxmlError::UnsafeIdentifier {
                context: Field::StateId,
                fault: TextFault::Character('é'),
                ..
            })
        ),
        "{:?}",
        untrusted(&xml)
    );
}

// ── The JSON path keeps its keys ───────────────────────────────────────

/// The ids `-0`, `11`, `5.` and `2` of the stored cases of the Lean oracle
/// read through `parse_json` and resolve.
#[cfg(feature = "json")]
#[test]
fn json_ids_that_are_not_ncnames_still_read_and_resolve() {
    let dir =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/lean_oracle/regressions");
    for (file, ids) in [
        ("93a86e3fde2279b5.json", &["-0", "11", "5."][..]),
        ("575f46c501e52471.json", &["2"][..]),
    ] {
        let text = std::fs::read_to_string(dir.join(file)).unwrap();
        let case: serde_json::Value = serde_json::from_str(&text).unwrap();
        let chart = scxml::parse_json(&case["statechart"].to_string()).unwrap();
        let all = state_ids(&chart);
        for id in ids {
            assert!(all.iter().any(|s| s == id), "{file}: {id} in {all:?}");
        }
        assert!(resolve(&chart).is_ok(), "{file}");
    }
}

/// The untrusted JSON entry keeps an id that is not an NCName, as
/// `parse_json` does, when every character of it is in the ASCII
/// identifier set. `sanitize::check`, which holds a chart from any source
/// to the rules of `validate`, refuses it.
#[cfg(feature = "json")]
#[test]
fn the_untrusted_json_entry_keeps_an_id_that_is_not_an_ncname() {
    let json = r#"{"initial": ["2"], "states": [
  {"id": "2", "kind": "atomic", "transitions": [{"event": "go", "targets": ["-0"]}]},
  {"id": "-0", "kind": "atomic", "transitions": [{"event": "go", "targets": ["a:b"]}]},
  {"id": "a:b", "kind": "atomic", "transitions": [{"event": "go", "targets": ["5."]}]},
  {"id": "5.", "kind": "final"}]}"#;
    let limits = InputLimits::default();
    let chart = scxml::parse::sanitize::parse_json_untrusted(json, &limits)
        .unwrap_or_else(|e| panic!("{e:?}"));
    assert_eq!(state_ids(&chart), ["2", "-0", "a:b", "5."]);
    assert_eq!(scxml::parse_json(json).as_ref(), Ok(&chart));
    assert_eq!(
        scxml::parse::sanitize::check(&chart, &limits),
        Err(not_ncname(Field::StateId, Some("2"), None, "2", '2'))
    );
}

/// The strict XState entry keeps a state key that is not an NCName, as the
/// lenient one does: a key is a JavaScript property name. `validate`
/// refuses the chart, as it refuses any such id.
#[cfg(feature = "xstate")]
#[test]
fn the_strict_xstate_entry_keeps_a_key_that_is_not_an_ncname() {
    let json =
        r#"{"id":"m","initial":"2","states":{"2":{"on":{"go":"10"}},"10":{"type":"final"}}}"#;
    let chart = scxml::xstate::parse_xstate_untrusted(json, &InputLimits::default())
        .unwrap_or_else(|e| panic!("{e:?}"));
    let ids: Vec<&str> = chart.states.iter().map(|s| s.id.as_str()).collect();
    assert_eq!(ids, ["2", "10"]);
    assert_eq!(
        validate(&chart),
        Err(not_ncname(Field::StateId, Some("2"), None, "2", '2'))
    );
}

/// The untrusted JSON and XState readers keep a data id that is no NCName,
/// as they keep a state id, and `validate` refuses it as nothing else.
#[cfg(all(feature = "json", feature = "xstate"))]
#[test]
fn the_untrusted_json_and_xstate_readers_keep_a_data_id_that_is_not_an_ncname() {
    let limits = InputLimits::default();
    let json = r#"{"initial": ["a"], "states": [{"id": "a", "kind": "final"}],
        "datamodel": {"items": [{"id": ":count"}]}}"#;
    let xstate =
        r#"{"initial": "a", "context": {":count": null}, "states": {"a": {"type": "final"}}}"#;
    for read in [
        scxml::parse::sanitize::parse_json_untrusted(json, &limits),
        scxml::xstate::parse_xstate_untrusted(xstate, &limits),
    ] {
        let chart = read.expect("the reader keeps the id");
        assert_eq!(chart.datamodel.items[0].id, ":count");
        assert_eq!(
            scxml::validate_all(&chart),
            [not_ncname(Field::DataId, None, None, ":count", ':')]
        );
    }
}
