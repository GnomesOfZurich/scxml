//! A `<state>`, `<parallel>`, `<final>` or `<history>` written without an
//! id: section 3.14 of the Recommendation makes the id optional and has the
//! processor generate a unique one at load. Both XML entries read such a
//! document, and the XML writer writes the generated id back.

use std::collections::HashSet;

use scxml::export::xml::to_xml;
use scxml::parse::sanitize::{InputLimits, parse_untrusted};
use scxml::{ScxmlError, State, StateId, Statechart, parse_xml, parse_xml_with, validate};

const NS: &str = "http://www.w3.org/2005/07/scxml";

fn untrusted(xml: &str) -> Result<Statechart, ScxmlError> {
    parse_untrusted(xml, &InputLimits::default())
}

fn doc(body: &str) -> String {
    format!(r#"<scxml xmlns="{NS}" version="1.0">{body}</scxml>"#)
}

/// Every state id of `chart`, in document order.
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

/// Section 3.14: the id of `<state>`, `<parallel>`, `<final>` and
/// `<history>` is optional, and the processor generates a unique one at
/// load. Both XML entries read such a document.
#[test]
fn a_state_without_an_id_is_read_with_a_generated_id() {
    let xml = doc(concat!(
        r#"<state><transition event="e" target="p"/></state>"#,
        r#"<parallel id="p"><state id="r1"><history/><final/></state>"#,
        r#"<state id="r2"><final id="r2f"/></state></parallel>"#,
    ));
    for chart in [parse_xml(&xml).unwrap(), untrusted(&xml).unwrap()] {
        let ids = state_ids(&chart);
        assert_eq!(ids.len(), 7, "{ids:?}");
        assert_eq!(ids[1], "p");
        assert_eq!(ids[2], "r1");
        assert_eq!(ids[5], "r2");
        assert_eq!(ids[6], "r2f");
        let generated = [&ids[0], &ids[3], &ids[4]];
        for id in generated {
            assert!(id.starts_with('_'), "{id}");
            assert!(
                id.chars().all(|c| c.is_ascii_alphanumeric() || c == '_'),
                "{id}"
            );
        }
        let distinct: HashSet<&String> = ids.iter().collect();
        assert_eq!(distinct.len(), ids.len(), "{ids:?}");
        assert_eq!(validate(&chart), Ok(()));
    }
}

/// A generated id is unique against every id the document writes and every
/// id it names in `initial`, `target` and `sendid`, so that no written
/// reference names a state that was given one.
#[test]
fn a_generated_id_is_none_the_document_writes() {
    let written = [
        "_state1", "_state2", "_state3", "_state4", "_state5", "_state6",
    ];
    let xml = doc(&format!(
        concat!(
            r#"<datamodel><data id="{0}"/></datamodel>"#,
            r#"<state id="{1}"><transition event="e" target="x"/></state>"#,
            r#"<state><transition event="f" target="{1}">"#,
            r#"<send event="s" id="{2}" delay="PT1S"/><cancel sendid="{3}"/></transition>"#,
            r#"<invoke id="{4}" type="t"/></state>"#,
            r#"<state id="x"><initial><transition target="{5}"/></initial>"#,
            r#"<state id="{5}"><transition event="g" target="y"/></state><state/></state>"#,
            r#"<final id="y"/>"#,
        ),
        written[0], written[1], written[2], written[3], written[4], written[5],
    ));
    let chart = parse_xml(&xml).unwrap();
    let ids = state_ids(&chart);
    let generated = [&ids[1], &ids[4]];
    for id in generated {
        assert!(!written.contains(&id.as_str()), "{id} in {written:?}");
        assert!(!["x", "y"].contains(&id.as_str()), "{id}");
    }
    assert_ne!(generated[0], generated[1]);
    // The same document gives the same ids.
    assert_eq!(state_ids(&parse_xml(&xml).unwrap()), ids);
}

/// `to_xml` writes the generated id, and the document it writes reads back
/// equal. The span table finds the state by its generated id.
#[test]
fn a_generated_id_is_written_back_and_found_in_the_span_table() {
    let xml = doc(r#"<state><transition event="e" target="b"/></state><final id="b"/>"#);
    let parsed = parse_xml_with(&xml, &scxml::XmlOptions::default()).unwrap();
    let id = parsed.chart.states[0].id.to_string();
    assert_eq!(parsed.spans.state_id(&id), Some(StateId::new(0)));
    assert_eq!(parsed.spans.state_id(""), None);
    let written = to_xml(&parsed.chart).unwrap();
    assert!(written.contains(&format!(r#"id="{id}""#)), "{written}");
    assert_eq!(parse_xml(&written).unwrap(), parsed.chart);
}

/// The code generator names a state by the ASCII letters and digits of its
/// id, with their case changed, so a generated id passes over every written
/// id whose letters and digits, read without case, are its own. A document
/// that writes such an id beside a state without one generates a module,
/// the entry constants of both states included.
#[cfg(feature = "codegen")]
#[test]
fn a_generated_id_takes_no_rust_name_of_a_written_id() {
    use scxml::codegen::{CodegenOptions, generate};
    for written in [
        "state1", "State1", "STATE1", "state_1", "state-1", "s-tate1", "sTATE1",
    ] {
        let xml = doc(&format!(
            concat!(
                r#"<state id="{0}"><onentry><raise event="r"/></onentry>"#,
                r#"<transition event="e" target="f"/></state>"#,
                r#"<state><onentry><raise event="r"/></onentry>"#,
                r#"<transition event="e" target="f"/></state><final id="f"/>"#,
            ),
            written
        ));
        let chart = parse_xml(&xml).unwrap();
        let ir = scxml::resolve(&chart).unwrap();
        let generated = generate(&ir, &CodegenOptions::default());
        assert!(generated.is_ok(), "{written}: {:?}", generated.err());
    }
}

/// The id of `<data>` stays required (Type ID, Required true).
#[test]
fn a_data_item_without_an_id_is_still_refused() {
    let xml = doc(r#"<datamodel><data expr="1"/></datamodel><final id="a"/>"#);
    assert_eq!(
        parse_xml(&xml),
        Err(ScxmlError::MissingAttribute {
            element: "data",
            attribute: "id",
        })
    );
}
