//! The same chart, parsed twice or from a reformatted document with the same
//! semantics, lowers to equal IR. The rule is in the `resolve` module docs.

#[path = "common/examples.rs"]
pub mod examples;

use scxml::{ResolvedChart, parse_xml, resolve};

fn lower(xml: &str) -> ResolvedChart {
    resolve(&parse_xml(xml).expect("document parses")).expect("document resolves")
}

/// Rewrite every start or empty tag with its attributes in reverse order, the
/// tokens of every `target` and `event` attribute in reverse order and spaced
/// by other XML white space (a tab, a line feed, several spaces), and all
/// whitespace between tags collapsed. Comments and the XML declaration are
/// dropped.
fn reformat(xml: &str) -> String {
    let mut out = String::new();
    let mut rest = xml;
    while let Some(open) = rest.find('<') {
        let after = &rest[open..];
        if after.starts_with("<!--") {
            let end = after.find("-->").expect("comment closes") + 3;
            rest = &after[end..];
            continue;
        }
        let end = after.find('>').expect("tag closes");
        let tag = &after[..=end];
        rest = &after[end + 1..];
        if tag.starts_with("<?") || tag.starts_with("</") {
            if !tag.starts_with("<?") {
                out.push_str(tag);
            }
            continue;
        }
        let inner = tag[1..tag.len() - 1].trim_end_matches('/').trim();
        let selfclose = tag.ends_with("/>");
        let (name, attrs) = inner.split_once(char::is_whitespace).unwrap_or((inner, ""));
        let mut pairs: Vec<(String, String)> = Vec::new();
        let mut a = attrs.trim();
        while let Some(eq) = a.find('=') {
            let key = a[..eq].trim().to_string();
            let quote_start = a[eq..].find('"').expect("quoted value") + eq + 1;
            let quote_end = a[quote_start..].find('"').expect("closing quote") + quote_start;
            let mut value = a[quote_start..quote_end].to_string();
            if key == "target" || key == "event" {
                let mut toks: Vec<&str> = value.split_whitespace().collect();
                toks.reverse();
                value = toks.join("\t\n  ");
            }
            pairs.push((key, value));
            a = a[quote_end + 1..].trim();
        }
        pairs.reverse();
        out.push('<');
        out.push_str(name);
        for (k, v) in pairs {
            out.push_str(&format!("\n\t{k}=\"{v}\""));
        }
        out.push_str(if selfclose { "\n/>" } else { "\n>" });
    }
    out
}

#[test]
fn parsing_twice_lowers_to_equal_ir() {
    for name in examples::names() {
        let xml = examples::text(&name);
        assert_eq!(lower(&xml), lower(&xml), "{name}");
    }
}

#[test]
fn reformatted_document_lowers_to_equal_ir() {
    for name in examples::names() {
        let xml = examples::text(&name);
        let variant = reformat(&xml);
        assert_ne!(xml, variant, "{name}: the variant must differ in bytes");
        assert_eq!(lower(&xml), lower(&variant), "{name}");
    }
}

#[test]
fn reordered_and_repeated_targets_lower_to_the_same_order() {
    let a = lower(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
             <state id="s"><transition event="go" target="r1b r2b"/></state>
             <parallel id="p">
               <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
               <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
             </parallel>
           </scxml>"#,
    );
    let b = lower(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
             <state id="s"><transition target="r2b  r1b r2b" event="go"/></state>
             <parallel id="p">
               <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
               <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
             </parallel>
           </scxml>"#,
    );
    assert_eq!(a, b);
    let targets: Vec<&str> = a.transitions[0]
        .targets
        .iter()
        .map(|t| a.states[t.index()].id.as_str())
        .collect();
    assert_eq!(targets, ["r1b", "r2b"]);
}

#[test]
fn reformatted_event_lists_lower_to_equal_ir() {
    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
        <state id="s">
          <transition event="b a.c a" target="t"/>
          <transition event="error.* *" target="t"/>
          <transition event="x.y x.z x." target="s"/>
        </state>
        <final id="t"/>
      </scxml>"#;
    let variant = reformat(xml);
    assert!(
        variant.contains("event=\"a\t\n  a.c\t\n  b\""),
        "the variant reorders and respaces the tokens: {variant}"
    );
    let (a, b) = (lower(xml), lower(&variant));
    assert_eq!(a, b);
    assert_eq!(a.fingerprint(), b.fingerprint());
}

/// A chart entered at `chart_initial` in the two regions of `par`, and a
/// compound state `c` entered at `inner_initial` in the two regions of `q`,
/// each an `initial` attribute of two ids in the order written.
fn two_initial_targets(chart_initial: &str, inner_initial: &str) -> ResolvedChart {
    lower(&format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{chart_initial}">
             <parallel id="par">
               <state id="r1"><state id="a"><transition event="go" target="c"/></state><state id="a2"/></state>
               <state id="r2"><state id="b"/><state id="b2"/></state>
             </parallel>
             <state id="c" initial="{inner_initial}">
               <parallel id="q">
                 <state id="q1"><state id="x"/><state id="x2"/></state>
                 <state id="q2"><state id="y"/><state id="y2"/></state>
               </parallel>
             </state>
           </scxml>"#
    ))
}

#[test]
fn reordered_initial_tokens_lower_to_equal_ir() {
    let written = two_initial_targets("b a", "y x");
    let sorted = two_initial_targets("a b", "x y");
    assert_eq!(written, sorted);
    assert_eq!(written.fingerprint(), sorted.fingerprint());
    let names = |ids: &[scxml::StateId]| -> Vec<String> {
        ids.iter()
            .map(|s| written.states[s.index()].id.to_string())
            .collect()
    };
    assert_eq!(names(&written.initial), ["a", "b"]);
    let c = written
        .states
        .iter()
        .find(|s| s.id == "c")
        .expect("the chart holds c");
    assert_eq!(names(&c.initial), ["x", "y"]);
}

/// A parallel state `P` with its transition written at `place` among its
/// regions `a` and `b`: 0 before `a`, 1 between them, 2 after `b`. `a1`, in
/// `a`, and `b1`, in `b`, each hold a transition of their own.
fn placed(place: usize) -> String {
    let own = r#"<transition event="go"/>"#;
    let at = |k: usize| if k == place { own } else { "" };
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="P">
             <parallel id="P">
               {}
               <state id="a"><state id="a1"><transition event="a"/></state></state>
               {}
               <state id="b"><state id="b1"><transition event="b"/></state></state>
               {}
             </parallel>
           </scxml>"#,
        at(0),
        at(1),
        at(2)
    )
}

/// The ids of the sources of the rows, in table order.
fn row_sources(ir: &ResolvedChart) -> Vec<&str> {
    ir.transitions
        .iter()
        .map(|t| ir.states[t.source.index()].id.as_str())
        .collect()
}

#[test]
fn the_rows_follow_the_document_order_of_the_transitions() {
    // Section 3.13 runs the content of a microstep's transitions in document
    // order, so the table keeps each transition's place among its state's
    // children, and the fingerprint with it.
    let orders = [["P", "a1", "b1"], ["a1", "P", "b1"], ["a1", "b1", "P"]];
    let mut fingerprints = Vec::new();
    for (place, order) in orders.iter().enumerate() {
        let chart = parse_xml(&placed(place)).expect("document parses");
        let p = &chart.states[0];
        assert_eq!(
            p.transitions[0].children_before, place as u32,
            "place {place}"
        );
        let ir = resolve(&chart).expect("document resolves");
        assert_eq!(row_sources(&ir), order, "place {place}");
        assert_eq!(ir.check(), Ok(()), "place {place}");
        fingerprints.push(ir.fingerprint());
    }
    fingerprints.sort();
    fingerprints.dedup();
    assert_eq!(
        fingerprints.len(),
        3,
        "each place has a fingerprint of its own"
    );
}

#[test]
fn a_transition_placed_before_the_one_written_before_it_stands_after_that_one() {
    // A chart built in code may hold any count: a transition stands no
    // earlier than the one written before it, and a count past the children
    // stands after the last.
    let mut chart = parse_xml(&placed(0)).expect("document parses");
    let p = &mut chart.states[0];
    p.transitions[0].children_before = 9;
    p.transitions
        .push(scxml::Transition::new("stop", "P").with_children_before(1));
    let ir = resolve(&chart).expect("the chart resolves");
    assert_eq!(row_sources(&ir), ["a1", "b1", "P", "P"]);
    assert_eq!(ir.check(), Ok(()));
}

#[cfg(feature = "export")]
#[test]
fn the_xml_writer_writes_each_transition_at_its_place() {
    use scxml::export::xml::to_xml;
    for place in 0..3 {
        let chart = parse_xml(&placed(place)).expect("document parses");
        let written = to_xml(&chart).expect("the chart is written");
        assert_eq!(
            parse_xml(&written).expect("it reads back"),
            chart,
            "place {place}"
        );
    }
    // A place past the children is written after the last child and reads
    // back as that place.
    let mut chart = parse_xml(&placed(0)).expect("document parses");
    chart.states[0].transitions[0].children_before = 7;
    let back = parse_xml(&to_xml(&chart).expect("written")).expect("it reads back");
    assert_eq!(back.states[0].transitions[0].children_before, 2);
    assert_eq!(
        resolve(&back).expect("resolves"),
        resolve(&chart).expect("resolves")
    );
}

#[test]
fn the_span_table_numbers_the_rows_as_the_ir_does() {
    use scxml::parse::xml::{XmlOptions, parse_xml_with};
    let text = placed(1);
    let parsed = parse_xml_with(&text, &XmlOptions::default()).expect("document parses");
    let ir = resolve(&parsed.chart).expect("document resolves");
    for (row, t) in ir.transitions.iter().enumerate() {
        let id = scxml::TransitionId::new(row as u32);
        let span = parsed.spans.transition(id).expect("the row has a span");
        let event = match &t.descriptors[..] {
            [scxml::resolve::EventDescriptor::Prefix(name)] => name.to_string(),
            other => panic!("{other:?}"),
        };
        assert!(
            text[span.offset..].starts_with(&format!(r#"<transition event="{event}""#)),
            "row {row}"
        );
        let (state, index) = ir.transition_origin(id).expect("the row has an origin");
        assert_eq!(
            parsed.spans.transition_of(state, index),
            Some(id),
            "row {row}"
        );
    }
}
