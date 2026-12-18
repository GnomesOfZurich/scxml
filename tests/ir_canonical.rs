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
