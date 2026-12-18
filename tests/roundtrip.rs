#[cfg(feature = "json")]
use scxml::export::json;
use scxml::export::{dot, xml};
use scxml::flatten::flatten;
use scxml::model::statechart::Extension;
use scxml::{parse_xml, validate};

const NPA_WORKFLOW: &str = r##"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0"
       name="npa-approval" initial="draft">

    <datamodel>
        <data id="product_type"/>
        <data id="variant_id"/>
    </datamodel>

    <state id="draft">
        <onentry>
            <raise event="lifecycle.entered_draft"/>
        </onentry>
        <transition event="submit" target="quant_review" cond="has_required_documents"/>
    </state>

    <state id="quant_review">
        <transition event="approve" target="legal_review" cond="quant_approved"/>
        <transition event="reject" target="draft"/>
    </state>

    <state id="legal_review">
        <transition event="approve" target="risk_review" cond="legal_approved"/>
        <transition event="reject" target="draft"/>
    </state>

    <state id="risk_review">
        <transition event="approve" target="final_approval" cond="risk_approved"/>
        <transition event="reject" target="draft"/>
    </state>

    <state id="final_approval">
        <transition event="approve" target="approved" cond="committee_approved"/>
        <transition event="reject" target="draft"/>
    </state>

    <state id="approved">
        <transition event="issue" target="issued"/>
    </state>

    <final id="issued"/>
</scxml>
"##;

#[test]
fn parse_validate_npa_workflow() {
    let chart = parse_xml(NPA_WORKFLOW).unwrap();
    validate(&chart).unwrap();

    assert_eq!(chart.name.as_deref(), Some("npa-approval"));
    assert_eq!(chart.initial, ["draft"]);
    assert_eq!(chart.states.len(), 7);
    assert_eq!(chart.datamodel.items.len(), 2);

    // Check guard on first transition.
    let draft = &chart.states[0];
    assert_eq!(
        draft.transitions[0].guard.as_deref(),
        Some("has_required_documents")
    );
    assert_eq!(draft.on_entry.len(), 1);
}

#[test]
fn xml_roundtrip() {
    let chart = parse_xml(NPA_WORKFLOW).unwrap();
    let xml_out = xml::to_xml(&chart).unwrap();

    // Re-parse the exported XML.
    let chart2 = parse_xml(&xml_out).unwrap();
    validate(&chart2).unwrap();

    // Verify structural equivalence.
    assert_eq!(chart.initial, chart2.initial);
    assert_eq!(chart.states.len(), chart2.states.len());
    assert_eq!(chart.datamodel.items.len(), chart2.datamodel.items.len());

    for (s1, s2) in chart.states.iter().zip(chart2.states.iter()) {
        assert_eq!(s1.id, s2.id);
        assert_eq!(s1.kind, s2.kind);
        assert_eq!(s1.transitions.len(), s2.transitions.len());
    }
}

#[cfg(feature = "json")]
#[test]
fn json_roundtrip() {
    let chart = parse_xml(NPA_WORKFLOW).unwrap();
    let json_str = json::to_json_string(&chart).unwrap();

    // Re-parse the exported JSON.
    let chart2 = scxml::parse_json(&json_str).unwrap();
    validate(&chart2).unwrap();

    assert_eq!(chart.initial, chart2.initial);
    assert_eq!(chart.states.len(), chart2.states.len());
}

#[test]
fn dot_export_contains_all_states() {
    let chart = parse_xml(NPA_WORKFLOW).unwrap();
    let dot_out = dot::to_dot(&chart);

    assert!(dot_out.contains("digraph statechart"));
    assert!(dot_out.contains("\"draft\""));
    assert!(dot_out.contains("\"quant_review\""));
    assert!(dot_out.contains("\"legal_review\""));
    assert!(dot_out.contains("\"risk_review\""));
    assert!(dot_out.contains("\"final_approval\""));
    assert!(dot_out.contains("\"approved\""));
    assert!(dot_out.contains("\"issued\""));
    // Guards should appear as labels.
    assert!(dot_out.contains("[has_required_documents]"));
    assert!(dot_out.contains("[quant_approved]"));
}

#[test]
fn flatten_produces_correct_counts() {
    let chart = parse_xml(NPA_WORKFLOW).unwrap();
    let (states, transitions) = flatten(&chart);

    // 7 states.
    assert_eq!(states.len(), 7);
    // draft→quant_review, quant_review→legal_review, quant_review→draft,
    // legal_review→risk_review, legal_review→draft, risk_review→final_approval,
    // risk_review→draft, final_approval→approved, final_approval→draft,
    // approved→issued = 10 transitions.
    assert_eq!(transitions.len(), 10);

    // draft is initial.
    assert!(
        states
            .iter()
            .find(|s| s.id.as_str() == "draft")
            .unwrap()
            .initial
    );
}

#[test]
fn parallel_state_workflow() {
    let xml = r#"
        <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="processing">
            <parallel id="processing">
                <state id="credit_check" initial="pending_credit">
                    <state id="pending_credit">
                        <transition event="credit_ok" target="credit_passed"/>
                    </state>
                    <final id="credit_passed"/>
                </state>
                <state id="compliance_check" initial="pending_compliance">
                    <state id="pending_compliance">
                        <transition event="compliance_ok" target="compliance_passed"/>
                    </state>
                    <final id="compliance_passed"/>
                </state>
            </parallel>
        </scxml>
    "#;

    let chart = parse_xml(xml).unwrap();
    validate(&chart).unwrap();

    assert_eq!(chart.states[0].kind, scxml::StateKind::Parallel);
    assert_eq!(chart.states[0].children.len(), 2);

    let (flat_states, _) = flatten(&chart);
    // processing + credit_check + pending_credit + credit_passed +
    // compliance_check + pending_compliance + compliance_passed = 7
    assert_eq!(flat_states.len(), 7);
}

#[test]
fn delay_and_quorum_roundtrip() {
    let xml = r##"
        <scxml xmlns="http://www.w3.org/2005/07/scxml"
               xmlns:gnomes="http://gnomes.dev/scxml"
               version="1.0" initial="pending">
            <state id="pending">
                <transition event="approve" target="approved"
                            cond="approval.committee" gnomes:quorum="3"/>
                <transition event="timeout" target="expired" delay="PT48H"/>
            </state>
            <final id="approved"/>
            <final id="expired"/>
        </scxml>
    "##;

    let chart = parse_xml(xml).unwrap();
    validate(&chart).unwrap();

    let pending = &chart.states[0];
    // Quorum on first transition.
    assert_eq!(pending.transitions[0].quorum, Some(3));
    assert_eq!(
        pending.transitions[0].guard.as_deref(),
        Some("approval.committee")
    );
    // Delay on second transition.
    assert_eq!(pending.transitions[1].delay.as_deref(), Some("PT48H"));

    // XML roundtrip preserves delay and quorum.
    let xml_out = xml::to_xml(&chart).unwrap();
    assert!(xml_out.contains("delay=\"PT48H\""));
    assert!(xml_out.contains("gnomes:quorum=\"3\""));

    let chart2 = parse_xml(&xml_out).unwrap();
    assert_eq!(chart2.states[0].transitions[0].quorum, Some(3));
    assert_eq!(
        chart2.states[0].transitions[1].delay.as_deref(),
        Some("PT48H")
    );
}

// ── New action kinds roundtrip tests ───────────────────────────────────────

const ACTIONS_XML: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
    <state id="s1">
        <onentry>
            <cancel sendid="timer1"/>
            <if cond="x > 0">
                <log label="positive"/>
            <elseif cond="x == 0"/>
                <log label="zero"/>
            <else/>
                <log label="negative"/>
            </if>
            <foreach array="items" item="x" index="i">
                <raise event="item_processed"/>
            </foreach>
            <script>console.log(hello)</script>
        </onentry>
        <transition event="go" target="s2"/>
    </state>
    <state id="s2">
        <invoke type="scxml" src="child.scxml" id="child1"/>
        <transition event="done" target="end"/>
    </state>
    <final id="end"/>
</scxml>
"#;

#[test]
fn new_action_kinds_xml_roundtrip() {
    let chart = parse_xml(ACTIONS_XML).unwrap();
    let xml_out = xml::to_xml(&chart).unwrap();

    // Verify all action elements appear in output.
    assert!(xml_out.contains("<cancel"));
    assert!(xml_out.contains("<if"));
    assert!(xml_out.contains("<elseif"));
    assert!(xml_out.contains("<else/>"));
    assert!(xml_out.contains("<foreach"));
    assert!(xml_out.contains("<script>"));
    assert!(xml_out.contains("<invoke"));

    // Re-parse and verify structure.
    let chart2 = parse_xml(&xml_out).unwrap();
    let s1 = &chart2.states[0];
    assert_eq!(s1.on_entry.len(), 4); // cancel, if, foreach, script

    assert!(
        matches!(&s1.on_entry[0].kind, scxml::ActionKind::Cancel { sendid: scxml::ValueOrExpr::Value(sendid) } if sendid == "timer1")
    );

    if let scxml::ActionKind::If {
        actions,
        else_ifs,
        else_actions,
        ..
    } = &s1.on_entry[1].kind
    {
        // One log action in each of the three branches.
        assert_eq!(actions.len(), 1);
        assert_eq!(else_ifs.len(), 1);
        assert_eq!(else_ifs[0].actions.len(), 1);
        assert_eq!(else_actions.as_ref().map(Vec::len), Some(1));
    } else {
        panic!("expected If");
    }

    if let scxml::ActionKind::Foreach {
        array,
        item,
        index,
        actions,
    } = &s1.on_entry[2].kind
    {
        assert_eq!(array.as_str(), "items");
        assert_eq!(item.as_str(), "x");
        assert_eq!(index.as_deref(), Some("i"));
        assert_eq!(actions.len(), 1);
    } else {
        panic!("expected Foreach");
    }

    assert!(
        matches!(&s1.on_entry[3].kind, scxml::ActionKind::Script { content } if content == "console.log(hello)")
    );

    // Invoke stored in the invocations of s2.
    let s2 = &chart2.states[1];
    assert!(s2.on_entry.is_empty());
    assert!(matches!(
        s2.invokes.as_slice(),
        [scxml::Invoke {
            invoke_type: Some(scxml::ValueOrExpr::Value(t)),
            source: Some(scxml::InvokeSource::Src(scxml::ValueOrExpr::Value(s))),
            id: Some(scxml::ValueOrExpr::Value(i)),
            ..
        }] if t == "scxml" && s == "child.scxml" && i == "child1"
    ));
}

#[test]
fn script_with_a_quoted_string_round_trips() {
    let source = ACTIONS_XML.replace(
        "<script>console.log(hello)</script>",
        r#"<script>console.log("hello")</script>"#,
    );
    assert_ne!(source, ACTIONS_XML);
    let chart = parse_xml(&source).unwrap();
    assert!(chart.states[0].on_entry.iter().any(|a| matches!(
        &a.kind,
        scxml::ActionKind::Script { content } if content == "console.log(\"hello\")"
    )));
    let again = parse_xml(&xml::to_xml(&chart).unwrap()).unwrap();
    assert_eq!(again, chart);
}

#[cfg(feature = "json")]
#[test]
fn new_action_kinds_json_roundtrip() {
    let chart = parse_xml(ACTIONS_XML).unwrap();
    let json_str = json::to_json_string(&chart).unwrap();

    let chart2 = scxml::parse_json(&json_str).unwrap();
    let s1 = &chart2.states[0];
    assert_eq!(s1.on_entry.len(), 4);
    assert!(matches!(
        &s1.on_entry[0].kind,
        scxml::ActionKind::Cancel { .. }
    ));
    assert!(matches!(&s1.on_entry[1].kind, scxml::ActionKind::If { .. }));
    assert!(matches!(
        &s1.on_entry[2].kind,
        scxml::ActionKind::Foreach { .. }
    ));
    assert!(matches!(
        &s1.on_entry[3].kind,
        scxml::ActionKind::Script { .. }
    ));

    let s2 = &chart2.states[1];
    assert_eq!(s2.invokes.len(), 1);
}

#[test]
fn new_action_kinds_in_dot_export() {
    let chart = parse_xml(ACTIONS_XML).unwrap();
    let dot_out = dot::to_dot(&chart);

    // Entry actions should appear as labels.
    assert!(dot_out.contains("cancel(timer1)"));
    assert!(dot_out.contains("if(...)"));
    assert!(dot_out.contains("foreach(items)"));
    assert!(dot_out.contains("script"));
}

#[cfg(feature = "json")]
#[test]
fn an_initial_list_round_trips_through_xml_and_json() {
    // The JSON half: the XML writer of every id of a list is the exporter's.
    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" initial="a2 b2">
  <parallel id="q">
    <state id="r1" initial="a2">
      <state id="a1"><transition event="n" target="a2"/></state>
      <state id="a2"><transition event="n" target="a1"/></state>
    </state>
    <state id="r2">
      <initial><transition target="b2"/></initial>
      <state id="b1"><transition event="n" target="b2"/></state>
      <state id="b2"><transition event="n" target="b1"/></state>
    </state>
  </parallel>
</scxml>"#;
    let chart = parse_xml(xml).unwrap();
    assert_eq!(chart.initial, ["a2", "b2"]);
    validate(&chart).unwrap();
    let back = scxml::parse_json(&json::to_json_string(&chart).unwrap()).unwrap();
    assert_eq!(back, chart);
}

#[cfg(feature = "json")]
#[test]
fn state_data_and_inline_content_round_trip_through_json() {
    // The XML half is the exporter's: it writes state data and content.
    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" initial="s">
  <datamodel><data id="x">{"a":1}</data></datamodel>
  <state id="s"><datamodel><data id="z" expr="2"/></datamodel></state>
</scxml>"#;
    let chart = parse_xml(xml).unwrap();
    assert_eq!(
        chart.datamodel.items[0].value,
        Some(scxml::DataValue::Content(r#"{"a":1}"#.into()))
    );
    assert_eq!(chart.states[0].datamodel.items[0].id, "z");
    let back = scxml::parse_json(&json::to_json_string(&chart).unwrap()).unwrap();
    assert_eq!(back, chart);
}

// ── Action depth limit ─────────────────────────────────────────────────────

#[test]
fn action_depth_limit_rejects_deeply_nested_if() {
    // Build XML with deeply nested <if> blocks (exceeding MAX_ACTION_DEPTH=32).
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s">
        <state id="s"><onentry>"#,
    );
    for i in 0..40 {
        xml.push_str(&format!("<if cond=\"c{i}\">"));
    }
    xml.push_str("<log label=\"deep\"/>");
    for _ in 0..40 {
        xml.push_str("</if>");
    }
    xml.push_str("</onentry></state></scxml>");

    assert_eq!(
        parse_xml(&xml),
        Err(scxml::ScxmlError::LimitExceeded {
            what: scxml::Limit::ActionNesting,
            limit: scxml::MAX_ACTION_DEPTH,
            actual: scxml::MAX_ACTION_DEPTH + 1,
        })
    );
}

// ── Names read without the white space around them ─────────────────────────

/// A chart with a name, a send param, a custom action with a param, an
/// invoke param and a done-data param, each name written as `name`
/// returns it.
#[cfg(feature = "json")]
fn named_parts(name: impl Fn(&str) -> String) -> String {
    format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" name="{}" initial="a">
  <state id="a">
    <onentry>
      <send event="e"><param name="{}" expr="1"/></send>
      <gnomes:action name="{}"><gnomes:param name="{}" value="v"/></gnomes:action>
    </onentry>
    <invoke type="t" src="s"><param name="{}" expr="2"/></invoke>
    <transition event="go" target="b"/>
  </state>
  <final id="b"><donedata><param name="{}" expr="3"/></donedata></final>
</scxml>"#,
        name("chart-name"),
        name("send-param"),
        name("custom-act"),
        name("custom-key"),
        name("invoke-param"),
        name("done-param"),
    )
}

#[cfg(feature = "json")]
const NAMES: [&str; 6] = [
    "chart-name",
    "send-param",
    "custom-act",
    "custom-key",
    "invoke-param",
    "done-param",
];

#[cfg(feature = "json")]
#[test]
fn names_are_read_without_the_white_space_around_them() {
    // Previously: each name was read with its white space, and the untrusted
    // entries refused the space as a character of an identifier.
    let limits = scxml::sanitize::InputLimits::default();
    let trimmed = parse_xml(&named_parts(str::to_string)).unwrap();
    // As literal white space, which attribute normalisation turns into
    // spaces, and as character references, which it keeps.
    for written in [
        named_parts(|n| format!(" {n}\t")),
        named_parts(|n| format!("&#9;{n}&#10;&#13; ")),
    ] {
        assert_eq!(parse_xml(&written), Ok(trimmed.clone()), "{written}");
        assert_eq!(
            scxml::sanitize::parse_untrusted(&written, &limits),
            Ok(trimmed.clone()),
            "{written}"
        );
    }
    let mut text = json::to_json_string(&trimmed).unwrap();
    for name in NAMES {
        let quoted = format!("\"{name}\"");
        assert_eq!(text.matches(&quoted).count(), 1, "{name} in {text}");
        text = text.replace(&quoted, &format!("\" \\t{name}\\r\\n \""));
    }
    assert_eq!(scxml::parse_json(&text), Ok(trimmed.clone()), "{text}");
    assert_eq!(
        scxml::sanitize::parse_json_untrusted(&text, &limits),
        Ok(trimmed),
        "{text}"
    );
}

// ── Extension attributes ───────────────────────────────────────────────────

/// A chart shaped like a governed lifecycle: extension attributes on its
/// transitions, which name who may take them, and on its states.
const LIFECYCLE: &str = r##"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" name="lifecycle" initial="draft">
    <!-- Each transition says who may take it; each state carries a note. -->
    <state id="draft" gnomes:note="being written">
        <transition event="Submit" target="review" gnomes:reserved="route"/>
        <transition event="Withdraw" target="withdrawn" gnomes:reserved="route"/>
    </state>
    <state id="review" gnomes:note="with the reviewers">
        <transition event="Approve" target="approved" cond="approval:two-person" gnomes:reserved="route"/>
        <transition event="Reject" target="draft" gnomes:reserved="route"/>
        <transition event="Expire" target="withdrawn" gnomes:reserved="system"/>
    </state>
    <final id="approved"/>
    <final id="withdrawn"/>
</scxml>"##;

#[test]
fn extension_attributes_survive_a_write_and_a_read() {
    // Previously: parse_untrusted refused the first gnomes:note as
    // UnexpectedAttribute, and parse_xml dropped every one with a warning.
    let limits = scxml::sanitize::InputLimits::default();
    let chart =
        scxml::sanitize::parse_untrusted(LIFECYCLE, &limits).unwrap_or_else(|e| panic!("{e}"));
    let draft = chart.find_state("draft").unwrap();
    assert_eq!(draft.extensions, [extension("note", "being written")]);
    assert_eq!(
        draft.transitions[1].extensions,
        [extension("reserved", "route")]
    );
    let review = chart.find_state("review").unwrap();
    assert_eq!(
        review.transitions[2].extensions,
        [extension("reserved", "system")]
    );
    assert!(chart.extensions.is_empty());
    let written = xml::to_xml(&chart).unwrap();
    assert!(
        written.contains(r#"xmlns:gnomes="http://gnomes.dev/scxml""#),
        "{written}"
    );
    assert_eq!(
        scxml::sanitize::parse_untrusted(&written, &limits),
        Ok(chart.clone()),
        "{written}"
    );
    assert_eq!(parse_xml(&written), Ok(chart));
}

fn extension(name: &str, value: &str) -> Extension {
    Extension {
        name: name.into(),
        value: value.into(),
    }
}

/// [`LIFECYCLE`] with extension data on the chart too, and values that hold
/// what an attribute value must escape.
fn extended() -> scxml::Statechart {
    let mut chart = parse_xml(LIFECYCLE).unwrap();
    chart.extensions = vec![
        extension("origin", "import"),
        extension("caf\u{e9}", "<&\"'>\t\n\r"),
    ];
    chart
}

#[cfg(feature = "json")]
#[test]
fn extension_attributes_survive_the_json_round_trip() {
    // Guards the JSON form: extension data is carried as `extensions`, and a
    // chart without any writes no such key.
    let chart = extended();
    let text = json::to_json_string(&chart).unwrap();
    assert!(text.contains("\"extensions\""), "{text}");
    assert_eq!(scxml::parse_json(&text), Ok(chart.clone()));
    let limits = scxml::sanitize::InputLimits::default();
    assert_eq!(
        scxml::sanitize::parse_json_untrusted(&text, &limits),
        Ok(chart.clone())
    );
    let written = xml::to_xml(&chart).unwrap();
    assert_eq!(parse_xml(&written), Ok(chart));
    let plain = parse_xml(NPA_WORKFLOW).unwrap();
    assert!(!json::to_json_string(&plain).unwrap().contains("extensions"));
}

#[cfg(feature = "json")]
#[test]
fn an_extension_name_the_untrusted_entries_accept_reads_back_from_the_xml_written() {
    // The writer writes an extension name after `gnomes:`, and the untrusted
    // reader bounds an attribute name, its prefix included, at 256 bytes.
    // Previously: parse_untrusted kept `g:` and a name of 250 to 254 bytes,
    // and parse_json_untrusted a name of 250 to 256 bytes, which to_xml
    // wrote as a name parse_untrusted refused as LimitExceeded.
    use scxml::sanitize::{InputLimits, parse_json_untrusted, parse_untrusted};
    use scxml::{Field, ScxmlError, TextFault};
    let limits = InputLimits::default();
    let longest = 256 - "gnomes:".len();
    let plain = parse_xml(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><final id="a"/></scxml>"#,
    )
    .unwrap();
    let document = |prefix: &str, name: &str| {
        format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:{prefix}="http://gnomes.dev/scxml" version="1.0" initial="a" {prefix}:{name}="v"><final id="a"/></scxml>"#
        )
    };
    let json_text = |name: &str| {
        let mut chart = plain.clone();
        chart.extensions.push(extension(name, "v"));
        json::to_json_string(&chart).unwrap()
    };
    // Whatever an entry accepts, from either prefix or from JSON, to_xml
    // writes as XML that parse_untrusted reads back as the same chart.
    let mut read_back = 0;
    for length in [longest - 1, longest, longest + 1, 254, 256, 257] {
        let name = "a".repeat(length);
        let read = [
            (
                format!("g:, {length} bytes"),
                parse_untrusted(&document("g", &name), &limits),
            ),
            (
                format!("gnomes:, {length} bytes"),
                parse_untrusted(&document("gnomes", &name), &limits),
            ),
            (
                format!("JSON, {length} bytes"),
                parse_json_untrusted(&json_text(&name), &limits),
            ),
        ];
        for (from, chart) in read {
            let Ok(chart) = chart else { continue };
            let written = xml::to_xml(&chart).unwrap_or_else(|e| panic!("{from}: {e}"));
            assert_eq!(parse_untrusted(&written, &limits), Ok(chart), "{from}");
            read_back += 1;
        }
    }
    assert_eq!(
        read_back,
        6,
        "the names of {} and {longest} bytes",
        longest - 1
    );
    // The longest name is accepted by both entries, and a byte more is
    // refused by both as a name in an identifier position.
    let name = "a".repeat(longest);
    let mut kept = plain.clone();
    kept.extensions.push(extension(&name, "v"));
    assert_eq!(
        parse_untrusted(&document("gnomes", &name), &limits),
        Ok(kept.clone())
    );
    assert_eq!(parse_json_untrusted(&json_text(&name), &limits), Ok(kept));
    let name = "a".repeat(longest + 1);
    let too_long = ScxmlError::UnsafeIdentifier {
        context: Field::ExtensionName,
        state: None,
        transition: None,
        id: name.clone(),
        fault: TextFault::TooLong {
            limit: longest,
            actual: longest + 1,
        },
    };
    assert_eq!(
        parse_untrusted(&document("g", &name), &limits),
        Err(too_long.clone())
    );
    assert_eq!(
        parse_json_untrusted(&json_text(&name), &limits),
        Err(too_long)
    );
}

#[test]
fn the_writer_refuses_extension_data_xml_cannot_hold() {
    // Guards the writer: a name that is not an XML name without a colon,
    // the crate's own `quorum`, a name written twice and a value XML cannot
    // hold are refused, each where it stands.
    use scxml::{Field, ScxmlError, TextFault};
    let name = |id: &str, fault| ScxmlError::UnsafeIdentifier {
        context: Field::ExtensionName,
        state: Some("draft".into()),
        transition: None,
        id: id.into(),
        fault,
    };
    let on_draft = |list: Vec<Extension>| {
        let mut chart = parse_xml(LIFECYCLE).unwrap();
        chart.states[0].extensions = list;
        xml::to_xml(&chart)
    };
    assert_eq!(
        on_draft(vec![extension("", "v")]),
        Err(name("", TextFault::Empty))
    );
    for (bad, c) in [
        ("a b", ' '),
        ("1a", '1'),
        ("p:q", ':'),
        ("-a", '-'),
        ("a<", '<'),
    ] {
        assert_eq!(
            on_draft(vec![extension(bad, "v")]),
            Err(name(bad, TextFault::Character(c))),
            "{bad:?}"
        );
    }
    let unexpected = |element: &str, attribute: &str| ScxmlError::UnexpectedAttribute {
        element: element.into(),
        attribute: attribute.into(),
        state: Some("draft".into()),
    };
    assert_eq!(
        on_draft(vec![extension("quorum", "2")]),
        Err(unexpected("state", "gnomes:quorum"))
    );
    assert_eq!(
        on_draft(vec![extension("a", "1"), extension("a", "2")]),
        Err(unexpected("state", "gnomes:a"))
    );
    let mut chart = parse_xml(LIFECYCLE).unwrap();
    chart.states[0].transitions[0].extensions = vec![extension("quorum", "2")];
    assert_eq!(
        xml::to_xml(&chart),
        Err(unexpected("transition", "gnomes:quorum"))
    );
    assert_eq!(
        on_draft(vec![extension("note", "a\u{1}b")]),
        Err(ScxmlError::UnsafeText {
            context: Field::ExtensionValue,
            state: Some("draft".into()),
            transition: None,
            text: "a\u{1}b".into(),
            fault: TextFault::Character('\u{1}'),
        })
    );
}

#[test]
fn extension_data_is_not_drawn_and_leaves_the_resolved_chart_as_it_is() {
    // Guards the exporters and resolve: DOT and Mermaid draw nothing of
    // extension data, and the resolved chart, its fingerprint included, is
    // the one of the chart without it.
    let with = extended();
    let mut without = with.clone();
    without.extensions.clear();
    for state in [0, 1] {
        without.states[state].extensions.clear();
        for t in &mut without.states[state].transitions {
            t.extensions.clear();
        }
    }
    assert_ne!(with, without);
    assert_eq!(dot::to_dot(&with), dot::to_dot(&without));
    assert_eq!(
        scxml::export::mermaid::to_mermaid(&with),
        scxml::export::mermaid::to_mermaid(&without)
    );
    let (resolved, plain) = (
        scxml::resolve(&with).unwrap(),
        scxml::resolve(&without).unwrap(),
    );
    assert_eq!(resolved.fingerprint(), plain.fingerprint());
    assert_eq!(resolved, plain);
}

#[test]
fn diff_reports_extension_data_by_position() {
    // Guards diff: a changed, an added and a removed attribute, each at its
    // element's `extensions[i]`.
    use scxml::diff::{DiffKind, diff};
    let old = parse_xml(LIFECYCLE).unwrap();
    let mut new = old.clone();
    new.extensions.push(extension("origin", "import"));
    new.states[0].extensions[0].value = "drafted".into();
    new.states[0].transitions[0].extensions.clear();
    let found: Vec<(String, DiffKind)> = diff(&old, &new)
        .into_iter()
        .map(|d| (d.path.to_string(), d.kind))
        .collect();
    assert_eq!(
        found,
        [
            (
                "extensions[0]".to_string(),
                DiffKind::Added {
                    value: "gnomes:origin=\"import\"".into()
                }
            ),
            (
                "states.draft.extensions[0]".to_string(),
                DiffKind::Changed {
                    old: "gnomes:note=\"being written\"".into(),
                    new: "gnomes:note=\"drafted\"".into(),
                }
            ),
            (
                "states.draft.transitions[0].extensions[0]".to_string(),
                DiffKind::Removed {
                    value: "gnomes:reserved=\"route\"".into()
                }
            ),
        ]
    );
}

#[cfg(feature = "xstate")]
#[test]
fn the_xstate_writer_refuses_extension_data() {
    // Guards the XState writer: XState has no place for extension data.
    use scxml::{ScxmlError, XStateGap};
    let gap = |state: Option<&str>, transition, name: &str| ScxmlError::XStateMismatch {
        state: state.map(str::to_string),
        transition,
        pointer: None,
        gap: XStateGap::Extension { name: name.into() },
    };
    let mut chart = parse_xml(LIFECYCLE).unwrap();
    for state in [0, 1] {
        chart.states[state].extensions.clear();
    }
    assert_eq!(
        scxml::xstate::to_xstate(&chart),
        Err(gap(Some("draft"), Some(0), "reserved"))
    );
    chart.states[0].extensions.push(extension("note", "n"));
    assert_eq!(
        scxml::xstate::to_xstate(&chart),
        Err(gap(Some("draft"), None, "note"))
    );
    chart.extensions.push(extension("origin", "import"));
    assert_eq!(
        scxml::xstate::to_xstate(&chart),
        Err(gap(None, None, "origin"))
    );
}

// ── The reader and the writer agree on XML names ───────────────────────────

/// Characters at the edges of the ranges of XML names (productions [4] and
/// [4a]) and around them.
const NAME_EDGES: &str = concat!(
    "AZaz_-.09:@\u{B6}\u{B7}\u{BF}\u{C0}\u{D6}\u{D7}\u{D8}\u{F6}\u{F7}\u{F8}",
    "\u{2FF}\u{300}\u{36F}\u{370}\u{37D}\u{37E}\u{37F}\u{1FFF}\u{2000}\u{200B}",
    "\u{200C}\u{200D}\u{200E}\u{203E}\u{203F}\u{2040}\u{2041}\u{206F}\u{2070}",
    "\u{218F}\u{2190}\u{2BFF}\u{2C00}\u{2FEF}\u{2FF0}\u{3000}\u{3001}\u{D7FF}",
    "\u{E000}\u{F8FF}\u{F900}\u{FDCF}\u{FDD0}\u{FDEF}\u{FDF0}\u{FEFF}\u{FFFD}",
    "\u{10000}\u{EFFFF}\u{F0000}\u{10FFFF}",
);

#[test]
fn the_reader_and_the_writer_agree_on_xml_names() {
    // Guards the one home of the name rules: inline content naming an
    // element with each edge character, first and later in the name, is
    // written exactly when the reader reads it back as itself.
    let (mut written, mut refused) = (0, 0);
    for c in NAME_EDGES.chars() {
        for name in [format!("{c}a"), format!("a{c}")] {
            let text = format!("<{name}/>");
            let mut chart = parse_xml(
                r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><datamodel><data id="d"/></datamodel><final id="a"/></scxml>"#,
            )
            .unwrap();
            chart.datamodel.items[0].value = Some(scxml::DataValue::Content(text.as_str().into()));
            let document = format!(
                r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><datamodel><data id="d">{text}</data></datamodel><final id="a"/></scxml>"#
            );
            let read = parse_xml(&document).is_ok_and(|read| read == chart);
            match xml::to_xml(&chart) {
                Ok(out) => {
                    assert!(read, "{name:?}: written, not read");
                    assert_eq!(parse_xml(&out), Ok(chart), "{name:?}");
                    written += 1;
                }
                Err(_) => {
                    assert!(!read, "{name:?}: read, not written");
                    refused += 1;
                }
            }
        }
    }
    assert!(
        written > 0 && refused > 0,
        "{written} written, {refused} refused"
    );
}

#[test]
fn the_reader_and_the_writer_agree_on_extension_names() {
    // Guards the name rule of extension data: an extension attribute named
    // with each edge character, first and later in the name, is written
    // exactly when the reader keeps it.
    let (mut written, mut refused) = (0, 0);
    for c in NAME_EDGES.chars() {
        for name in [format!("{c}a"), format!("a{c}")] {
            let mut chart = parse_xml(
                r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="a"><final id="a"/></scxml>"#,
            )
            .unwrap();
            chart.states[0].extensions = vec![extension(&name, "v")];
            let document = format!(
                r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" initial="a"><final id="a" gnomes:{name}="v"/></scxml>"#
            );
            let read = parse_xml(&document).is_ok_and(|read| read == chart);
            match xml::to_xml(&chart) {
                Ok(out) => {
                    assert!(read, "{name:?}: written, not read");
                    assert_eq!(parse_xml(&out), Ok(chart), "{name:?}");
                    written += 1;
                }
                Err(_) => {
                    assert!(!read, "{name:?}: read, not written");
                    refused += 1;
                }
            }
        }
    }
    assert!(
        written > 0 && refused > 0,
        "{written} written, {refused} refused"
    );
}
