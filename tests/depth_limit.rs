//! What the exporters, the validators, the simulator and the other walkers
//! do with a chart built in code whose states lie deeper than
//! [`scxml::DEFAULT_MAX_DEPTH`]: DOT and Mermaid draw every level,
//! `flatten`, `stats`, `diff` and `StateIndex` cover every level; `to_xml`,
//! `write_xml` and the XState writers refuse the chart, since `parse_xml`
//! and `parse_xstate` read no deeper, and so do the validators and the
//! simulator. Their forms that take a `Depth` (`validate_with`,
//! `to_xml_with`, `xstate::to_xstate_with`, `Simulator::try_new_with` and
//! the rest) go to the depth the caller gives, up to `Depth::CEILING`, and
//! what the writers write there reads back at that depth. Every chart is a
//! chain of states that brings the states the test looks at to the limit.
//! The Mermaid text is compared exactly, and the DOT lines of the deep
//! states with their indentation.

use scxml::export::{dot, mermaid, xml};
use scxml::model::{Action, ActionKind, Invoke, State, Statechart, Transition, Visit};
use scxml::validate::structural::{
    collect_structural_errors, collect_structural_errors_with, validate_structure,
    validate_structure_with,
};
use scxml::{
    DEFAULT_MAX_DEPTH, Depth, ResolveLimits, ScxmlError, StateIndex, resolve_with, validate,
    validate_all, validate_all_with, validate_report, validate_report_with,
    validate_report_with_hash, validate_with,
};

#[path = "common/mermaid.rs"]
mod mermaid_blocks;
use mermaid_blocks::assert_no_empty_mermaid_block;

/// `lines` as the Mermaid exporter writes them: each `(depth, text)` on a
/// line of its own, indented by two spaces for each level of `depth` and two
/// more, so that a top-level state (depth 0) is indented by two.
fn indented(lines: &[(usize, &str)]) -> String {
    lines
        .iter()
        .map(|(depth, text)| format!("{}{text}\n", "  ".repeat(depth + 1)))
        .collect()
}

/// `inner` below a chain of `levels` compound states `pad0` (depth 0) to
/// `pad{levels - 1}`, so that `inner` stands at depth `levels`.
fn below_padding(levels: usize, inner: State) -> State {
    let mut state = inner;
    for i in (0..levels).rev() {
        let initial = state.id.clone();
        state = State::compound(format!("pad{i}"), initial, vec![state]);
    }
    state
}

/// A chain of states `l0` (depth 0) to `l{last}` (depth `last`), each the
/// child of the one before, and the last has a transition to itself.
fn chain(last: usize) -> Statechart {
    let mut state = State::atomic(format!("l{last}"));
    state
        .transitions
        .push(Transition::new("go", format!("l{last}")));
    for i in (0..last).rev() {
        state = State::compound(format!("l{i}"), format!("l{}", i + 1), vec![state]);
    }
    Statechart::new("l0", vec![state])
}

/// A chain of `DEFAULT_MAX_DEPTH + 2` states, `l0` (depth 0) to `l65`
/// (depth 65), and the last has a transition to itself.
fn chain_past_the_limit() -> Statechart {
    chain(DEFAULT_MAX_DEPTH + 1)
}

/// The depth limit `n`, which lies within the ceiling.
fn depth(n: usize) -> Depth {
    Depth::new(n).expect("within the ceiling")
}

/// The refusal of a state `l{state}` deeper than `limit`.
fn too_deep(state: usize, limit: usize) -> ScxmlError {
    ScxmlError::DepthLimitExceeded {
        state: format!("l{state}"),
        limit,
    }
}

/// The deepest level the writers indent in full: a state at
/// `Depth::CEILING` stands at level `Depth::CEILING + 1`, and the XML
/// writer's deepest line, the parameter of a custom action
/// `MAX_ACTION_DEPTH` levels deep in the `<finalize>` of its invocation,
/// four levels and the action levels below that.
const MAX_INDENT: usize = Depth::CEILING + scxml::MAX_ACTION_DEPTH + 5;

/// The indentation of a line `depth + 1` levels deep, as the writers write
/// it.
fn indent_of(depth: usize) -> String {
    "  ".repeat((depth + 1).min(MAX_INDENT))
}

#[test]
fn to_xml_refuses_a_chart_deeper_than_parse_xml_reads() {
    let chart = chain_past_the_limit();
    let refusal = ScxmlError::DepthLimitExceeded {
        state: format!("l{}", DEFAULT_MAX_DEPTH + 1),
        limit: DEFAULT_MAX_DEPTH,
    };
    assert_eq!(xml::to_xml(&chart), Err(refusal.clone()));
    // Nothing is written before the refusal.
    let mut out = String::new();
    assert_eq!(xml::write_xml(&chart, &mut out), Err(refusal));
    assert!(out.is_empty(), "{out}");
}

#[test]
fn validate_with_checks_to_the_depth_it_is_given() {
    let chart = chain(100);
    assert_eq!(validate(&chart), Err(too_deep(65, DEFAULT_MAX_DEPTH)));
    assert_eq!(validate_with(&chart, depth(100)), Ok(()));
    assert_eq!(validate_with(&chart, depth(99)), Err(too_deep(100, 99)));
    assert_eq!(validate_with(&chart, depth(20)), Err(too_deep(21, 20)));
    assert_eq!(validate_with(&chart, Depth::DEFAULT), validate(&chart));
}

#[test]
fn validate_all_with_reports_the_depth_it_is_given() {
    let chart = chain(100);
    assert_eq!(validate_all_with(&chart, depth(100)), Vec::new());
    let errors = validate_all_with(&chart, depth(99));
    assert_eq!(errors.first(), Some(&too_deep(100, 99)), "{errors:?}");
    assert_eq!(
        validate_all_with(&chart, Depth::DEFAULT),
        validate_all(&chart)
    );
    assert_eq!(
        validate_all(&chart).first(),
        Some(&too_deep(65, DEFAULT_MAX_DEPTH))
    );
}

#[test]
fn validate_report_with_counts_and_fingerprints_past_the_default_depth() {
    let chart = chain(100);
    let report = validate_report_with(&chart, None, depth(100));
    assert!(report.valid, "{:?}", report.errors);
    assert!(report.errors.is_empty());
    assert_eq!(report.state_count, 101);
    assert_eq!(report.transition_count, 1);
    let limits = ResolveLimits::default().with_max_depth(depth(100));
    let resolved = resolve_with(&chart, &limits).expect("the chain resolves at its depth");
    assert_eq!(report.ir_fingerprint, Some(resolved.fingerprint()));
    assert!(report.fingerprint_version.is_some());

    // At the default depth the chain is refused, with no fingerprint.
    let json = |report: &scxml::ValidationReport| serde_json::to_value(report).expect("JSON");
    let plain = validate_report(&chart);
    assert!(!plain.valid);
    assert_eq!(plain.ir_fingerprint, None);
    assert_eq!(
        json(&validate_report_with(&chart, None, Depth::DEFAULT)),
        json(&plain)
    );
    let hash = Some("00".repeat(32));
    assert_eq!(
        json(&validate_report_with(&chart, hash.clone(), Depth::DEFAULT)),
        json(&validate_report_with_hash(&chart, hash))
    );
    // A chart within the default depth reports alike through both forms.
    let shallow = chain(DEFAULT_MAX_DEPTH);
    let report = validate_report_with(&shallow, None, Depth::DEFAULT);
    assert!(report.valid && report.ir_fingerprint.is_some());
    assert_eq!(json(&report), json(&validate_report(&shallow)));
}

#[test]
fn the_structural_forms_check_to_the_depth_they_are_given() {
    let chart = chain(100);
    assert_eq!(validate_structure_with(&chart, depth(100)), Ok(()));
    assert_eq!(
        collect_structural_errors_with(&chart, depth(100)),
        Vec::new()
    );
    assert_eq!(
        validate_structure_with(&chart, depth(99)),
        Err(too_deep(100, 99))
    );
    let errors = collect_structural_errors_with(&chart, depth(99));
    assert_eq!(errors.first(), Some(&too_deep(100, 99)), "{errors:?}");
    assert_eq!(
        validate_structure_with(&chart, Depth::DEFAULT),
        validate_structure(&chart)
    );
    assert_eq!(
        validate_structure(&chart),
        Err(too_deep(65, DEFAULT_MAX_DEPTH))
    );
    assert_eq!(
        collect_structural_errors_with(&chart, Depth::DEFAULT),
        collect_structural_errors(&chart)
    );
}

/// The SCXML document of [`chain`]`(last)`: states `l0` to `l{last}`,
/// each inside the one before, and the last with a transition to itself.
fn chain_document(last: usize) -> String {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="l0">"#,
    );
    for i in 0..last {
        xml.push_str(&format!(r#"<state id="l{i}">"#));
    }
    xml.push_str(&format!(
        r#"<state id="l{last}"><transition event="go" target="l{last}"/></state>"#
    ));
    for _ in 0..last {
        xml.push_str("</state>");
    }
    xml.push_str("</scxml>");
    xml
}

#[test]
fn validate_report_for_input_validates_at_the_depth_its_reader_reads() {
    use scxml::parse::xml::XmlOptions;
    use scxml::sanitize::InputLimits;

    let document = chain_document(100);
    let deep = XmlOptions::default().with_max_depth(depth(100));
    let report = scxml::validate_report_for_input(&document, &deep);
    assert!(report.valid, "{:?}", report.errors);
    assert!(report.errors.is_empty());
    assert_eq!(report.state_count, 101);
    assert!(report.ir_fingerprint.is_some());
    let read = scxml::parse::xml::parse_xml_with(&document, &deep).expect("it reads");
    let limits = ResolveLimits::default().with_max_depth(depth(100));
    let resolved = resolve_with(&read.chart, &limits).expect("it resolves");
    assert_eq!(report.ir_fingerprint, Some(resolved.fingerprint()));

    // Under the default options the reader refuses the document.
    let report = scxml::validate_report_for_input(&document, &XmlOptions::default());
    assert!(!report.valid);
    let at = document.find("<state id=\"l65\"").expect("the state") + 1;
    assert_eq!(
        report.errors,
        vec![format!(
            "{} (line 1, column {at})",
            too_deep(65, DEFAULT_MAX_DEPTH)
        )]
    );

    // With limits, their depth limit is the one the chart is read and
    // validated under.
    let limits = InputLimits::default().with_max_depth(depth(100));
    let bounded = XmlOptions::default().with_limits(limits);
    let report = scxml::validate_report_for_input(&document, &bounded);
    assert!(report.valid, "{:?}", report.errors);
    assert!(report.ir_fingerprint.is_some());
}

#[test]
fn to_xml_with_writes_to_the_depth_it_is_given_and_reads_back() {
    use scxml::parse::xml::{XmlOptions, parse_xml_with};

    let chart = chain(100);
    assert_eq!(xml::to_xml(&chart), Err(too_deep(65, DEFAULT_MAX_DEPTH)));
    let text = xml::to_xml_with(&chart, depth(100)).expect("written at its depth");
    let options = XmlOptions::default().with_max_depth(depth(100));
    let read = parse_xml_with(&text, &options).expect("read back at its depth");
    assert_eq!(read.chart, chart);
    let mut written = String::new();
    assert_eq!(
        xml::write_xml_with(&chart, &mut written, depth(100)),
        Ok(())
    );
    assert_eq!(written, text);

    // One level short, both refuse the deepest state and write nothing.
    assert_eq!(xml::to_xml_with(&chart, depth(99)), Err(too_deep(100, 99)));
    let mut out = String::new();
    assert_eq!(
        xml::write_xml_with(&chart, &mut out, depth(99)),
        Err(too_deep(100, 99))
    );
    assert!(out.is_empty(), "{out}");

    // At the default depth the forms are the plain ones.
    assert_eq!(
        xml::to_xml_with(&chart, Depth::DEFAULT),
        xml::to_xml(&chart)
    );
    let shallow = chain(DEFAULT_MAX_DEPTH);
    assert_eq!(
        xml::to_xml_with(&shallow, Depth::DEFAULT),
        xml::to_xml(&shallow)
    );
    let (mut with, mut plain) = (String::new(), String::new());
    assert_eq!(
        xml::write_xml_with(&shallow, &mut with, Depth::DEFAULT),
        xml::write_xml(&shallow, &mut plain)
    );
    assert_eq!(with, plain);
}

/// States `s0` to `s{last}`, each the child of the one before; the deepest
/// has an invocation whose `<finalize>` holds `MAX_ACTION_DEPTH` levels of
/// `<if>` around a custom action with one parameter.
fn deep_finalize(last: usize) -> Statechart {
    let mut action = Action::custom("leaf");
    if let ActionKind::Custom { params, .. } = &mut action.kind {
        params.push(("k".into(), "v".into()));
    }
    for _ in 0..scxml::MAX_ACTION_DEPTH {
        action = Action {
            kind: ActionKind::If {
                cond: "c".into(),
                actions: vec![action],
                else_ifs: Vec::new(),
                else_actions: None,
            },
        };
    }
    let mut state = State::atomic(format!("s{last}"));
    state.invokes.push(Invoke {
        finalize: vec![action],
        ..Invoke::new()
    });
    for i in (0..last).rev() {
        let initial = state.id.clone();
        state = State::compound(format!("s{i}"), initial, vec![state]);
    }
    Statechart::new("s0", vec![state])
}

/// The number of spaces before the first line of `text` that starts with
/// `start` once its indentation is taken off.
fn indent_before(text: &str, start: &str) -> usize {
    let line = text
        .lines()
        .find(|l| l.trim_start().starts_with(start))
        .unwrap_or_default();
    line.len() - line.trim_start().len()
}

#[test]
fn to_xml_with_indents_every_level_to_the_ceiling() {
    let ceiling = Depth::CEILING;
    let chart = deep_finalize(ceiling);
    let text = xml::to_xml_with(&chart, depth(ceiling)).expect("written at the ceiling");
    // The deepest state stands at level `ceiling + 1`; the parameter, in
    // the `<finalize>` of its invocation, at the writer's deepest level.
    let state = format!("<state id=\"s{ceiling}\"");
    assert_eq!(indent_before(&text, &state), 2 * (ceiling + 1));
    assert_eq!(indent_before(&text, "<gnomes:param"), 2 * MAX_INDENT);
    assert_eq!(
        MAX_INDENT,
        ceiling + 1 + 3 + scxml::MAX_ACTION_DEPTH + 1,
        "the parameter's level"
    );
    let options = scxml::parse::xml::XmlOptions::default().with_max_depth(depth(ceiling));
    let read = scxml::parse::xml::parse_xml_with(&text, &options).expect("it reads back");
    assert_eq!(read.chart, chart);
}

/// A chain of compound states `s0` (depth 0) to `s{depth - 1}` around
/// `deepest`, which stands at depth `depth`, beside a top-level state
/// `beside` written first. The chart enters `beside`.
#[cfg(feature = "xstate")]
fn chain_beside(depth: usize, beside: State, deepest: State) -> Statechart {
    let mut state = deepest;
    for i in (0..depth).rev() {
        let initial = state.id.clone();
        state = State::compound(format!("s{i}"), initial, vec![state]);
    }
    let initial = beside.id.clone();
    Statechart::new(initial, vec![beside, state])
}

/// The gap of an XState refusal, if it is one.
#[cfg(feature = "xstate")]
fn gap_of(error: &ScxmlError) -> Option<&scxml::XStateGap> {
    match error {
        ScxmlError::XStateMismatch { gap, .. } => Some(gap),
        _ => None,
    }
}

#[cfg(feature = "xstate")]
#[test]
fn to_xstate_with_writes_to_the_depth_it_is_given_and_reads_back() {
    use scxml::sanitize::InputLimits;
    use scxml::xstate::{
        parse_xstate_with, to_xstate, to_xstate_value, to_xstate_value_with, to_xstate_with,
    };

    // The deepest state leads to the top one, which XState writes without
    // `reenter`, so that the value prints its keys in the text's order.
    let mut chart = chain(100);
    let mut deepest = &mut chart.states[0];
    while !deepest.children.is_empty() {
        deepest = &mut deepest.children[0];
    }
    deepest.transitions[0] = Transition::new("go", "l0");
    let text = to_xstate_with(&chart, depth(100)).expect("written at its depth");
    let value = to_xstate_value_with(&chart, depth(100)).expect("written at its depth");
    // The text nests past serde_json's default recursion limit, so the
    // value is compared as the text it prints.
    assert_eq!(serde_json::to_string_pretty(&value).expect("printed"), text);
    let limits = InputLimits::default().with_max_depth(depth(100));
    let (read, _) = parse_xstate_with(&text, &limits).expect("read back at its depth");
    assert_eq!(read, chart);

    for result in [
        to_xstate_with(&chart, depth(99)).map(|_| ()),
        to_xstate_value_with(&chart, depth(99)).map(|_| ()),
    ] {
        assert_eq!(result, Err(too_deep(100, 99)));
    }

    // At the default depth the forms are the plain ones.
    assert_eq!(to_xstate_with(&chart, Depth::DEFAULT), to_xstate(&chart));
    assert_eq!(to_xstate(&chart), Err(too_deep(65, DEFAULT_MAX_DEPTH)));
    let shallow = chain(DEFAULT_MAX_DEPTH);
    assert_eq!(
        to_xstate_with(&shallow, Depth::DEFAULT),
        to_xstate(&shallow)
    );
    assert_eq!(
        to_xstate_value_with(&shallow, Depth::DEFAULT),
        to_xstate_value(&shallow)
    );
}

#[cfg(feature = "xstate")]
#[test]
fn to_xstate_with_refuses_clashing_targets_at_every_depth_it_admits() {
    // A compound state and a state far below it: XState enters both, so the
    // writer refuses the pair in either order, however deep the lower state
    // lies under the depth limit it is given. The lower state is final.
    for depth_of in [10, 70, 100] {
        let lower = format!("s{depth_of}");
        let deepest = State::final_state(lower.as_str());
        for targets in [["s1", lower.as_str()], [lower.as_str(), "s1"]] {
            let mut q = State::atomic("q");
            let mut go = Transition::new("GO", targets[0]);
            go.targets.push(targets[1].into());
            q.transitions.push(go);
            let chart = chain_beside(depth_of, q, deepest.clone());
            let error =
                scxml::xstate::to_xstate_with(&chart, depth(100)).expect_err("the targets clash");
            assert!(
                matches!(gap_of(&error), Some(scxml::XStateGap::TargetSet { first, second }) if first == "s1" && *second == lower),
                "{depth_of}: {error:?}"
            );
        }
        let mut q = State::atomic("q");
        q.transitions.push(Transition::new("GO", lower.as_str()));
        let chart = chain_beside(depth_of, q, deepest);
        let written = scxml::xstate::to_xstate_with(&chart, depth(100));
        assert!(written.is_ok(), "{depth_of}: {written:?}");
    }
}

#[cfg(feature = "xstate")]
#[test]
fn to_xstate_with_refuses_overlapping_descriptors_below_a_deep_parallel_state() {
    // A descriptor in a region of a parallel state that matches an event
    // the parallel state's own descriptor matches: the writer refuses it
    // however deep the parallel state lies under the depth limit it is
    // given. The top-level state `q` and the parallel state lead to each
    // other.
    let parallel = |depth_of: usize, inner: &str| {
        let mut a = State::atomic("a");
        a.transitions.push(Transition::new(inner, "b"));
        let r1 = State::compound("r1", "a", vec![a, State::atomic("b")]);
        let mut p = State::parallel(format!("s{depth_of}"), vec![r1, State::atomic("r2")]);
        p.transitions.push(Transition::new("GO", "q"));
        p
    };
    for depth_of in [10, 70, 98] {
        let mut q = State::atomic("q");
        q.transitions
            .push(Transition::new("ENTER", format!("s{depth_of}")));
        let chart = chain_beside(depth_of, q.clone(), parallel(depth_of, "GO"));
        let error =
            scxml::xstate::to_xstate_with(&chart, depth(100)).expect_err("the descriptors overlap");
        assert!(
            matches!(gap_of(&error), Some(scxml::XStateGap::MatchOrder { first, second }) if first == "GO" && second == "GO"),
            "{depth_of}: {error:?}"
        );
        let chart = chain_beside(depth_of, q, parallel(depth_of, "STEP"));
        let written = scxml::xstate::to_xstate_with(&chart, depth(100));
        assert!(written.is_ok(), "{depth_of}: {written:?}");
    }
}

#[cfg(feature = "xstate")]
#[test]
fn to_xstate_with_keeps_the_domain_of_a_transition_below_a_deep_parallel_state() {
    // A deep history state `h` of `s1`, and below `s1` a parallel state at
    // `depth_of` whose region holds `x`, with a transition into `h`: from
    // inside the history state's parent, so the domain reaches the parallel
    // state, which XState does not exit and enter as SCXML does.
    for depth_of in [10, 70] {
        let mut x = State::atomic("x");
        x.transitions.push(Transition::new("GO", "h"));
        let r1 = State::compound("r1", "x", vec![x]);
        let r2 = State::compound("r2", "y", vec![State::atomic("y")]);
        let mut state = State::parallel(format!("s{depth_of}"), vec![r1, r2]);
        for i in (2..depth_of).rev() {
            let initial = state.id.clone();
            state = State::compound(format!("s{i}"), initial, vec![state]);
        }
        let mut h = State::history("h", scxml::model::HistoryKind::Deep);
        h.transitions.push(Transition {
            event: None,
            ..Transition::new("", "s2")
        });
        let s1 = State::compound("s1", "s2", vec![h, state]);
        let s0 = State::compound("s0", "s1", vec![s1]);
        let chart = Statechart::new("s0", vec![s0]);
        let error = scxml::xstate::to_xstate_with(&chart, depth(100))
            .expect_err("the domain is the parallel state");
        let parallel = format!("s{depth_of}");
        assert!(
            matches!(gap_of(&error), Some(scxml::XStateGap::Domain { domain }) if *domain == parallel),
            "{depth_of}: {error:?}"
        );
    }
}

#[cfg(feature = "xstate")]
#[test]
fn to_xstate_with_bounds_a_data_value_by_the_nesting_its_reader_reads() {
    use scxml::model::DataItem;
    use scxml::sanitize::InputLimits;
    use scxml::xstate::{parse_xstate_with, to_xstate, to_xstate_with};

    // A value nested `levels` levels of arrays deep, in a data item of a
    // one-state chart.
    let holding = |levels: usize| {
        let value = format!("{}1{}", "[".repeat(levels), "]".repeat(levels));
        let mut chart = Statechart::new("a", vec![State::atomic("a")]);
        chart.datamodel.items.push(DataItem::with_expr("v", value));
        chart
    };
    let refused = |result: scxml::Result<String>| {
        let error = result.expect_err("the value nests too deep");
        assert!(
            matches!(gap_of(&error), Some(scxml::XStateGap::DataValue { id }) if id == "v"),
            "{error:?}"
        );
    };

    // The reader at depth 20 reads 212 levels of arrays and objects, and the
    // value lies below the machine and its context.
    let room = 2 * 20 + 172 - 2;
    let limits = InputLimits::default().with_max_depth(depth(20));
    let chart = holding(room);
    let text = to_xstate_with(&chart, depth(20)).expect("the value fits its reader");
    let (read, _) = parse_xstate_with(&text, &limits).expect("read back at its depth");
    assert_eq!(read, chart);
    refused(to_xstate_with(&holding(room + 1), depth(20)));

    // At the default depth the bound is 298 levels, as the plain form's.
    let room = 2 * DEFAULT_MAX_DEPTH + 172 - 2;
    assert_eq!(room, 298);
    assert!(to_xstate_with(&holding(room), Depth::DEFAULT).is_ok());
    assert!(to_xstate(&holding(room)).is_ok());
    refused(to_xstate_with(&holding(room + 1), Depth::DEFAULT));
    refused(to_xstate(&holding(room + 1)));
}

#[cfg(feature = "interpret")]
#[test]
fn the_simulator_runs_a_chart_to_the_depth_it_is_given() {
    use scxml::interpret::guards_by_text;
    use scxml::simulate::Simulator;

    // `l0` to `l100`, and beside `l100` its sibling `m100`, which `go`
    // leads to.
    let mut chart = chain(100);
    let mut parent = &mut chart.states[0];
    while parent.children[0].children.len() == 1 {
        parent = &mut parent.children[0];
    }
    let deepest = &mut parent.children[0];
    deepest.transitions[0] = Transition::new("go", "m100");
    assert_eq!(deepest.id, "l100");
    parent.children.push(State::atomic("m100"));
    let guards = || guards_by_text(|_| true, |_| true);

    let refused = Simulator::try_new(&chart, guards()).map(|_| ());
    assert_eq!(refused, Err(too_deep(65, DEFAULT_MAX_DEPTH)));

    let mut sim =
        Simulator::try_new_with(&chart, depth(100), guards()).expect("it starts at its depth");
    assert_eq!(sim.state(), "l100");
    assert_eq!(sim.send("go").map(str::to_string), Ok("m100".to_string()));
    assert_eq!(sim.configuration().active.len(), 101);

    let mut short = Simulator::new_with(&chart, depth(99), guards());
    assert_eq!(short.send("go").map(|_| ()), Err(too_deep(100, 99)));
    let refused = Simulator::try_new_with(&chart, depth(99), guards()).map(|_| ());
    assert_eq!(refused, Err(too_deep(100, 99)));
}

/// `MAX_ACTION_DEPTH` levels of `<if>`, each holding the next in an
/// `<elseif>` branch, around a custom action named `leaf`. The innermost
/// action raises no event, which the simulator would leave to its caller.
fn else_if_tree(leaf: &str) -> Action {
    let mut action = Action::custom(leaf);
    for _ in 0..scxml::MAX_ACTION_DEPTH {
        action = Action {
            kind: ActionKind::If {
                cond: "c".into(),
                actions: Vec::new(),
                else_ifs: vec![scxml::model::ElseIf {
                    cond: "d".into(),
                    actions: vec![action],
                }],
                else_actions: None,
            },
        };
    }
    action
}

/// States `s0` to `s{last}`, each the child of the one before; the deepest
/// and the one at `DEFAULT_MAX_DEPTH` hold an else-if tree in their entry
/// actions, and the deepest has a transition to the top one.
fn ceiling_chart(last: usize) -> Statechart {
    let mut state = State::atomic(format!("s{last}"));
    state.on_entry.push(else_if_tree("deepest"));
    state.transitions.push(Transition::new("go", "s0"));
    for i in (0..last).rev() {
        let child = state.id.clone();
        let mut parent = State::compound(format!("s{i}"), child, vec![state]);
        if i == DEFAULT_MAX_DEPTH {
            parent.on_entry.push(else_if_tree("shallow"));
        }
        state = parent;
    }
    Statechart::new("s0", vec![state])
}

/// The stack the depth forms are measured on: 2 MiB, the default of a
/// spawned thread.
const SMALL_STACK: usize = 2 * 1024 * 1024;

#[test]
fn every_depth_form_returns_at_the_ceiling_on_a_small_stack() {
    let (done, finished) = std::sync::mpsc::channel();
    let started = std::time::Instant::now();
    let worker = std::thread::Builder::new()
        .name("depth-forms".into())
        .stack_size(SMALL_STACK)
        .spawn(move || {
            let ceiling = Depth::new(Depth::CEILING).expect("the ceiling is a depth");
            let chart = ceiling_chart(Depth::CEILING);
            let mut returned = Vec::new();
            assert_eq!(validate_with(&chart, ceiling), Ok(()));
            returned.push("validate_with");
            assert_eq!(validate_all_with(&chart, ceiling), Vec::new());
            returned.push("validate_all_with");
            let report = validate_report_with(&chart, None, ceiling);
            assert!(report.valid && report.ir_fingerprint.is_some());
            returned.push("validate_report_with");
            let text = xml::to_xml_with(&chart, ceiling).expect("written at the ceiling");
            returned.push("to_xml_with");
            let mut out = String::new();
            assert_eq!(xml::write_xml_with(&chart, &mut out, ceiling), Ok(()));
            assert_eq!(out, text);
            returned.push("write_xml_with");
            #[cfg(feature = "xstate")]
            {
                // The XState forms also take the deepest data value they
                // admit at the ceiling, nested as far below `context` as
                // their reader reads there.
                let room = 2 * Depth::CEILING + 172 - 2;
                assert_eq!(room, 426);
                let mut chart = chart.clone();
                let value = format!("{}1{}", "[".repeat(room), "]".repeat(room));
                chart
                    .datamodel
                    .items
                    .push(scxml::model::DataItem::with_expr("v", value));
                let text =
                    scxml::xstate::to_xstate_with(&chart, ceiling).expect("written at the ceiling");
                returned.push("to_xstate_with");
                let value = scxml::xstate::to_xstate_value_with(&chart, ceiling)
                    .expect("written at the ceiling");
                let mut nested = &value["context"]["v"];
                let mut levels = 0;
                while let Some([inner]) = nested.as_array().map(Vec::as_slice) {
                    levels += 1;
                    nested = inner;
                }
                assert_eq!((levels, nested), (room, &serde_json::json!(1)));
                // The value orders the keys of an object by name, so it is
                // compared with the text by the length it prints to.
                let printed = serde_json::to_string_pretty(&value).expect("printed");
                assert_eq!(printed.len(), text.len());
                returned.push("to_xstate_value_with");
            }
            #[cfg(feature = "interpret")]
            {
                let guards = scxml::interpret::guards_by_text(|_| true, |_| true);
                let sim = scxml::simulate::Simulator::try_new_with(&chart, ceiling, guards)
                    .expect("it starts at the ceiling");
                assert_eq!(sim.state(), format!("s{}", Depth::CEILING));
                returned.push("Simulator::try_new_with");
            }
            let _ = done.send(returned);
        })
        .expect("a thread");
    let returned = finished
        .recv_timeout(std::time::Duration::from_secs(60))
        .expect("every depth form returns on a 2 MiB stack within 60 s");
    println!(
        "the depth forms returned at the ceiling in {:?}: {returned:?}",
        started.elapsed()
    );
    assert!(worker.join().is_ok());
    assert!(returned.len() >= 5, "{returned:?}");
}

#[test]
fn the_plain_forms_keep_the_default_depth() {
    let json = |report: &scxml::ValidationReport| serde_json::to_value(report).expect("JSON");
    for chart in [chain(DEFAULT_MAX_DEPTH), chain(DEFAULT_MAX_DEPTH + 1)] {
        let at = Depth::DEFAULT;
        assert_eq!(validate_with(&chart, at), validate(&chart));
        assert_eq!(validate_all_with(&chart, at), validate_all(&chart));
        assert_eq!(
            json(&validate_report_with(&chart, None, at)),
            json(&validate_report(&chart))
        );
        let hash = Some("ab".repeat(32));
        assert_eq!(
            json(&validate_report_with(&chart, hash.clone(), at)),
            json(&validate_report_with_hash(&chart, hash))
        );
        assert_eq!(
            validate_structure_with(&chart, at),
            validate_structure(&chart)
        );
        assert_eq!(
            collect_structural_errors_with(&chart, at),
            collect_structural_errors(&chart)
        );
        assert_eq!(xml::to_xml_with(&chart, at), xml::to_xml(&chart));
        let (mut with, mut plain) = (String::new(), String::new());
        assert_eq!(
            xml::write_xml_with(&chart, &mut with, at),
            xml::write_xml(&chart, &mut plain)
        );
        assert_eq!(with, plain);
        #[cfg(feature = "xstate")]
        {
            use scxml::xstate::{to_xstate, to_xstate_value, to_xstate_value_with, to_xstate_with};
            assert_eq!(to_xstate_with(&chart, at), to_xstate(&chart));
            assert_eq!(to_xstate_value_with(&chart, at), to_xstate_value(&chart));
        }
        #[cfg(feature = "interpret")]
        {
            use scxml::interpret::guards_by_text;
            use scxml::simulate::Simulator;
            let state = |sim: Simulator| sim.state().to_string();
            let with = Simulator::try_new_with(&chart, at, guards_by_text(|_| true, |_| true));
            let plain = Simulator::try_new(&chart, guards_by_text(|_| true, |_| true));
            assert_eq!(with.map(state), plain.map(state));
            let mut with = Simulator::new_with(&chart, at, guards_by_text(|_| true, |_| true));
            let mut plain = Simulator::new(&chart, guards_by_text(|_| true, |_| true));
            assert_eq!(
                with.send("go").map(str::to_string),
                plain.send("go").map(str::to_string)
            );
            assert_eq!(with.state(), plain.state());
        }
    }
}

#[test]
fn dot_and_mermaid_draw_every_level() {
    let chart = chain_past_the_limit();
    let at = format!("l{DEFAULT_MAX_DEPTH}");
    let past = format!("l{}", DEFAULT_MAX_DEPTH + 1);
    let dot = dot::to_dot(&chart);
    // The cluster of the state at the limit, indented by its depth, holds
    // the state below it and its edge to itself.
    let cluster = format!(
        "\n{}subgraph \"cluster_{at}\" {{\n",
        indent_of(DEFAULT_MAX_DEPTH)
    );
    assert!(dot.contains(&cluster), "{dot}");
    let node = format!("\n{}\"{past}\" [shape", indent_of(DEFAULT_MAX_DEPTH + 1));
    assert!(dot.contains(&node), "{dot}");
    let edge = format!(
        "\n{}\"{past}\" -> \"{past}\" [label=\"go\"];\n",
        indent_of(DEFAULT_MAX_DEPTH + 1)
    );
    assert!(dot.contains(&edge), "{dot}");
    assert!(dot.contains(&format!("\"{at}\\i\" -> \"{past}\"")), "{dot}");

    // The state at the limit has a block, which declares the state below it
    // and holds its default marker and its edge to itself.
    let diagram = mermaid::to_mermaid(&chart);
    assert_no_empty_mermaid_block(&diagram);
    let header = format!("state {at} {{");
    let marker = format!("[*] --> {past}");
    let edge = format!("{past} --> {past} : go");
    let block = indented(&[
        (DEFAULT_MAX_DEPTH, header.as_str()),
        (DEFAULT_MAX_DEPTH + 1, past.as_str()),
        (DEFAULT_MAX_DEPTH + 1, marker.as_str()),
        (DEFAULT_MAX_DEPTH + 1, edge.as_str()),
        (DEFAULT_MAX_DEPTH, "}"),
    ]);
    assert!(diagram.contains(&block), "{diagram}");
}

#[test]
fn mermaid_declares_a_deep_state_in_the_block_of_its_parent() {
    // q stands at the limit and "x y" below it.
    let mut a = State::atomic("a");
    a.transitions.push(Transition::new("go", "x y"));
    let q = State::compound("q", "x y", vec![State::atomic("x y")]);
    let p = State::compound("p", "q", vec![q]);
    let chart = Statechart::new("a", vec![a, below_padding(DEFAULT_MAX_DEPTH - 1, p)]);

    let diagram = mermaid::to_mermaid(&chart);
    assert_no_empty_mermaid_block(&diagram);
    // q, at the limit, has a block that declares "x y" under its alias.
    let p_depth = DEFAULT_MAX_DEPTH - 1;
    let block = indented(&[
        (p_depth, "state p {"),
        (p_depth + 1, "state q {"),
        (p_depth + 2, "state \"x y\" as s0"),
        (p_depth + 2, "[*] --> s0"),
        (p_depth + 1, "}"),
        (p_depth + 1, "[*] --> q"),
        (p_depth, "}"),
    ]);
    assert!(diagram.contains(&block), "{diagram}");
    // Every alias is declared before its first use.
    let mut declared: Vec<&str> = Vec::new();
    let is_alias = |t: &str| {
        t.strip_prefix('s')
            .is_some_and(|n| n.parse::<usize>().is_ok())
    };
    for line in diagram.lines() {
        if let Some((_, ident)) = line
            .trim()
            .strip_prefix("state \"")
            .and_then(|rest| rest.rsplit_once("\" as "))
        {
            declared.push(ident);
            continue;
        }
        for token in line.split_whitespace().filter(|t| is_alias(t)) {
            assert!(
                declared.contains(&token),
                "{token} is used before it is declared\n{diagram}"
            );
        }
    }
    assert!(diagram.contains("\n  a --> s0 : go\n"), "{diagram}");

    let dot = dot::to_dot(&chart);
    assert!(dot.contains("\"a\" -> \"x y\""), "{dot}");
    assert!(dot.contains("\"q\\i\" -> \"x y\""), "{dot}");
}

/// The Mermaid text of a chain of padding blocks `pad0` to `pad{levels - 1}`
/// around the lines `inner`, whose depths count from `levels` (the depth of
/// the innermost block's child) and which end with the default marker of the
/// innermost block.
fn padded(levels: usize, inner: &[(usize, &str)]) -> String {
    let opening: Vec<String> = (0..levels).map(|d| format!("state pad{d} {{")).collect();
    let markers: Vec<String> = (0..levels).map(|d| format!("[*] --> pad{d}")).collect();
    let mut lines: Vec<(usize, &str)> = opening
        .iter()
        .enumerate()
        .map(|(depth, line)| (depth, line.as_str()))
        .collect();
    lines.extend(inner.iter().map(|&(depth, text)| (levels + depth, text)));
    for (depth, marker) in markers.iter().enumerate().rev() {
        lines.push((depth, "}"));
        lines.push((depth, marker.as_str()));
    }
    format!("stateDiagram-v2\n{}", indented(&lines))
}

#[test]
fn mermaid_draws_a_parallel_state_at_any_depth_with_its_regions() {
    let regions = || vec![State::atomic("r1"), State::atomic("r2")];
    // A parallel state at the limit.
    let chart = Statechart::new(
        "pad0",
        vec![below_padding(
            DEFAULT_MAX_DEPTH,
            State::parallel("p", regions()),
        )],
    );
    // A parallel state with an id that needs an alias, at the limit.
    let nested = Statechart::new(
        "pad0",
        vec![below_padding(
            DEFAULT_MAX_DEPTH - 1,
            State::compound("top", "a*b", vec![State::parallel("a*b", regions())]),
        )],
    );

    let diagram = mermaid::to_mermaid(&chart);
    assert_no_empty_mermaid_block(&diagram);
    assert_eq!(
        diagram,
        padded(
            DEFAULT_MAX_DEPTH,
            &[
                (0, "state p {"),
                (1, "r1"),
                (1, "--"),
                (1, "r2"),
                (0, "}"),
                (0, "[*] --> p"),
            ]
        ),
        "{diagram}"
    );

    let diagram = mermaid::to_mermaid(&nested);
    assert_no_empty_mermaid_block(&diagram);
    // The label of a state drawn with a block is written as the title of a
    // block, with codes.
    assert_eq!(
        diagram,
        padded(
            DEFAULT_MAX_DEPTH - 1,
            &[
                (0, "state top {"),
                (1, "state \"a#42;b\" as s0"),
                (1, "state s0 {"),
                (2, "r1"),
                (2, "--"),
                (2, "r2"),
                (1, "}"),
                (1, "[*] --> s0"),
                (0, "}"),
                (0, "[*] --> top"),
            ]
        ),
        "{diagram}"
    );
}

/// A chart five state levels deep, `l0` (depth 0) to `l4`, built through
/// the builder: every level but the deepest a compound state, and each
/// level with one transition and one entry action.
fn five_levels() -> Statechart {
    fn level(c: &mut scxml::builder::CompoundBuilder, i: usize) {
        let next = format!("l{}", i + 1);
        c.on_event(format!("go{i}"), next.as_str());
        c.on_entry(Action::raise(format!("in{i}")));
        if i + 1 < 4 {
            c.compound(next.as_str(), format!("l{}", i + 2), |c| level(c, i + 1));
        } else {
            c.state(next.as_str(), |s| {
                s.on_event("go4", "l0");
                s.on_entry(Action::raise("in4"));
            });
        }
    }
    scxml::builder::StatechartBuilder::new("l0")
        .compound("l0", "l1", |c| level(c, 0))
        .build()
}

#[test]
fn a_five_level_chart_comes_back_complete_from_every_walker() {
    let chart = five_levels();
    let ids: Vec<String> = (0..5).map(|i| format!("l{i}")).collect();

    let text = xml::to_xml(&chart).expect("the writer accepts the chart");
    assert_eq!(scxml::parse_xml(&text).as_ref(), Ok(&chart));
    let dot = dot::to_dot(&chart);
    let diagram = mermaid::to_mermaid(&chart);
    for (i, id) in ids.iter().enumerate() {
        assert!(text.contains(&format!("id=\"{id}\"")), "{id}\n{text}");
        assert!(text.contains(&format!("event=\"go{i}\"")), "{id}\n{text}");
        assert!(dot.contains(&format!("\"{id}")), "{id}\n{dot}");
        assert!(dot.contains(&format!("label=\"go{i}\"")), "{id}\n{dot}");
        assert!(diagram.contains(&format!(" : go{i}\n")), "{id}\n{diagram}");
        assert!(
            diagram
                .lines()
                .any(|l| l.trim() == id.as_str() || l.trim() == format!("state {id} {{")),
            "{id}\n{diagram}"
        );
    }

    let (states, transitions) = scxml::flatten(&chart);
    let flat: Vec<(&str, u32)> = states.iter().map(|s| (s.id.as_str(), s.depth)).collect();
    let expected: Vec<(&str, u32)> = ids
        .iter()
        .zip(0..)
        .map(|(id, d)| (id.as_str(), d))
        .collect();
    assert_eq!(flat, expected);
    assert_eq!(transitions.len(), 5);

    let stats = scxml::stats(&chart);
    assert_eq!(stats.total_states, 5);
    assert_eq!(stats.max_depth, 4);
    assert_eq!(stats.total_transitions, 5);
    assert_eq!(stats.total_actions, 5);

    assert!(scxml::diff::diff(&chart, &chart.clone()).is_empty());
    let index = StateIndex::new(&chart);
    assert_eq!(index.state_count(), 5);
    for (i, id) in ids.iter().enumerate() {
        assert!(index.contains(id), "{id}");
        let parent = i.checked_sub(1).map(|p| ids[p].as_str());
        assert_eq!(index.parent(id), parent, "{id}");
    }
}

/// A chain of `levels` states built from the inside out, `s0` (depth 0) to
/// the deepest, each with an entry action and a transition to `s0`.
fn deep_chain(levels: usize) -> Statechart {
    let mut state = State::atomic(format!("s{}", levels - 1));
    state.on_entry.push(Action::raise("in"));
    state.transitions.push(Transition::new("up", "s0"));
    for i in (0..levels - 1).rev() {
        let child = state.id.clone();
        let mut parent = State::compound(format!("s{i}"), child, vec![state]);
        parent.on_entry.push(Action::raise("in"));
        parent.transitions.push(Transition::new("up", "s0"));
        state = parent;
    }
    Statechart::new("s0", vec![state])
}

#[test]
fn walkers_do_not_recurse_on_a_deep_chain() {
    const LEVELS: usize = 100_000;
    let finished = std::thread::Builder::new()
        .name("deep-walkers".into())
        .stack_size(256 * 1024)
        .spawn(|| {
            let chart = deep_chain(LEVELS);
            let deepest = format!("s{}", LEVELS - 1);

            assert_eq!(StateIndex::new(&chart).state_count(), LEVELS);
            let index = StateIndex::try_new(&chart).expect("no id repeats");
            assert_eq!(index.state_count(), LEVELS);
            assert_eq!(
                index.parent(&deepest),
                Some(format!("s{}", LEVELS - 2).as_str())
            );

            let (states, transitions) = scxml::flatten(&chart);
            assert_eq!(states.len(), LEVELS);
            assert!(states.iter().zip(0..).all(|(s, d)| s.depth == d));
            assert_eq!(transitions.len(), LEVELS);

            let stats = scxml::stats(&chart);
            assert_eq!(stats.total_states, LEVELS);
            assert_eq!(stats.max_depth, LEVELS - 1);
            assert_eq!(stats.total_actions, LEVELS);

            let same = deep_chain(LEVELS);
            assert!(scxml::diff::diff(&chart, &same).is_empty());

            assert!(dot::to_dot(&chart).contains(&format!("\"{deepest}\"")));
            assert!(mermaid::to_mermaid(&chart).contains(&deepest));
            assert!(matches!(
                xml::to_xml(&chart),
                Err(ScxmlError::DepthLimitExceeded { limit, .. }) if limit == DEFAULT_MAX_DEPTH
            ));
            // The walk of the chart sees the same levels.
            let entered = chart
                .walk()
                .filter(|v| matches!(v, Visit::Enter { .. }))
                .count();
            assert_eq!(entered, LEVELS);
        })
        .expect("a thread")
        .join();
    assert!(finished.is_ok(), "a walker failed on a 256 KiB stack");
}
