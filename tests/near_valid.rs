//! `diagnose` and `parse_xml_located` on documents that are valid or nearly
//! so (`common/near_xml.rs`), and on damaged charts of the repository
//! (`common/damaged.rs`). The case count comes from `PROPTEST_CASES` (256 when
//! unset).

#[path = "common/damaged.rs"]
mod damaged;
#[path = "common/near_xml.rs"]
mod near_xml;

use std::collections::BTreeSet;
use std::ops::Range;

use damaged::arb_damaged;
use near_xml::arb_near_xml;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::TestRunner;
use scxml::sanitize::InputLimits;
use scxml::validate::{diagnose, warnings};
use scxml::{
    Depth, Field, Located, Position, ScxmlError, Span, SpanTable, State, StateId, Statechart,
    TransitionId, XmlOptions, parse_xml_located, parse_xml_with, validate_all_with,
};

/// The line and column of `offset`, counted from the text.
fn counted(text: &str, offset: usize) -> Position {
    let before = &text[..offset];
    let line = before.rsplit('\n').next().unwrap_or_default();
    Position {
        offset,
        line: 1 + before.matches('\n').count(),
        column: 1 + line.chars().count(),
    }
}

/// `span` lies on borders of characters of `text`, and its lines and columns
/// are those counted from the text.
fn in_text(text: &str, span: Span, what: &str) -> Result<(), TestCaseError> {
    prop_assert!(text.get(span.range()).is_some(), "{what}: {span:?}");
    prop_assert_eq!(span.start(), counted(text, span.offset), "{}", what);
    prop_assert_eq!(span.end, counted(text, span.end.offset), "{}", what);
    Ok(())
}

fn trimmed(text: &str) -> &str {
    text.trim_matches([' ', '\t', '\r', '\n'])
}

/// `written` with its references to characters replaced and the white space
/// around it left out, as the reader reads an id.
fn read_as(written: &str) -> String {
    let mut out = String::new();
    let mut rest = written;
    while let Some(at) = rest.find('&') {
        out.push_str(&rest[..at]);
        let (name, after) = rest[at + 1..].split_once(';').unwrap_or(("", ""));
        out.push(match name {
            "lt" => '<',
            "gt" => '>',
            "amp" => '&',
            "apos" => '\'',
            "quot" => '"',
            _ => {
                let code = match name.strip_prefix("#x") {
                    Some(hex) => u32::from_str_radix(hex, 16),
                    None => name.trim_start_matches('#').parse(),
                };
                code.ok().and_then(char::from_u32).unwrap_or('\u{fffd}')
            }
        });
        rest = after;
    }
    out.push_str(rest);
    trimmed(&out).to_string()
}

/// Whether `written` is the text `read`. The reader keeps a value as it is
/// written when one of its references names nothing.
fn stands_for(written: &str, read: &str) -> bool {
    // White space in an attribute is read as spaces.
    let words = |text: &str| -> Vec<String> {
        let parts = text.split([' ', '\t', '\r', '\n']);
        parts
            .filter(|part| !part.is_empty())
            .map(str::to_string)
            .collect()
    };
    let read = words(read);
    words(&read_as(written)) == read || words(written) == read
}

/// The text at the place of `error` is the one the error names, and the
/// place is in the state it names.
fn is_about(
    xml: &str,
    error: &Located<ScxmlError>,
    chart: Option<&Statechart>,
    spans: &SpanTable,
) -> Result<(), TestCaseError> {
    use ScxmlError as E;
    let written = &xml[error.span.range()];
    let what = format!("{error:?} at {written:?}");
    match &error.item {
        E::UnknownTarget { target: id, .. }
        | E::UnknownInitial { initial: id, .. }
        | E::InitialNotDescendant { initial: id, .. }
        | E::InternalTargetNotDescendant { target: id, .. }
        | E::HistoryTargetOutsideParent { target: id, .. }
        | E::DuplicateStateId { id, .. }
        | E::IllegalInitialSet { second: id, .. }
        | E::IllegalTargetSet { second: id, .. } => prop_assert!(stands_for(written, id), "{what}"),
        // One about the name of an extension points at the whole attribute.
        E::UnsafeIdentifier { id, context, .. }
            if !trimmed(id).is_empty() && *context != Field::ExtensionName =>
        {
            prop_assert!(stands_for(written, trimmed(id)), "{what}");
        }
        E::InvalidDelay { delay, .. } if !delay.is_empty() => {
            prop_assert!(stands_for(written, trimmed(delay)), "{what}");
        }
        E::UnexpectedAttribute { attribute, .. } => {
            prop_assert_eq!(
                written.split(':').next_back(),
                attribute.split(':').next_back(),
                "{}",
                what
            );
        }
        E::UnexpectedElement { element, .. } => {
            prop_assert!(written.starts_with(&format!("<{element}")), "{what}");
        }
        _ => {}
    }
    let state = match &error.item {
        E::UnknownTarget { state, .. }
        | E::UnknownInitial { state, .. }
        | E::InitialNotDescendant { state, .. }
        | E::IllegalTargetSet { state, .. }
        | E::FinalInParallel { state, .. }
        | E::ContentNotAllowed { state, .. }
        | E::InvalidDelay { state, .. }
        | E::EmptyEventDescriptor { state, .. }
        | E::InternalTargetNotDescendant { state, .. }
        | E::ConflictingTransitions { state, .. }
        | E::HistoryTargetOutsideParent { state, .. }
        | E::BlankIfCondition { state, .. }
        | E::DuplicateStateId { id: state, .. }
        | E::FinalHasTransitions(state)
        | E::CompoundNoInitial(state)
        | E::ParallelWithoutRegion(state)
        | E::HistoryHasActions(state)
        | E::HistorySeveralTransitions(state)
        | E::HistoryTransitionConditional(state)
        | E::HistoryTransitionWithoutTarget(state)
        | E::Unreachable(state)
        | E::Deadlock(state) => state,
        _ => return Ok(()),
    };
    let at = spans.state_at(error.span.offset);
    let states: Vec<_> = chart
        .into_iter()
        .flat_map(Statechart::iter_all_states)
        .collect();
    let id = at
        .and_then(|at| states.get(at.index()))
        .map(|state| state.id.as_str());
    prop_assert_eq!(id, Some(state.as_str()), "{}", what);
    Ok(())
}

/// The elements of the states stand in each other as the states do, one after
/// the other, and `state_at` gives the innermost one around a place.
fn nested(xml: &str, chart: &Statechart, spans: &SpanTable) -> Result<(), TestCaseError> {
    fn walk(
        states: &[State],
        around: Range<usize>,
        spans: &SpanTable,
        elements: &mut Vec<Range<usize>>,
    ) -> Result<(), TestCaseError> {
        let mut from = around.start;
        for state in states {
            let id = StateId::new(elements.len() as u32);
            let own = spans
                .state_element(id)
                .expect("a state has an element")
                .range();
            prop_assert!(
                from <= own.start && own.end <= around.end,
                "{id:?} {own:?} {around:?}"
            );
            from = own.end;
            elements.push(own.clone());
            walk(&state.children, own, spans, elements)?;
        }
        Ok(())
    }
    let mut elements = Vec::new();
    walk(&chart.states, 0..xml.len(), spans, &mut elements)?;
    for edge in elements.iter().flat_map(|own| [own.start, own.end]) {
        for at in edge.saturating_sub(1)..=edge + 1 {
            let innermost = elements.iter().rposition(|own| own.contains(&at));
            prop_assert_eq!(
                spans.state_at(at).map(StateId::index),
                innermost,
                "at {}",
                at
            );
        }
    }
    Ok(())
}

/// The references the table lists of a chart that was read are the ids the
/// chart's lists hold.
fn every_reference(chart: &Statechart, spans: &SpanTable) -> Result<(), TestCaseError> {
    let mut held: Vec<&str> = chart.initial.iter().map(|id| id.as_str()).collect();
    for state in chart.iter_all_states() {
        held.extend(state.initial.iter().map(|id| id.as_str()));
        let targets = state.transitions.iter().flat_map(|t| &t.targets);
        held.extend(targets.map(|id| id.as_str()));
    }
    let mut listed: Vec<&str> = spans.references().map(|reference| reference.id).collect();
    held.sort_unstable();
    listed.sort_unstable();
    prop_assert_eq!(held, listed);
    Ok(())
}

/// Every range the table holds of `chart`.
fn table_in_text(xml: &str, chart: &Statechart, spans: &SpanTable) -> Result<(), TestCaseError> {
    in_text(xml, spans.chart().expect("the chart has a range"), "chart")?;
    nested(xml, chart, spans)?;
    let mut row = 0;
    for (index, state) in chart.iter_all_states().enumerate() {
        let id = StateId::new(index as u32);
        let tag = spans.state(id).expect("a state has a range");
        let element = spans.state_element(id).expect("a state has an element");
        in_text(xml, tag, "state")?;
        in_text(xml, element, "element")?;
        prop_assert_eq!(tag.offset, element.offset);
        prop_assert!(tag.end.offset <= element.end.offset, "{tag:?} {element:?}");
        prop_assert_eq!(spans.state_at(tag.offset), Some(id));
        if let Some(name) = spans.state_name(id) {
            in_text(xml, name, "name")?;
            let named = stands_for(&xml[name.range()], &state.id);
            prop_assert!(
                named || state.id.starts_with("_state"),
                "{name:?} {}",
                state.id
            );
            prop_assert!(
                tag.offset < name.offset && name.end.offset <= tag.end.offset,
                "{tag:?} {name:?}"
            );
        }
        if let Some(default) = spans.history_default(id) {
            in_text(xml, default, "history default")?;
        }
        for at in 0..state.transitions.len() {
            if spans.transition_of(id, at).is_some() {
                row += 1;
            }
        }
        let mut action = 0;
        while let Some(span) = spans.action(id, action) {
            in_text(xml, span, "action")?;
            action += 1;
        }
    }
    for index in 0..row {
        let span = spans.transition(TransitionId::new(index));
        in_text(xml, span.expect("a row has a range"), "transition")?;
    }
    for reference in spans.references() {
        in_text(xml, reference.span, "reference")?;
        prop_assert!(
            stands_for(&xml[reference.span.range()], reference.id),
            "{reference:?}"
        );
        prop_assert_eq!(spans.state_at(reference.span.offset), reference.state);
    }
    for (event, span) in spans.event_descriptors() {
        in_text(xml, span, "event descriptor")?;
        prop_assert!(stands_for(&xml[span.range()], event), "{event} {span:?}");
    }
    Ok(())
}

/// Limits that a small document passes one or two of.
fn arb_limits() -> impl Strategy<Value = InputLimits> {
    let low =
        |least: usize, most: usize| prop_oneof![2 => Just(None), 1 => (least..most).prop_map(Some)];
    (
        low(0, 900),
        low(0, 6),
        low(0, 5),
        low(0, 5),
        low(0, 6),
        low(0, 6),
        low(0, 3),
        low(0, 12),
    )
        .prop_map(
            |(bytes, states, depth, transitions, actions, targets, each, attribute)| {
                let mut limits = InputLimits::default();
                if let Some(most) = bytes {
                    limits = limits.with_max_input_bytes(most);
                }
                if let Some(most) = states {
                    limits = limits.with_max_states(most);
                }
                if let Some(most) = depth.and_then(Depth::new) {
                    limits = limits.with_max_depth(most);
                }
                if let Some(most) = transitions {
                    limits = limits.with_max_transitions(most);
                }
                if let Some(most) = actions {
                    limits = limits.with_max_actions(most);
                }
                if let Some(most) = targets {
                    limits = limits.with_max_targets(most);
                }
                if let Some(most) = each {
                    limits = limits.with_max_targets_per_transition(most);
                }
                if let Some(most) = attribute {
                    limits = limits.with_max_attribute_bytes(most);
                }
                limits
            },
        )
}

/// What holds of any text, read without limits, with the default ones and
/// with `limits`.
fn holds(xml: &str, limits: &InputLimits) -> Result<(), TestCaseError> {
    for options in [
        XmlOptions::default(),
        XmlOptions::untrusted(InputLimits::default()),
        XmlOptions::untrusted(limits.clone()),
        XmlOptions::default().with_limits(limits.clone()),
    ] {
        let found = diagnose(xml, &options);
        for error in &found.errors {
            in_text(xml, error.span, &format!("{:?}", error.item))?;
            is_about(xml, error, found.chart.as_ref(), &found.spans)?;
        }
        for warning in &found.warnings {
            in_text(xml, warning.span, &format!("{:?}", warning.item))?;
        }
        if let Some(chart) = &found.chart {
            table_in_text(xml, chart, &found.spans)?;
        }
        match parse_xml_located(xml, &options) {
            Ok(parsed) => {
                prop_assert!(found.complete);
                prop_assert_eq!(found.chart.as_ref(), Some(&parsed.chart));
                prop_assert_eq!(&found.spans, &parsed.spans);
                every_reference(&parsed.chart, &parsed.spans)?;
                let errors: Vec<ScxmlError> = found.errors.into_iter().map(|e| e.item).collect();
                let depth = options
                    .limits()
                    .map_or(Depth::DEFAULT, InputLimits::max_depth);
                prop_assert_eq!(errors, validate_all_with(&parsed.chart, depth));
                let mut listed = parsed.warnings.clone();
                listed.extend(warnings(&parsed.chart));
                let named: Vec<_> = found.warnings.into_iter().map(|w| w.item).collect();
                prop_assert_eq!(named, listed);
            }
            Err(refusal) => {
                prop_assert_eq!(found.errors.first(), Some(&*refusal));
                let bare = parse_xml_with(xml, &options).expect_err("it is refused");
                prop_assert_eq!(bare, refusal.item);
            }
        }
    }
    Ok(())
}

/// Whether the tag at `at` stands in a processing instruction, or in an
/// element whose content is no part of the chart and which has its end tag.
fn is_inline(xml: &str, at: usize) -> bool {
    let (before, after) = xml.split_at(at);
    let inside =
        |open: &str, end: &str| before.rfind(open) > before.rfind(end) && after.contains(end);
    inside("<?", "?>")
        || ["content", "data", "assign", "script", "p:q"]
            .iter()
            .any(|name| inside(&format!("<{name}"), &format!("</{name}>")))
}

/// The text of a chart with the line ends of its inline content, which is
/// kept as written, as line feeds.
fn inline_ends(chart: &str) -> String {
    let mut parts = chart.split("Inline(\"");
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let (content, rest) = part.split_once("\")").unwrap_or((part, ""));
        let content = content.replace("\\r\\n", "\\n").replace("\\r", "\\n");
        out.extend(["Inline(\"", &content, "\")", rest]);
    }
    out
}

/// Another way to write a document that XML reads as the same one: the other
/// quotes, more white space between the attributes and characters as
/// references, as `ways` says for one attribute after another. The content
/// that a chart keeps as written is left alone, and so are the declarations
/// of namespaces. `None` for a document that ends inside markup.
fn written_otherwise(xml: &str, ways: &[u8]) -> Option<String> {
    let is_space = |c: char| matches!(c, ' ' | '\t' | '\r' | '\n');
    let mut ways = ways.iter().cycle();
    let mut out = String::new();
    let mut rest = xml;
    // The element whose content is kept as written.
    let mut kept: Option<&str> = None;
    while let Some(at) = rest.find('<') {
        out.push_str(&rest[..at]);
        rest = &rest[at..];
        let ends = [("<!--", "-->"), ("<![", "]]>"), ("<?", "?>"), ("</", ">")];
        if let Some((open, end)) = ends.iter().find(|(open, _)| rest.starts_with(open)) {
            let (markup, after) = rest.split_at(rest.find(end)? + end.len());
            if *open == "</" && kept == Some(markup[2..markup.len() - 1].trim_end()) {
                kept = None;
            }
            out.push_str(markup);
            rest = after;
            continue;
        }
        let name = &rest[1..rest.find(|c| is_space(c) || c == '>' || c == '/')?];
        out.push_str(&rest[..=name.len()]);
        rest = &rest[name.len() + 1..];
        while let Some(quote) = rest.find(['"', '\'', '>']) {
            let (before, tail) = rest.split_at(quote);
            let mark = &tail[..1];
            if mark == ">" {
                break;
            }
            let value = &tail[1..=tail[1..].find(mark)?];
            rest = &tail[value.len() + 2..];
            let way = ways.next().copied().filter(|_| {
                kept.is_none() && !before.contains("xmlns") && !value.contains(['&', '\'', '"'])
            });
            let (space, mark) = match way {
                Some(1) => ("", if mark == "'" { "\"" } else { "'" }),
                Some(2) => ("\n\t", mark),
                _ => ("", mark),
            };
            out.push_str(&format!("{space}{before}{mark}"));
            match way {
                Some(way) if way > 2 => {
                    let at = usize::from(way) % value.chars().count().max(1);
                    for (i, c) in value.chars().enumerate() {
                        if i == at && !is_space(c) {
                            out.push_str(&format!("&#x{:x};", u32::from(c)));
                        } else {
                            out.push(c);
                        }
                    }
                }
                _ => out.push_str(value),
            }
            out.push_str(mark);
        }
        let end = rest.find('>')? + 1;
        let is_kept = name.contains(':') || ["content", "data", "assign", "script"].contains(&name);
        if is_kept && kept.is_none() && !rest[..end].ends_with("/>") {
            kept = Some(name);
        }
        out.push_str(&rest[..end]);
        rest = &rest[end..];
    }
    Some(out + rest)
}

proptest! {
    /// What is found in a document does not depend on how it is written.
    #[test]
    fn a_document_written_otherwise_has_the_same_findings(
        xml in prop_oneof![arb_near_xml(1), arb_damaged(".")],
        ways in prop::collection::vec(0..20u8, 1..12),
    ) {
        let options = XmlOptions::default();
        let one = diagnose(&xml, &options);
        // A document that is not well-formed has no other way to be written.
        if !one.complete || one.errors.iter().any(|e| matches!(e.item, ScxmlError::Xml(_))) {
            return Ok(());
        }
        let other = written_otherwise(&xml, &ways).expect("the markup ends");
        let two = diagnose(&other, &options);
        prop_assert_eq!(two.chart, one.chart);
        let items = |errors: Vec<Located<ScxmlError>>| -> Vec<ScxmlError> {
            errors.into_iter().map(|e| e.item).collect()
        };
        prop_assert_eq!(items(two.errors), items(one.errors), "{}", other);
        let items = |warnings: Vec<Located<scxml::Warning>>| -> Vec<scxml::Warning> {
            warnings.into_iter().map(|w| w.item).collect()
        };
        prop_assert_eq!(items(two.warnings), items(one.warnings), "{}", other);
    }

    /// The same on the charts of the repository, damaged.
    #[test]
    fn a_damaged_chart_is_diagnosed_where_it_is_wrong(
        xml in arb_damaged("."),
        limits in arb_limits(),
    ) {
        holds(&xml, &limits)?;
    }

    #[test]
    fn a_nearly_valid_document_is_diagnosed_where_it_is_wrong(
        xml in arb_near_xml(4),
        limits in arb_limits(),
    ) {
        holds(&xml, &limits)?;
    }

    /// A state whose tag stands in a document that is refused is not said to
    /// be missing: the fault that hides it from the reader is what is wrong.
    #[test]
    fn a_state_that_stands_in_a_damaged_document_is_not_said_to_be_missing(xml in arb_near_xml(1)) {
        let options = XmlOptions::default();
        if parse_xml_located(&xml, &options).is_ok() {
            return Ok(());
        }
        for error in diagnose(&xml, &options).errors {
            let (ScxmlError::UnknownTarget { target: id, .. }
            | ScxmlError::UnknownInitial { initial: id, .. }
            | ScxmlError::InvalidInitial(id)) = &error.item
            else {
                continue;
            };
            for tag in ["state", "parallel", "final", "history"] {
                let tag = format!("><{tag} id=\"{id}\"");
                let stands = xml.match_indices(&tag).any(|(at, _)| !is_inline(&xml, at));
                prop_assert!(!stands, "{error:?}");
            }
        }
    }

    /// XML reads a line end of any kind as a line feed.
    #[test]
    fn the_kind_of_line_end_changes_no_chart(xml in arb_near_xml(2)) {
        let bare = xml.replace("\r\n", "\n").replace('\r', "\n");
        for ends in ["\r\n", "\r"] {
            let other = bare.replace('\n', ends);
            let read = |xml: &str| parse_xml_with(xml, &XmlOptions::default()).map(|p| (inline_ends(&format!("{:?}", p.chart)), p.warnings));
            match (read(&bare), read(&other)) {
                (Ok(one), Ok(two)) => prop_assert_eq!(one, two),
                (Err(_), Err(_)) => {}
                (one, two) => prop_assert!(false, "{one:?} {two:?}"),
            }
        }
    }
}

/// The documents are of every kind the properties are about, on a fixed
/// seed.
#[test]
fn the_documents_are_read_and_refused_for_many_reasons() {
    let mut runner = TestRunner::deterministic();
    let strategy = arb_near_xml(4);
    let (mut read, mut valid) = (0, 0);
    let mut reasons = BTreeSet::new();
    let (mut marked, mut carriage, mut astral, mut combining, mut long) = (0, 0, 0, 0, 0);
    for _ in 0..2_000 {
        let tree = strategy.new_tree(&mut runner).expect("a document");
        let xml = tree.current();
        marked += usize::from(xml.starts_with('\u{feff}'));
        carriage += usize::from(xml.contains('\r'));
        astral += usize::from(xml.chars().any(|c| c.len_utf16() == 2));
        combining += usize::from(xml.contains('\u{301}'));
        long += usize::from(xml.lines().any(|line| line.len() > 1_000));
        let found = diagnose(&xml, &XmlOptions::default());
        read += usize::from(parse_xml_located(&xml, &XmlOptions::default()).is_ok());
        valid += usize::from(found.errors.is_empty());
        let named = found.errors.iter().map(|e| format!("{:?}", e.item));
        reasons.extend(named.filter_map(|name| Some(name.split([' ', '(']).next()?.to_string())));
    }
    let counts = [read, valid, marked, carriage, astral, combining, long];
    let least = [400, 10, 100, 400, 400, 200, 100];
    let enough = counts
        .iter()
        .zip(least)
        .all(|(count, least)| *count >= least);
    assert!(enough, "{counts:?}");
    assert!(read < 1_600, "{read}");
    assert!(reasons.len() >= 30, "{}: {reasons:?}", reasons.len());
}
