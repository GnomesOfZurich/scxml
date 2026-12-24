//! Every finding of an XML document in one list, each with its range.

use std::collections::{HashMap, HashSet};

use crate::error::{ScxmlError, Warning};
use crate::model::Statechart;
use crate::parse::xml::{
    Located, Lost, Place, Position, Recovered, Span, SpanTable, XmlOptions, read_on,
};

use super::{IdRule, PreOrder, Sink, WarningScan, run_all};

/// What [`diagnose`] finds in a document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnosis {
    /// The chart read. Where the reader refused a part, the chart lacks it
    /// or holds a default for it, so a chart with a refusal among `errors`
    /// is for looking at and not for use. `None` when a limit ended the
    /// reading, or when the document element is not `<scxml>`.
    pub chart: Option<Statechart>,
    /// Where the parts of `chart` stand in the document; empty without one.
    pub spans: SpanTable,
    /// The errors: the reader's in the order it met them, then those of
    /// [`validate_all_with`](super::validate_all_with) in its order.
    pub errors: Vec<Located<ScxmlError>>,
    /// The warnings: the reader's, then those of [`warnings`](super::warnings).
    pub warnings: Vec<Located<Warning>>,
    /// Whether every part of the document was read. When one was not, a rule
    /// about what the chart lacks (a state no transition reaches, a target
    /// that names a state of the part not read) reports nothing.
    pub complete: bool,
}

/// Reads `xml` with `options` and validates the chart, for a tool that shows
/// an author what is wrong and where: every error and every warning comes
/// with the range of the text it is about.
///
/// The rules are those of [`parse_xml_with`](crate::parse_xml_with) and of
/// [`validate_all_with`](super::validate_all_with) at the options' depth.
///
/// A refusal of the reader does not end the reading: it is recorded, and the
/// reader goes on with what follows, as a document that is being written
/// needs. An element left open ends where the next part of its state starts,
/// an end tag ends the nearest open element of its name, and a tag without
/// its `>` ends before the next `<`. The refusal that
/// [`parse_xml_located`](crate::parse_xml_located) returns is among the
/// errors. Where a rule finds fault with the text of a refusal again, the
/// refusal alone is listed. A limit of the options ends the reading, a state
/// id over 256 bytes among them, and so does the 1,000th refusal.
///
/// Unlike [`SpanTable::span_of`], which has only the error to go by, it
/// knows which state each rule was checking, so findings in two states with
/// one id, and findings that are equal to one another, are each at their
/// own place.
///
/// ```
/// use scxml::XmlOptions;
/// use scxml::validate::diagnose;
///
/// let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml">
///   <state id="a"><transition event="go" target="b"/></state>
///   <state id="a"><transition event="go" target="c"/></state>
/// </scxml>"#;
/// let found = diagnose(xml, &XmlOptions::default());
/// let at: Vec<&str> = found.errors.iter().map(|e| &xml[e.span.range()]).collect();
/// assert_eq!(at, ["a", "b", "c"]);
/// assert_eq!(found.errors[2].span.line, 3);
/// ```
pub fn diagnose(xml: &str, options: &XmlOptions) -> Diagnosis {
    let Recovered {
        parsed,
        refusals: mut errors,
        lost,
    } = read_on(xml, options);
    let Some(parsed) = parsed else {
        return Diagnosis {
            chart: None,
            spans: SpanTable::default(),
            errors,
            warnings: Vec::new(),
            complete: false,
        };
    };
    let order = order_under(&parsed.chart, options);
    // A part the reader refused is read as something else, or as it stands,
    // and a rule may find fault with that too.
    let refused: HashSet<(usize, usize)> = errors.iter().map(|e| bounds(e.span)).collect();
    let is_new = |span: Span| !refused.contains(&bounds(span));
    errors.extend(
        placed_errors(&parsed.chart, &order, &parsed.spans, options)
            .into_iter()
            .filter(|error| is_new(error.span) && has_ground(&error.item, &lost)),
    );
    let mut warnings = Vec::new();
    for (index, item) in parsed.warnings.into_iter().enumerate() {
        let span = or_chart(parsed.spans.warning(index), &parsed.spans);
        warnings.push(Located { item, span });
    }
    warnings.extend(placed_warnings(&order, &parsed.spans));
    warnings.retain(|warning| is_new(warning.span));
    Diagnosis {
        chart: Some(parsed.chart),
        spans: parsed.spans,
        errors,
        warnings,
        complete: !lost.parts,
    }
}

/// The states of `chart` in pre-order, for rules that stop at the limits of
/// `options`, if it has any.
pub(super) fn order_under<'a>(chart: &'a Statechart, options: &XmlOptions) -> PreOrder<'a> {
    let most = options.limits().map(|limits| limits.max_history_steps());
    PreOrder::new(chart).with_max_history_steps(most.unwrap_or(usize::MAX))
}

fn bounds(span: Span) -> (usize, usize) {
    (span.offset, span.end.offset)
}

/// Whether an error of a chart stands whatever `lost`, the parts of the
/// document the chart lacks, may hold. One that says something is missing
/// (a state of an id, a way into or out of a state, a child) does not.
fn has_ground(error: &ScxmlError, lost: &Lost) -> bool {
    use ScxmlError as E;
    // An id with a `&` is of a value kept as written, since a reference in it
    // names nothing.
    let unknown = |id: &str| !lost.unknown_id && !lost.ids.contains(id) && !id.contains('&');
    match error {
        E::Unreachable(_)
        | E::Deadlock(_)
        | E::CompoundNoInitial(_)
        | E::ParallelWithoutRegion(_)
        | E::HistoryTransitionWithoutTarget(_) => !lost.parts,
        E::UnknownTarget { target: id, .. } | E::UnknownInitial { initial: id, .. } => unknown(id),
        E::InvalidInitial(id) if id.is_empty() => !lost.parts,
        E::InvalidInitial(id) => unknown(id),
        _ => true,
    }
}

/// The errors of [`validate_all_with`](super::validate_all_with) at the
/// options' depth, each with its range in the document `spans` was read
/// from.
pub(super) fn placed_errors(
    chart: &Statechart,
    order: &PreOrder<'_>,
    spans: &SpanTable,
    options: &XmlOptions,
) -> Vec<Located<ScxmlError>> {
    let mut sink = Sink::collect_placed();
    let depth = options.max_depth().get();
    let _ = run_all(chart, order, depth, IdRule::NcName, &mut sink);
    let mut repeats = Repeats::default();
    let place = |(item, state): (ScxmlError, Option<usize>)| {
        let repeat = repeats.next(state, &item);
        let span = or_chart(spans.locate(&item, Place { state, repeat }), spans);
        Located { item, span }
    };
    sink.into_placed_list().into_iter().map(place).collect()
}

/// The warnings of [`warnings`](super::warnings), each with its range.
fn placed_warnings(order: &PreOrder<'_>, spans: &SpanTable) -> Vec<Located<Warning>> {
    let mut placed = Vec::new();
    let mut found = Vec::new();
    let mut scan = WarningScan::default();
    for (index, node) in order.nodes.iter().enumerate() {
        scan.state(node.state, &mut found);
        if found.is_empty() {
            continue;
        }
        let mut places = spans.warning_places(index);
        placed.extend(found.drain(..).map(|item| Located {
            span: or_chart(places.next(&item), spans),
            item,
        }));
    }
    placed
}

/// The range found, else that of the document element.
fn or_chart(span: Option<Span>, spans: &SpanTable) -> Span {
    span.or_else(|| spans.chart())
        .unwrap_or(Span::between(Position::START, Position::START))
}

/// Counts the errors of a state that are equal to one another.
#[derive(Default)]
struct Repeats {
    seen: HashMap<(Option<usize>, String), usize>,
}

impl Repeats {
    /// How many errors equal to `item` in `state` came before it.
    fn next(&mut self, state: Option<usize>, item: &ScxmlError) -> usize {
        let count = self.seen.entry((state, format!("{item:?}"))).or_insert(0);
        *count += 1;
        *count - 1
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::xml::ELEMENTS_READ;

    /// Every warning is placed in one pass over the elements of its state.
    #[test]
    fn the_warnings_of_a_state_are_placed_in_linear_steps() {
        let head = "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\"><state id=\"a\">";
        let raise = "<raise event=\"e\"/>";
        let guarded = format!("<if cond=\"c\">{raise}</if>");
        for (before, unit, after, elements) in [
            ("<onentry>", guarded.as_str(), "</onentry>", 2),
            (
                &format!("<onentry>{}<if cond=\"c\">", raise.repeat(1_000)),
                raise,
                "</if></onentry>",
                1,
            ),
            ("", "<transition event=\"a b\"/>", "", 1),
        ] {
            let units = 1_000;
            let xml = format!(
                "{head}{before}{}{after}</state></scxml>",
                unit.repeat(units)
            );
            let parsed = crate::parse_xml_with(&xml, &XmlOptions::default());
            let parsed = parsed.expect("the chart reads");
            let order = PreOrder::new(&parsed.chart);
            ELEMENTS_READ.with(|count| count.set(0));
            let placed = placed_warnings(&order, &parsed.spans);
            let passed = ELEMENTS_READ.with(std::cell::Cell::get);
            assert!(placed.len() >= units, "{}", placed.len());
            let most = 2 * (units * elements + 1_010) as u64;
            assert!(passed <= most, "{unit}: {passed} elements over {most}");
        }
    }
}
