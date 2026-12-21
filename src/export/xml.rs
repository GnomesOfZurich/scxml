use std::borrow::Cow;
use std::fmt;

use compact_str::CompactString;

use std::collections::HashSet;

use super::IndentCache;
use crate::Depth;
use crate::error::{Field, IdKind, Limit, Result, ScxmlError, TextFault};
use crate::model::action::{action_depth_past_bound, state_action_lists};
use crate::model::statechart::Extension;
use crate::model::*;
use crate::parse::xml_syntax::{
    ExtensionFault, extension_fault, first_non_ncname_char, is_xml_char,
};

mod content;

use content::Blank;

// What the exporter writes for a character, read from XML 1.0 (Fifth
// Edition), section 2.2, production [2] Char:
//   #x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]
// and section 4.1, whose well-formedness constraint Legal Character lets a
// character reference name only a character that matches Char.
//
// - A character in Char is written, as itself or as a reference, and reads
//   back as itself.
// - DEL and the C1 controls, U+007F to U+009F, are in Char. They are written
//   as the references &#127; to &#159;, so they are visible, and an XML 1.1
//   reader, which treats U+0085 as a line end, reads them back too.
// - The C0 controls other than tab, LF and CR, U+0000 to U+001F, and the
//   noncharacters U+FFFE and U+FFFF are not in Char, as text or as a
//   reference: no XML 1.0 document holds them. The check before writing
//   refuses a chart that holds one (see `check`), so the escapers never
//   meet one.

/// The SCXML namespace, the one a document of this writer is in.
const SCXML_NS: &str = "http://www.w3.org/2005/07/scxml";

/// The extension's namespace, and the prefix the root element binds to it.
const EXT_NS: &str = "http://gnomes.dev/scxml";
const EXT_PREFIX: &str = "gnomes";

/// DEL or a C1 control, which XML 1.0 allows and the exporter writes as a
/// character reference.
fn is_c1(ch: char) -> bool {
    matches!(ch, '\u{7F}'..='\u{9F}')
}

/// Write DEL or a C1 control as a character reference.
fn push_reference(out: &mut String, ch: char) {
    out.push_str("&#");
    out.push_str(&u32::from(ch).to_string());
    out.push(';');
}

/// Escape a string for use in an XML attribute value.
///
/// Replaces `&`, `<`, `>`, `"` and `'` with entities, and tab, LF and CR
/// with the character references `&#9;`, `&#10;` and `&#13;`, which a
/// conformant reader keeps (a raw one it reads as a space), and DEL and the
/// C1 controls with character references. Returns `Cow::Borrowed` when no
/// escaping is needed (the common case).
fn escape_xml_attr(s: &str) -> Cow<'_, str> {
    let first = s.find(|ch: char| {
        matches!(ch, '&' | '<' | '>' | '"' | '\'' | '\t' | '\n' | '\r') || is_c1(ch)
    });
    let Some(pos) = first else {
        return Cow::Borrowed(s);
    };
    let mut out = String::with_capacity(s.len() + 8);
    out.push_str(&s[..pos]);
    for ch in s[pos..].chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&apos;"),
            '\t' => out.push_str("&#9;"),
            '\n' => out.push_str("&#10;"),
            '\r' => out.push_str("&#13;"),
            c if is_c1(c) => push_reference(&mut out, c),
            _ => out.push(ch),
        }
    }
    Cow::Owned(out)
}

/// Escape a string for use as element content (the text of `<script>`).
///
/// Replaces `&`, `<` and `>` with entities, CR with `&#13;` (a reader turns
/// a raw CR into LF), and DEL and the C1 controls with character
/// references; keeps tab, LF and quotation marks as they are, so a script
/// stays readable.
fn escape_xml_text(s: &str) -> Cow<'_, str> {
    let first = s.find(|ch: char| matches!(ch, '&' | '<' | '>' | '\r') || is_c1(ch));
    let Some(pos) = first else {
        return Cow::Borrowed(s);
    };
    let mut out = String::with_capacity(s.len() + 8);
    out.push_str(&s[..pos]);
    for ch in s[pos..].chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '\r' => out.push_str("&#13;"),
            c if is_c1(c) => push_reference(&mut out, c),
            _ => out.push(ch),
        }
    }
    Cow::Owned(out)
}

/// Write an attribute pair as its one attribute: ` value=".."` for the
/// value arm, ` expr=".."` for the expression arm, nothing for `None`.
fn pair_attr(
    out: &mut impl fmt::Write,
    pair: Option<&ValueOrExpr>,
    value: &str,
    expr: &str,
) -> fmt::Result {
    match pair {
        Some(ValueOrExpr::Value(v)) => attr(out, value, v),
        Some(ValueOrExpr::Expr(e)) => attr(out, expr, e),
        None => Ok(()),
    }
}

/// Write each param as `<param name=".." expr|location=".."/>` at
/// indentation `indent`.
fn write_params(out: &mut impl fmt::Write, params: &[Param], indent: &str) -> fmt::Result {
    for param in params {
        out.write_str(indent)?;
        out.write_str("<param")?;
        attr(out, "name", &param.name)?;
        match &param.value {
            ParamValue::Expr(expr) => attr(out, "expr", expr)?,
            ParamValue::Location(location) => attr(out, "location", location)?,
        }
        out.write_str("/>\n")?;
    }
    Ok(())
}

/// Write a content at indentation `indent`: by expression as
/// `<content expr=".."/>`, inline as `<content>` holding the text as the
/// model holds it.
fn write_content(out: &mut impl fmt::Write, content: &Content, indent: &str) -> fmt::Result {
    out.write_str(indent)?;
    match content {
        Content::Expr(expr) => {
            out.write_str("<content")?;
            attr(out, "expr", expr)?;
            out.write_str("/>\n")
        }
        Content::Inline(text) => {
            out.write_str("<content>")?;
            out.write_str(text)?;
            out.write_str("</content>\n")
        }
    }
}

/// An attribute whose value is `ids` joined by one space, as an IDREFS
/// attribute holds them: the `initial` of `<scxml>` and of `<state>`, a
/// transition's `target` and a namelist. Each id is escaped and written
/// straight into `out`, with nothing allocated for the value: the escaping
/// replaces each character alone and leaves a space as it is, so the
/// attribute is the one `attr` writes for the joined value.
fn attr_ids(out: &mut impl fmt::Write, name: &str, ids: &[CompactString]) -> fmt::Result {
    out.write_char(' ')?;
    out.write_str(name)?;
    out.write_str("=\"")?;
    for (i, id) in ids.iter().enumerate() {
        if i > 0 {
            out.write_char(' ')?;
        }
        out.write_str(&escape_xml_attr(id))?;
    }
    out.write_char('"')
}

/// Whether a state's initial list is written as an `<initial>` element: a
/// list of more than one id, or a list with initial actions, which stand
/// inside the element's transition. A list of one id without actions is
/// the state's `initial` attribute, and an empty list writes neither.
fn writes_initial_element(state: &State) -> bool {
    state.initial.len() > 1 || !state.initial_actions.is_empty()
}

/// Write ` name="escaped_value"` to the output.
fn attr(out: &mut impl fmt::Write, name: &str, value: &str) -> fmt::Result {
    out.write_char(' ')?;
    out.write_str(name)?;
    out.write_str("=\"")?;
    out.write_str(&escape_xml_attr(value))?;
    out.write_char('"')
}

/// Export a statechart back to W3C SCXML XML, writing to an `impl fmt::Write` sink.
///
/// Produces a well-formed SCXML document suitable for roundtrip
/// (parse -> modify -> export -> parse again). The root element is in the
/// SCXML namespace, `http://www.w3.org/2005/07/scxml`.
///
/// - The chart's initial list is the `initial` attribute of `<scxml>`, its
///   ids joined by one space. A state's list of one id is its `initial`
///   attribute, and a longer list, or a list with initial actions, is an
///   `<initial>` element whose one transition targets every id and holds
///   the initial actions. An empty list writes neither, and reads back as
///   the empty list.
/// - The data model of the chart and of each state is a `<datamodel>`, the
///   first child of its element, each item with its `expr`, its `src` or
///   its content.
/// - Inline content, the text a data item, an `<assign>`, a send's
///   message, an invocation's source or a final state's done data holds, is
///   written as the model holds it between the tags of its `<data>`,
///   `<assign>` or `<content>`: the source text `parse_xml` keeps, its
///   markup, references and CDATA sections as they stand.
/// - The chart's `datamodel_language` is the `datamodel` attribute of
///   `<scxml>`, and its `script` a `<script>` child after its data model.
/// - A final state's done data is a `<donedata>` with its params, or with
///   its content; no params is no `<donedata>`.
/// - Each attribute pair of a `<send>`, a `<cancel>` and an `<invoke>` is
///   written as its one attribute (`event` or `eventexpr`, `target` or
///   `targetexpr`, `type` or `typeexpr`, `id` or `idlocation`, `delay` or
///   `delayexpr`, `sendid` or `sendidexpr`, `src` or `srcexpr`); a
///   namelist as one attribute, its names joined by one space; each param
///   as a `<param>` child with its `expr` or `location`; content as
///   `<content expr="..">` or inline. An invocation is a child of its
///   state after its `<onexit>`, with `autoforward="true"` when it is set,
///   an empty namelist as `namelist=""`, and its `<finalize>` with its
///   actions.
/// - A custom action is written as `<gnomes:action name="..">` with a
///   `<gnomes:param name=".." value=".."/>` child per param, in the
///   namespace `http://gnomes.dev/scxml`, which the root element then
///   declares; it declares it too when inline content names the prefix
///   `gnomes` outside a declaration of its own.
/// - A script that starts or ends with whitespace is written with
///   `xml:space="preserve"`, which `parse_xml` honours.
/// - The characters U+007F to U+009F, DEL and the controls after it, are
///   written as character references and read back as themselves.
/// - Each transition stands among its state's children before the child
///   its `children_before` counts up to, or after them all when the count
///   passes the last.
/// - The states, and the actions of each state, are written in walks that
///   keep their own stack, every level of them; each level is indented by
///   two spaces, down to the deepest line a chart that is written can hold
///   at any depth limit (the parameters of a custom action 32 levels deep
///   in the `<finalize>` of an invocation of a state at
///   [`Depth::CEILING`]).
///
/// # Round trip
///
/// The writer refuses every chart whose document `parse_xml` would refuse
/// or read as another chart (see Errors), so `parse_xml` reads every
/// document it writes back equal to the chart, inline content included.
/// The writer writes `children_before` as the place it gives, not as stored.
/// A transition stands among its state's children at its place: the largest
/// [`children_before`](crate::Transition::children_before) of it and the
/// transitions written before it, capped at the number of children. It
/// reads back as that place, which equals the field on every chart
/// `parse_xml` reads, so the chart resolves to the same IR.
/// The plain forms refuse a state deeper than [`crate::DEFAULT_MAX_DEPTH`],
/// the depth `parse_xml` reads; [`write_xml_with`] and [`to_xml_with`]
/// refuse one deeper than their `max_depth`, and
/// [`parse_xml_with`](crate::parse::xml::parse_xml_with) with
/// `XmlOptions::default().with_max_depth(max_depth)` reads what they write
/// back equal.
///
/// # Errors
///
/// The chart is checked before a byte is written, so `out` receives nothing
/// when the chart is refused, and the error is the first fault in this
/// order: first the chart's own fields (its namespace, its name, its
/// version, its data model language, its initial ids, its data items, its
/// script, its extension attributes), then each state in document order,
/// and within a state its depth, its id, its extension attributes, what its
/// kind allows, the nesting of its actions, then its initial ids and
/// initial actions, its data items, its entry and exit actions, its done
/// data, its invocations (each with its type, source, id, namelist or
/// params, content and `<finalize>`), and its transitions, each with its
/// event, guard, targets, delay, quorum, extension attributes and actions.
/// Within an action list, the actions are taken in document order, each
/// action's strings in the order of its attributes and children.
///
/// - [`ScxmlError::InvalidAttribute`] on `scxml`'s `xmlns` for a namespace
///   other than SCXML's in [`Statechart::xmlns`]: `parse_xml` reads only a
///   document in that namespace.
/// - [`ScxmlError::UnsafeText`] for a string in a free-text position that
///   holds a character XML 1.0 cannot hold, as text or as a reference
///   (U+0000 to U+001F except tab, line feed and carriage return; U+FFFE;
///   U+FFFF), with its [`Field`] and the first such character; and for
///   inline content, in its field, that is not well-formed element content
///   where it stands or does not read back as itself there, with
///   [`TextFault::NotElementContent`]: markup that does not balance or that
///   names a prefix no declaration in scope binds, a `&` that starts no
///   reference to a character XML allows or to one of the five predefined
///   entities, `]]>` outside a CDATA section, a malformed comment or
///   processing instruction, a declaration, or XML white space alone in a
///   `<data>` or an `<assign>` (which `parse_xml` reads as no content) or
///   in a `<content>` (which it reads as the empty text). The check reads
///   the text with the crate's XML tokenizer and the namespace scope the
///   document gives it, and refuses no other text.
/// - [`ScxmlError::UnsafeText`] with [`TextFault::WhiteSpaceAtEnd`] for the
///   chart's name, the name of a param, a custom action's name or the name
///   of one of its params that begins or ends with XML white space (space,
///   tab, line feed, carriage return), checked right after the characters
///   of the same string: `parse_xml` reads such a name without that white
///   space, since SCXML types the names of `<scxml>` and `<param>` as
///   `NMTOKEN`, whose white space is collapsed, and the extension's names
///   are read alike. A name with white space inside, and an empty name, are
///   written as they are: the writer checks no `NMTOKEN`, and refuses only
///   the names the reader would read as other names.
/// - [`ScxmlError::UnsafeIdentifier`] for a state id, data id, initial id,
///   transition target (the default target of a history state included) or
///   name of a namelist that is empty, or that holds XML white space
///   (space, tab, line feed, carriage return) or such a character, the
///   first one named: the reader trims the white space around an id,
///   refuses one with white space inside, and splits an initial, a target
///   or a namelist at white space. [`ScxmlError::EmptyStateId`] for an
///   empty state id, with its pre-order position.
/// - [`ScxmlError::UnsafeIdentifier`] for an id that is not an NCName, an
///   XML name without a colon, the type the Recommendation gives ids, since
///   the reader refuses it. The rule covers a state id, data id, initial id
///   and transition target, and the id of a send or an invocation and the
///   `sendid` of a cancel written as a non-empty value. The refusal names
///   the first character that breaks the rule. It is checked after the rule
///   above for the same string.
/// - [`ScxmlError::DuplicateId`] of kind `Data` for a data id declared a
///   second time, in the chart's data model or in a state's.
/// - [`ScxmlError::DepthLimitExceeded`] for a state deeper than
///   [`crate::DEFAULT_MAX_DEPTH`], the depth `parse_xml` reads, naming the
///   first such state, with that limit; [`write_xml_with`] refuses a state
///   deeper than the `max_depth` it is given instead.
/// - [`ScxmlError::LimitExceeded`] of `ActionNesting` for actions nested
///   past [`crate::MAX_ACTION_DEPTH`], which `parse_xml` refuses, in any
///   action list of a state.
/// - [`ScxmlError::CompoundNoInitial`] for a compound state without
///   children, and [`ScxmlError::ChildrenNotAllowed`] for an atomic state
///   with children: the reader takes the kind of a `<state>` from its
///   children.
/// - [`ScxmlError::OrphanHistory`] for a history state among the chart's
///   own states, which SCXML does not allow in `<scxml>`.
/// - For a history state, which `<history>` writes as its id, its type and
///   one transition: [`ScxmlError::HistoryHasActions`] for entry or exit
///   actions, [`ScxmlError::ChildrenNotAllowed`] for children,
///   [`ScxmlError::InitialNotAllowed`] for an initial list or initial
///   content, [`ScxmlError::ContentNotAllowed`] with the element `invoke`,
///   `datamodel` or `donedata`, [`ScxmlError::HistorySeveralTransitions`]
///   for more than one transition,
///   [`ScxmlError::HistoryTransitionConditional`] for a transition with an
///   event, a guard, a delay or a quorum, and
///   [`ScxmlError::HistoryTransitionWithoutTarget`] for a transition that
///   names no target, which SCXML requires of the default of `<history>`.
///   A history state with no transition is written as `<history>` alone.
/// - For a final state: [`ScxmlError::FinalHasTransitions`],
///   [`ScxmlError::ChildrenNotAllowed`], [`ScxmlError::InitialNotAllowed`],
///   and [`ScxmlError::ContentNotAllowed`] with `invoke` or `datamodel`.
/// - [`ScxmlError::InitialActionsWithoutTarget`] for a compound state with
///   initial actions and an empty initial list: SCXML writes the actions
///   only inside the transition of `<initial>`, which needs a target.
/// - [`ScxmlError::InitialNotAllowed`] for an initial list or initial
///   content on an atomic or parallel state, and
///   [`ScxmlError::ContentNotAllowed`] with `donedata` for done data on a
///   state that is not final.
/// - [`ScxmlError::ZeroQuorum`] for a quorum of 0, which `parse_xml`
///   refuses.
/// - For an extension attribute ([`Extension`]), which is written as
///   `gnomes:name="value"` on its element:
///   [`ScxmlError::UnsafeIdentifier`] of [`Field::ExtensionName`] for a
///   name that is empty or not an XML name without a colon, naming its
///   first character that breaks the rule;
///   [`ScxmlError::UnexpectedAttribute`] for the name `quorum`, which
///   `parse_xml` reads as a transition's quorum and does not keep on
///   another element, and for a name the element carries twice; and
///   [`ScxmlError::UnsafeText`] of [`Field::ExtensionValue`] for a value
///   with a character XML 1.0 cannot hold.
/// - [`ScxmlError::OutputRefused`] when `out` refuses a write.
pub fn write_xml(chart: &Statechart, out: &mut impl fmt::Write) -> Result<()> {
    write_xml_with(chart, out, Depth::DEFAULT)
}

/// [`write_xml`] with `max_depth` in place of [`crate::DEFAULT_MAX_DEPTH`]:
/// the same checks in the same order, and a state deeper than `max_depth`
/// is [`ScxmlError::DepthLimitExceeded`] with that limit, before a byte is
/// written. Every other check is the same at every depth, so the document
/// it writes reads back equal to the chart through
/// [`parse_xml_with`](crate::parse::xml::parse_xml_with) with
/// `XmlOptions::default().with_max_depth(max_depth)`. At
/// [`Depth::DEFAULT`] it is `write_xml`.
pub fn write_xml_with(
    chart: &Statechart,
    out: &mut impl fmt::Write,
    max_depth: Depth,
) -> Result<()> {
    check(chart, max_depth.get())?;
    write_document(chart, out).map_err(|_| ScxmlError::OutputRefused)
}

/// The first fault in document order that keeps a reader at the depth
/// limit `limit` from reading the chart back equal, or makes the document
/// anything but valid SCXML, found before a byte is written. The order is
/// the one the rustdoc of [`write_xml`] states.
fn check(chart: &Statechart, limit: usize) -> Result<()> {
    if chart.xmlns != SCXML_NS {
        return Err(ScxmlError::InvalidAttribute {
            element: "scxml",
            attribute: "xmlns",
            value: chart.xmlns.to_string(),
        });
    }
    let at = At::CHART;
    let extension = uses_extension(chart);
    if let Some(name) = &chart.name {
        name_text(Field::ChartName, name, at)?;
    }
    text(Field::ChartVersion, &chart.version, at)?;
    if let Some(language) = &chart.datamodel_language {
        text(Field::ChartDatamodel, language, at)?;
    }
    for id in &chart.initial {
        xml_id(Field::ChartInitial, id, at)?;
    }
    let mut data_ids: HashSet<&str> = HashSet::new();
    // The chart's data items stand at the third level of the document:
    // `<scxml>`, `<datamodel>`, `<data>`.
    for item in &chart.datamodel.items {
        data_item(item, at, &mut data_ids, Holder::new(extension, 3))?;
    }
    if let Some(script) = &chart.script {
        text(Field::ScriptContent, script, at)?;
    }
    extensions("scxml", &chart.extensions, at)?;
    for visit in chart.walk() {
        if let Visit::Enter {
            state,
            depth,
            index,
            ..
        } = visit
        {
            check_state(state, depth, limit, index, &mut data_ids, extension)?;
        }
    }
    Ok(())
}

/// Where a string stands: the state that holds it (`None` for the chart)
/// and the transition of that state (`None` for the state's own content).
#[derive(Clone, Copy)]
struct At<'a> {
    state: Option<&'a str>,
    transition: Option<usize>,
}

impl At<'_> {
    const CHART: Self = At {
        state: None,
        transition: None,
    };
}

/// The element that holds inline content: its nesting level in the
/// document, the root element at level 1, and whether the root declares
/// the extension's prefix.
#[derive(Clone, Copy)]
struct Holder {
    extension: bool,
    level: usize,
}

impl Holder {
    fn new(extension: bool, level: usize) -> Self {
        Holder { extension, level }
    }

    /// The holder one level deeper.
    fn child(self) -> Self {
        Holder::new(self.extension, self.level + 1)
    }
}

/// Inline content, written as the model holds it in the element `holder`
/// names: refused at its first character XML 1.0 cannot hold, then when it
/// is not element content that reads back as itself there.
fn inline(context: Field, value: &str, blank: Blank, at: At<'_>, holder: Holder) -> Result<()> {
    text(context, value, at)?;
    if content::reads_back(value, blank, holder.extension, holder.level) {
        return Ok(());
    }
    Err(ScxmlError::UnsafeText {
        context,
        state: at.state.map(str::to_string),
        transition: at.transition,
        text: value.to_string(),
        fault: TextFault::NotElementContent,
    })
}

/// A content by expression in a free-text position, inline content in the
/// element `holder` names as `<content>`.
fn content_text(
    content: &Content,
    as_expr: Field,
    as_inline: Field,
    at: At<'_>,
    holder: Holder,
) -> Result<()> {
    match content {
        Content::Expr(expr) => text(as_expr, expr, at),
        Content::Inline(value) => inline(as_inline, value, Blank::Empty, at, holder),
    }
}

/// A string in a free-text position: refused when it holds a character
/// XML 1.0 cannot hold.
fn text(context: Field, value: &str, at: At<'_>) -> Result<()> {
    match value.chars().find(|&c| !is_xml_char(c)) {
        Some(c) => Err(ScxmlError::UnsafeText {
            context,
            state: at.state.map(str::to_string),
            transition: at.transition,
            text: value.to_string(),
            fault: TextFault::Character(c),
        }),
        None => Ok(()),
    }
}

/// A name the reader reads without the XML white space at its ends: a free
/// text refused at its first character XML 1.0 cannot hold, then when it
/// begins or ends with XML white space.
fn name_text(context: Field, value: &str, at: At<'_>) -> Result<()> {
    text(context, value, at)?;
    super::padded_name(context, value, at.state, at.transition)
}

/// A string in an identifier position, which the reader trims, splits at
/// XML white space or refuses when empty: refused when it is empty, or at
/// its first character that is XML white space or that XML 1.0 cannot hold.
fn identifier(context: Field, id: &str, at: At<'_>) -> Result<()> {
    let fault = if id.is_empty() {
        Some(TextFault::Empty)
    } else {
        id.chars()
            .find(|&c| is_xml_space(c) || !is_xml_char(c))
            .map(TextFault::Character)
    };
    match fault {
        Some(fault) => Err(ScxmlError::UnsafeIdentifier {
            context,
            state: at.state.map(str::to_string),
            transition: at.transition,
            id: id.to_string(),
            fault,
        }),
        None => Ok(()),
    }
}

/// Checks an id or id reference in the field `context`: first as
/// [`identifier`] does, then refuses its first character that keeps it from
/// being an NCName, since the reader refuses that.
fn xml_id(context: Field, id: &str, at: At<'_>) -> Result<()> {
    identifier(context, id, at)?;
    match first_non_ncname_char(id) {
        Some(c) => Err(ScxmlError::UnsafeIdentifier {
            context,
            state: at.state.map(str::to_string),
            transition: at.transition,
            id: id.to_string(),
            fault: TextFault::Character(c),
        }),
        None => Ok(()),
    }
}

/// Checks the `id` of a send or an invocation, or the `sendid` of a cancel.
/// A value is an id, as [`xml_id`] checks it, unless it is empty, which the
/// reader reads back as itself. An expression is free text.
fn id_pair(pair: &ValueOrExpr, as_value: Field, as_expr: Field, at: At<'_>) -> Result<()> {
    match pair {
        ValueOrExpr::Value(v) if v.is_empty() => Ok(()),
        ValueOrExpr::Value(v) => xml_id(as_value, v, at),
        ValueOrExpr::Expr(e) => text(as_expr, e, at),
    }
}

/// The extension attributes of `element`, each written as
/// `gnomes:name="value"`: refused at the first name that is not an XML name
/// without a colon (empty, or at its first character that breaks the
/// rule), that is `quorum`, which the reader reads as a transition's quorum
/// and refuses on another element, or that the element carries twice, which
/// is not well-formed; and at the first value with a character XML 1.0
/// cannot hold.
fn extensions(element: &str, list: &[Extension], at: At<'_>) -> Result<()> {
    match extension_fault(list) {
        Some((extension, ExtensionFault::Name(fault))) => {
            return Err(ScxmlError::UnsafeIdentifier {
                context: Field::ExtensionName,
                state: at.state.map(str::to_string),
                transition: at.transition,
                id: extension.name.to_string(),
                fault,
            });
        }
        Some((extension, ExtensionFault::Unexpected)) => {
            return Err(ScxmlError::UnexpectedAttribute {
                element: element.to_string(),
                attribute: format!("{EXT_PREFIX}:{}", extension.name),
                state: at.state.map(str::to_string),
            });
        }
        None => {}
    }
    for extension in list {
        text(Field::ExtensionValue, &extension.value, at)?;
    }
    Ok(())
}

/// Write the extension attributes of an element after its own.
fn write_extensions(out: &mut impl fmt::Write, list: &[Extension]) -> fmt::Result {
    for extension in list {
        out.write_char(' ')?;
        out.write_str(EXT_PREFIX)?;
        out.write_char(':')?;
        out.write_str(&extension.name)?;
        out.write_str("=\"")?;
        out.write_str(&escape_xml_attr(&extension.value))?;
        out.write_char('"')?;
    }
    Ok(())
}

/// An attribute pair in a free-text position, `as_value` the field of its
/// value arm and `as_expr` of its expression arm.
fn pair_text(pair: &ValueOrExpr, as_value: Field, as_expr: Field, at: At<'_>) -> Result<()> {
    match pair {
        ValueOrExpr::Value(v) => text(as_value, v, at),
        ValueOrExpr::Expr(e) => text(as_expr, e, at),
    }
}

/// The names of a namelist, each in an identifier position: the reader
/// splits the attribute at XML white space.
fn namelist(context: Field, names: &[CompactString], at: At<'_>) -> Result<()> {
    names
        .iter()
        .try_for_each(|name| identifier(context, name, at))
}

/// The name and the value of each param.
fn params(params: &[Param], at: At<'_>) -> Result<()> {
    for param in params {
        name_text(Field::ParamName, &param.name, at)?;
        match &param.value {
            ParamValue::Expr(expr) => text(Field::ParamExpr, expr, at)?,
            ParamValue::Location(location) => text(Field::ParamLocation, location, at)?,
        }
    }
    Ok(())
}

/// A data item of the chart's data model or of a state's, at `at`, its
/// `<data>` the element `holder` names: its id, an identifier declared once
/// across the chart, then the text of its `expr`, its `src` or its content.
fn data_item<'a>(
    item: &'a DataItem,
    at: At<'_>,
    seen: &mut HashSet<&'a str>,
    holder: Holder,
) -> Result<()> {
    xml_id(Field::DataId, &item.id, at)?;
    if !seen.insert(item.id.as_str()) {
        return Err(ScxmlError::DuplicateId {
            kind: IdKind::Data,
            state: at.state.map(str::to_string),
            transition: None,
            id: item.id.to_string(),
        });
    }
    match &item.value {
        Some(DataValue::Expr(expr)) => text(Field::DataExpr, expr, at),
        Some(DataValue::Src(src)) => text(Field::DataSrc, src, at),
        Some(DataValue::Content(value)) => {
            inline(Field::DataContent, value, Blank::Nothing, at, holder)
        }
        None => Ok(()),
    }
}

/// The faults of one state, at `depth` and pre-order position `index`, in
/// the order the rustdoc of [`write_xml`] states: its depth, refused past
/// `limit`; its id; what
/// its kind allows; the nesting of its actions; then its initial ids and
/// initial actions, its data items, its entry and exit actions, its done
/// data, its invocations, and its transitions, each with its event, guard,
/// targets, delay, quorum and actions. `extension` says whether the root
/// declares the extension's prefix, which inline content may name.
fn check_state<'a>(
    state: &'a State,
    depth: usize,
    limit: usize,
    index: usize,
    data_ids: &mut HashSet<&'a str>,
    extension: bool,
) -> Result<()> {
    if depth > limit {
        return Err(ScxmlError::DepthLimitExceeded {
            state: state.id.to_string(),
            limit,
        });
    }
    if state.id.is_empty() {
        return Err(ScxmlError::EmptyStateId { index });
    }
    let own = At {
        state: Some(&state.id),
        transition: None,
    };
    xml_id(Field::StateId, &state.id, own)?;
    let tag = match state.kind {
        StateKind::History(_) => "history",
        _ => tag_of(state),
    };
    extensions(tag, &state.extensions, own)?;
    // The state's element stands below `<scxml>` and one element per level
    // of the states that hold it.
    let element = Holder::new(extension, depth + 2);
    check_kind(state, depth)?;
    if let Some(actual) = action_depth_past_bound(state_action_lists(state)) {
        return Err(ScxmlError::LimitExceeded {
            what: Limit::ActionNesting,
            limit: crate::MAX_ACTION_DEPTH,
            actual,
        });
    }
    for id in &state.initial {
        xml_id(Field::StateInitial, id, own)?;
    }
    // `<initial>`, its `<transition>`, then the actions.
    check_actions(&state.initial_actions, own, element.child().child().child())?;
    // `<datamodel>`, then `<data>`.
    for item in &state.datamodel.items {
        data_item(item, own, data_ids, element.child().child())?;
    }
    // `<onentry>` and `<onexit>`, then the actions.
    check_actions(&state.on_entry, own, element.child().child())?;
    check_actions(&state.on_exit, own, element.child().child())?;
    match &state.donedata {
        DoneData::Params(list) => params(list, own)?,
        // `<donedata>`, then `<content>`.
        DoneData::Content(content) => content_text(
            content,
            Field::DoneDataContentExpr,
            Field::DoneDataContent,
            own,
            element.child().child(),
        )?,
    }
    for invoke in &state.invokes {
        if let Some(t) = &invoke.invoke_type {
            pair_text(t, Field::InvokeType, Field::InvokeTypeExpr, own)?;
        }
        if let Some(InvokeSource::Src(src)) = &invoke.source {
            pair_text(src, Field::InvokeSrc, Field::InvokeSrcExpr, own)?;
        }
        if let Some(id) = &invoke.id {
            id_pair(id, Field::InvokeId, Field::InvokeIdLocation, own)?;
        }
        match &invoke.data {
            InvokeData::Namelist(names) => namelist(Field::InvokeNamelist, names, own)?,
            InvokeData::Params(list) => params(list, own)?,
        }
        // `<invoke>`, then `<content>` or `<finalize>`, whose actions stand
        // one level deeper.
        if let Some(InvokeSource::Content(content)) = &invoke.source {
            content_text(
                content,
                Field::InvokeContentExpr,
                Field::InvokeContent,
                own,
                element.child().child(),
            )?;
        }
        check_actions(&invoke.finalize, own, element.child().child().child())?;
    }
    for (i, t) in state.transitions.iter().enumerate() {
        let at = At {
            state: Some(&state.id),
            transition: Some(i),
        };
        if let Some(event) = &t.event {
            text(Field::TransitionEvent, event, at)?;
        }
        if let Some(guard) = &t.guard {
            text(Field::TransitionCond, guard, at)?;
        }
        for target in &t.targets {
            xml_id(Field::TransitionTarget, target, at)?;
        }
        if let Some(delay) = &t.delay {
            text(Field::TransitionDelay, delay, at)?;
        }
        if t.quorum == Some(0) {
            return Err(ScxmlError::ZeroQuorum {
                state: state.id.to_string(),
                transition: i,
            });
        }
        extensions("transition", &t.extensions, at)?;
        // `<transition>`, then the actions.
        check_actions(&t.actions, at, element.child().child())?;
    }
    Ok(())
}

/// What the kind of a state allows, as SCXML writes each kind and as the
/// reader reads it back: the reader takes the kind of a `<state>` from its
/// children, `<history>` holds at most one plain transition, which names a
/// target, `<final>` holds neither transitions, states, invocations nor a
/// data model, only a compound state declares an initial, its initial
/// actions stand in a transition that needs a target, and only a final
/// state has done data.
/// The faults of each kind are taken in the order they are listed here.
fn check_kind(state: &State, depth: usize) -> Result<()> {
    let id = || state.id.to_string();
    let content = |element: &'static str| {
        Err(ScxmlError::ContentNotAllowed {
            state: state.id.to_string(),
            element,
        })
    };
    let has_children = !state.children.is_empty();
    let has_initial = !state.initial.is_empty() || !state.initial_actions.is_empty();
    let has_donedata = state.donedata != DoneData::default();
    match state.kind {
        StateKind::History(_) => {
            if depth == 0 {
                return Err(ScxmlError::OrphanHistory(id()));
            }
            if !state.on_entry.is_empty() || !state.on_exit.is_empty() {
                return Err(ScxmlError::HistoryHasActions(id()));
            }
            if has_children {
                return Err(ScxmlError::ChildrenNotAllowed(id()));
            }
            if has_initial {
                return Err(ScxmlError::InitialNotAllowed(id()));
            }
            if !state.invokes.is_empty() {
                return content("invoke");
            }
            if !state.datamodel.items.is_empty() {
                return content("datamodel");
            }
            if has_donedata {
                return content("donedata");
            }
            if state.transitions.len() > 1 {
                return Err(ScxmlError::HistorySeveralTransitions(id()));
            }
            let conditional = |t: &Transition| {
                t.event.is_some() || t.guard.is_some() || t.delay.is_some() || t.quorum.is_some()
            };
            if state.transitions.iter().any(conditional) {
                return Err(ScxmlError::HistoryTransitionConditional(id()));
            }
            if state.transitions.iter().any(|t| t.targets.is_empty()) {
                return Err(ScxmlError::HistoryTransitionWithoutTarget(id()));
            }
        }
        StateKind::Final => {
            if !state.transitions.is_empty() {
                return Err(ScxmlError::FinalHasTransitions(id()));
            }
            if has_children {
                return Err(ScxmlError::ChildrenNotAllowed(id()));
            }
            if has_initial {
                return Err(ScxmlError::InitialNotAllowed(id()));
            }
            if !state.invokes.is_empty() {
                return content("invoke");
            }
            if !state.datamodel.items.is_empty() {
                return content("datamodel");
            }
        }
        StateKind::Compound => {
            if !has_children {
                return Err(ScxmlError::CompoundNoInitial(id()));
            }
            if state.initial.is_empty() && !state.initial_actions.is_empty() {
                return Err(ScxmlError::InitialActionsWithoutTarget(id()));
            }
            if has_donedata {
                return content("donedata");
            }
        }
        StateKind::Atomic | StateKind::Parallel => {
            if state.kind == StateKind::Atomic && has_children {
                return Err(ScxmlError::ChildrenNotAllowed(id()));
            }
            if has_initial {
                return Err(ScxmlError::InitialNotAllowed(id()));
            }
            if has_donedata {
                return content("donedata");
            }
        }
    }
    Ok(())
}

/// The strings of the actions of one list the writer writes, each action's
/// element the one `holder` names, and their nested actions, one level
/// deeper, on a stack of their own: each text in a free-text position, each
/// name of a namelist in an identifier position, and inline content in its
/// element.
fn check_actions(actions: &[Action], at: At<'_>, holder: Holder) -> Result<()> {
    let mut stack: Vec<(&Action, Holder)> = actions.iter().rev().map(|a| (a, holder)).collect();
    while let Some((action, holder)) = stack.pop() {
        match &action.kind {
            ActionKind::Raise { event } => text(Field::RaiseEvent, event, at)?,
            ActionKind::Send {
                message,
                target,
                send_type,
                id,
                delay,
            } => {
                if let SendMessage::Event { event, .. } = message {
                    pair_text(event, Field::SendEvent, Field::SendEventExpr, at)?;
                }
                if let Some(t) = target {
                    pair_text(t, Field::SendTarget, Field::SendTargetExpr, at)?;
                }
                if let Some(t) = send_type {
                    pair_text(t, Field::SendType, Field::SendTypeExpr, at)?;
                }
                if let Some(i) = id {
                    id_pair(i, Field::SendId, Field::SendIdLocation, at)?;
                }
                if let Some(d) = delay {
                    pair_text(d, Field::SendDelay, Field::SendDelayExpr, at)?;
                }
                match message {
                    SendMessage::Event {
                        namelist: names,
                        params: list,
                        ..
                    } => {
                        namelist(Field::SendNamelist, names, at)?;
                        params(list, at)?;
                    }
                    SendMessage::Content(content) => content_text(
                        content,
                        Field::SendContentExpr,
                        Field::SendContent,
                        at,
                        holder.child(),
                    )?,
                }
            }
            ActionKind::Assign { location, value } => {
                text(Field::AssignLocation, location, at)?;
                match value {
                    Content::Expr(expr) => text(Field::AssignExpr, expr, at)?,
                    Content::Inline(value) => {
                        inline(Field::AssignContent, value, Blank::Nothing, at, holder)?;
                    }
                }
            }
            ActionKind::Log { label, expr } => {
                if let Some(label) = label {
                    text(Field::LogLabel, label, at)?;
                }
                if let Some(expr) = expr {
                    text(Field::LogExpr, expr, at)?;
                }
            }
            ActionKind::Cancel { sendid } => {
                id_pair(sendid, Field::CancelSendId, Field::CancelSendIdExpr, at)?;
            }
            ActionKind::If {
                cond,
                actions,
                else_ifs,
                else_actions,
            } => {
                text(Field::IfCond, cond, at)?;
                for branch in else_ifs {
                    text(Field::IfCond, &branch.cond, at)?;
                }
                // Pushed last first, so the nested actions are checked in
                // document order. Each stands one level below the `<if>`;
                // `<elseif>` and `<else>` are empty siblings.
                let nested = holder.child();
                stack.extend(else_actions.iter().flatten().rev().map(|a| (a, nested)));
                for branch in else_ifs.iter().rev() {
                    stack.extend(branch.actions.iter().rev().map(|a| (a, nested)));
                }
                stack.extend(actions.iter().rev().map(|a| (a, nested)));
            }
            ActionKind::Foreach {
                array,
                item,
                index,
                actions,
            } => {
                text(Field::ForeachArray, array, at)?;
                text(Field::ForeachItem, item, at)?;
                if let Some(index) = index {
                    text(Field::ForeachIndex, index, at)?;
                }
                stack.extend(actions.iter().rev().map(|a| (a, holder.child())));
            }
            ActionKind::Script { content } => text(Field::ScriptContent, content, at)?,
            ActionKind::Custom { name, params } => {
                name_text(Field::CustomActionName, name, at)?;
                for (key, value) in params {
                    name_text(Field::CustomActionParamName, key, at)?;
                    text(Field::CustomActionParamValue, value, at)?;
                }
            }
        }
    }
    Ok(())
}

/// The document [`write_xml`] writes, onto `out`.
fn write_document(chart: &Statechart, out: &mut impl fmt::Write) -> fmt::Result {
    let cache = IndentCache::new();

    out.write_str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n")?;
    out.write_str("<scxml")?;
    // The SCXML namespace: `check` refuses a chart whose `xmlns` holds
    // another, and the parser reads only a document in this namespace.
    attr(out, "xmlns", SCXML_NS)?;
    // Declare the extension namespace when the document uses it.
    if uses_extension(chart) {
        attr(out, "xmlns:gnomes", EXT_NS)?;
    }
    attr(out, "version", &chart.version)?;
    // The chart's initial list, its ids joined by one space; no attribute
    // for an empty list, which reads back as the empty list, the default
    // entry.
    if !chart.initial.is_empty() {
        attr_ids(out, "initial", &chart.initial)?;
    }
    if let Some(ref name) = chart.name {
        attr(out, "name", name)?;
    }
    if chart.binding != Binding::Early {
        attr(out, "binding", "late")?;
    }
    if let Some(language) = &chart.datamodel_language {
        attr(out, "datamodel", language)?;
    }
    write_extensions(out, &chart.extensions)?;
    out.write_str(">\n")?;

    write_datamodel(out, &chart.datamodel, 1, &cache)?;

    // The chart's script, after its data model and before its states.
    if let Some(script) = &chart.script {
        out.write_str(cache.get(1))?;
        write_script(out, script)?;
    }

    // States, in one walk: an element opens when the walk enters its state
    // and closes when it leaves it. A top-level state is at depth 0, as in
    // the parser and every other walker; the indentation is one level
    // deeper than the depth. `check` has refused a history state with
    // children, so `<history>` is written whole as the walk enters it. Each
    // transition stands among its state's children at its place, before
    // the child its `children_before` counts up to.
    let mut open: Vec<Placing<'_>> = Vec::new();
    for visit in chart.walk() {
        match visit {
            Visit::Enter { state, depth, .. } => {
                open_state_xml(out, state, depth, &cache)?;
                let mut placing = Placing::new(state);
                placing.write_placed(out, depth, &cache)?;
                open.push(placing);
            }
            Visit::Leave { state, depth, .. } => {
                if let Some(mut placing) = open.pop() {
                    placing.done = state.children.len();
                    placing.write_placed(out, depth, &cache)?;
                }
                close_state_xml(out, state, depth, &cache)?;
                if let Some(parent) = open.last_mut() {
                    parent.done += 1;
                    parent.write_placed(out, depth.saturating_sub(1), &cache)?;
                }
            }
        }
    }

    out.write_str("</scxml>\n")
}

/// The transitions of a state the walk holds open, written as its children
/// close. A transition stands after `done` children when its place, the
/// largest `children_before` of it and the transitions written before it,
/// is at most `done`. A history state's transitions are written with its
/// element, so none is left to place.
struct Placing<'a> {
    state: &'a State,
    /// The children closed so far. Once the state closes it counts them all,
    /// so every transition left is written then.
    done: usize,
    /// The first transition not written yet.
    next: usize,
    /// The largest `children_before` of the transitions written so far.
    reach: u32,
}

impl<'a> Placing<'a> {
    fn new(state: &'a State) -> Self {
        let next = match state.kind {
            StateKind::History(_) => state.transitions.len(),
            _ => 0,
        };
        Self {
            state,
            done: 0,
            next,
            reach: 0,
        }
    }

    /// Write the transitions whose place is reached, the state at `depth`.
    fn write_placed(
        &mut self,
        out: &mut impl fmt::Write,
        depth: usize,
        cache: &IndentCache,
    ) -> fmt::Result {
        let closed = self.done >= self.state.children.len();
        while let Some(t) = self.state.transitions.get(self.next) {
            let reach = self.reach.max(t.children_before);
            let fits = usize::try_from(reach).is_ok_and(|r| r <= self.done);
            if !closed && !fits {
                break;
            }
            emit_transition_xml(out, t, depth + 2, cache)?;
            self.reach = reach;
            self.next += 1;
        }
        Ok(())
    }
}

/// A data model as `<datamodel>` at indentation level `level`, each item
/// with its `expr`, its `src` or its content as the model holds it; nothing
/// for an empty one.
fn write_datamodel(
    out: &mut impl fmt::Write,
    datamodel: &DataModel,
    level: usize,
    cache: &IndentCache,
) -> fmt::Result {
    if datamodel.items.is_empty() {
        return Ok(());
    }
    let indent = cache.get(level);
    let inner = cache.get(level + 1);
    out.write_str(indent)?;
    out.write_str("<datamodel>\n")?;
    for item in &datamodel.items {
        out.write_str(inner)?;
        out.write_str("<data")?;
        attr(out, "id", &item.id)?;
        match &item.value {
            Some(DataValue::Expr(expr)) => attr(out, "expr", expr)?,
            Some(DataValue::Src(src)) => attr(out, "src", src)?,
            Some(DataValue::Content(text)) => {
                out.write_char('>')?;
                out.write_str(text)?;
                out.write_str("</data>\n")?;
                continue;
            }
            None => {}
        }
        out.write_str("/>\n")?;
    }
    out.write_str(indent)?;
    out.write_str("</datamodel>\n")
}

/// A script as `<script>`, with `xml:space="preserve"` when it starts or
/// ends with XML white space, which the reader trims unless the element
/// asks for it to be kept.
fn write_script(out: &mut impl fmt::Write, content: &str) -> fmt::Result {
    let edge = |c: Option<char>| c.is_some_and(is_xml_space);
    if edge(content.chars().next()) || edge(content.chars().next_back()) {
        out.write_str("<script xml:space=\"preserve\">")?;
    } else {
        out.write_str("<script>")?;
    }
    out.write_str(&escape_xml_text(content))?;
    out.write_str("</script>\n")
}

/// Whether a state's done data is written: params, or content. No params
/// is no `<donedata>`.
fn writes_donedata(state: &State) -> bool {
    match &state.donedata {
        DoneData::Params(list) => !list.is_empty(),
        DoneData::Content(_) => true,
    }
}

/// Whether a chart needs the extension namespace: a quorum on a
/// transition, an extension attribute of the chart, a state or a
/// transition, a custom action anywhere, also inside `<if>` and
/// `<foreach>`, or inline content that names the extension's prefix outside
/// a declaration of its own. It walks what the exporter writes and nothing
/// else, so the namespace is declared exactly when it is used: the chart's
/// data items, every state's data items, done data and invocations, its
/// entry, initial, exit and transition actions, the `<finalize>` of each of
/// its invocations, and of an `<if>` the actions of every branch. Both
/// walks keep their own stack.
fn uses_extension(chart: &Statechart) -> bool {
    let names = |content: &Content| match content {
        Content::Inline(text) => content::names_extension(text),
        Content::Expr(_) => false,
    };
    let data = |model: &DataModel| {
        model.items.iter().any(|item| match &item.value {
            Some(DataValue::Content(text)) => content::names_extension(text),
            _ => false,
        })
    };
    if data(&chart.datamodel) || !chart.extensions.is_empty() {
        return true;
    }
    let mut states: Vec<&State> = chart.states.iter().collect();
    let mut actions: Vec<&Action> = Vec::new();
    while let Some(state) = states.pop() {
        if !state.extensions.is_empty()
            || state
                .transitions
                .iter()
                .any(|t| t.quorum.is_some() || !t.extensions.is_empty())
            || data(&state.datamodel)
        {
            return true;
        }
        if let DoneData::Content(content) = &state.donedata
            && names(content)
        {
            return true;
        }
        let source = |invoke: &Invoke| match &invoke.source {
            Some(InvokeSource::Content(content)) => names(content),
            _ => false,
        };
        if state.invokes.iter().any(source) {
            return true;
        }
        for t in &state.transitions {
            actions.extend(&t.actions);
        }
        actions.extend(&state.on_entry);
        actions.extend(&state.initial_actions);
        actions.extend(&state.on_exit);
        for invoke in &state.invokes {
            actions.extend(&invoke.finalize);
        }
        states.extend(&state.children);
        while let Some(action) = actions.pop() {
            match &action.kind {
                ActionKind::Custom { .. } => return true,
                ActionKind::Assign { value, .. } if names(value) => return true,
                ActionKind::Send {
                    message: SendMessage::Content(content),
                    ..
                } if names(content) => return true,
                ActionKind::If {
                    actions: inner,
                    else_ifs,
                    else_actions,
                    ..
                } => {
                    actions.extend(inner);
                    for branch in else_ifs {
                        actions.extend(&branch.actions);
                    }
                    actions.extend(else_actions.iter().flatten());
                }
                ActionKind::Foreach { actions: inner, .. } => actions.extend(inner),
                _ => {}
            }
        }
    }
    false
}

/// Export a statechart back to W3C SCXML XML.
///
/// Produces a well-formed SCXML document suitable for roundtrip
/// (parse -> modify -> export -> parse again), as [`write_xml`] does; its
/// rustdoc says which charts it refuses and what reads back equal. It
/// returns `write_xml`'s result, which for a `String` is `Err` only for a
/// chart `write_xml` refuses. [`to_xml_with`] writes under a depth limit the
/// caller gives.
///
/// Every state is written with its id. A state `parse_xml` read without one
/// is written with the id the reader generated (`_state1`, `_state2` and so
/// on; section 3.14 allows any unique form). A transition added to the
/// document, or to the chart read back, may then target the state.
pub fn to_xml(chart: &Statechart) -> Result<String> {
    to_xml_with(chart, Depth::DEFAULT)
}

/// [`to_xml`] with `max_depth` in place of [`crate::DEFAULT_MAX_DEPTH`]: it
/// returns [`write_xml_with`]'s result at `max_depth`, and what it writes
/// reads back equal through
/// [`parse_xml_with`](crate::parse::xml::parse_xml_with) with
/// `XmlOptions::default().with_max_depth(max_depth)`. At [`Depth::DEFAULT`]
/// it is `to_xml`.
pub fn to_xml_with(chart: &Statechart, max_depth: Depth) -> Result<String> {
    // Estimate total states from top-level count. Compound/parallel states
    // typically have 3-5 children, so multiply by 4 as a heuristic.
    let estimated_states = chart.states.len() * 4;
    let mut out = String::with_capacity(200 + estimated_states * 120);
    write_xml_with(chart, &mut out, max_depth)?;
    Ok(out)
}

/// The tag of a state that is not a history state.
fn tag_of(state: &State) -> &'static str {
    match state.kind {
        StateKind::Final => "final",
        StateKind::Parallel => "parallel",
        _ => "state",
    }
}

/// Whether a state is written as one empty element: no children, data
/// model, actions, done data, invocations or transitions.
fn is_simple_leaf(state: &State) -> bool {
    state.children.is_empty()
        && state.datamodel.items.is_empty()
        && state.transitions.is_empty()
        && state.on_entry.is_empty()
        && state.on_exit.is_empty()
        && !writes_donedata(state)
        && state.invokes.is_empty()
}

/// The lines of a state written as the walk enters it: a whole
/// `<history>`, a whole empty element, or the opening tag with its data
/// model, its `<initial>`, the entry and exit actions, its done data and
/// the invocations, before the transitions and the children.
fn open_state_xml(
    out: &mut impl fmt::Write,
    state: &State,
    depth: usize,
    cache: &IndentCache,
) -> fmt::Result {
    let level = depth + 1;
    let indent = cache.get(level);

    if let StateKind::History(kind) = state.kind {
        // A history state is written as SCXML defines it: its id, its
        // type and its transitions. The rustdoc of `write_xml` names the
        // fields of the model that are not written here.
        out.write_str(indent)?;
        out.write_str("<history")?;
        attr(out, "id", &state.id)?;
        match kind {
            HistoryKind::Deep => attr(out, "type", "deep")?,
            HistoryKind::Shallow => {} // shallow is default
        }
        write_extensions(out, &state.extensions)?;
        if state.transitions.is_empty() {
            out.write_str("/>\n")?;
        } else {
            out.write_str(">\n")?;
            for t in &state.transitions {
                emit_transition_xml(out, t, level + 1, cache)?;
            }
            out.write_str(indent)?;
            out.write_str("</history>\n")?;
        }
        return Ok(());
    }
    let tag = tag_of(state);

    // Opening tag.
    out.write_str(indent)?;
    out.write_char('<')?;
    out.write_str(tag)?;
    attr(out, "id", &state.id)?;
    // A state's initial list of one id is its `initial` attribute; a longer
    // one is the `<initial>` element below.
    if !writes_initial_element(state)
        && let Some(init) = state.initial.first()
    {
        attr(out, "initial", init)?;
    }
    write_extensions(out, &state.extensions)?;
    if is_simple_leaf(state) {
        out.write_str("/>\n")?;
        return Ok(());
    }
    out.write_str(">\n")?;

    // The state's own data model, its first child, as the chart's is.
    write_datamodel(out, &state.datamodel, level + 1, cache)?;

    // The initial list as `<initial>` with one transition to every id,
    // which holds the initial actions.
    if writes_initial_element(state) {
        let inner = cache.get(level + 1);
        let transition = cache.get(level + 2);
        out.write_str(inner)?;
        out.write_str("<initial>\n")?;
        out.write_str(transition)?;
        out.write_str("<transition")?;
        attr_ids(out, "target", &state.initial)?;
        if state.initial_actions.is_empty() {
            out.write_str("/>\n")?;
        } else {
            out.write_str(">\n")?;
            for action in &state.initial_actions {
                emit_action_xml(out, action, level + 3, cache)?;
            }
            out.write_str(transition)?;
            out.write_str("</transition>\n")?;
        }
        out.write_str(inner)?;
        out.write_str("</initial>\n")?;
    }

    // Entry actions.
    if !state.on_entry.is_empty() {
        out.write_str(indent)?;
        out.write_str("  <onentry>\n")?;
        for action in &state.on_entry {
            emit_action_xml(out, action, level + 2, cache)?;
        }
        out.write_str(indent)?;
        out.write_str("  </onentry>\n")?;
    }

    // Exit actions.
    if !state.on_exit.is_empty() {
        out.write_str(indent)?;
        out.write_str("  <onexit>\n")?;
        for action in &state.on_exit {
            emit_action_xml(out, action, level + 2, cache)?;
        }
        out.write_str(indent)?;
        out.write_str("  </onexit>\n")?;
    }

    // The done data of a final state.
    if writes_donedata(state) {
        let inner = cache.get(level + 1);
        out.write_str(inner)?;
        out.write_str("<donedata>\n")?;
        let child = cache.get(level + 2);
        match &state.donedata {
            DoneData::Params(list) => write_params(out, list, child)?,
            DoneData::Content(content) => write_content(out, content, child)?,
        }
        out.write_str(inner)?;
        out.write_str("</donedata>\n")?;
    }

    // Invocations, each with every field. The transitions follow, each at
    // its place among the children, as the walk of `write_document` writes
    // them.
    for invoke in &state.invokes {
        write_invoke(out, invoke, level + 1, cache)?;
    }
    Ok(())
}

/// An `<invoke>` at indentation level `level`: its attribute pairs, its
/// `autoforward` when set and its namelist as attributes, then its params,
/// its content and its `<finalize>` with its actions.
fn write_invoke(
    out: &mut impl fmt::Write,
    invoke: &Invoke,
    level: usize,
    cache: &IndentCache,
) -> fmt::Result {
    let indent = cache.get(level);
    out.write_str(indent)?;
    out.write_str("<invoke")?;
    pair_attr(out, invoke.invoke_type.as_ref(), "type", "typeexpr")?;
    if let Some(InvokeSource::Src(src)) = &invoke.source {
        pair_attr(out, Some(src), "src", "srcexpr")?;
    }
    pair_attr(out, invoke.id.as_ref(), "id", "idlocation")?;
    if invoke.autoforward {
        attr(out, "autoforward", "true")?;
    }
    // An empty namelist is written as an empty attribute, which reads back
    // as an empty namelist rather than as no params.
    let params: &[Param] = match &invoke.data {
        InvokeData::Namelist(names) => {
            attr_ids(out, "namelist", names)?;
            &[]
        }
        InvokeData::Params(list) => list,
    };
    let content = match &invoke.source {
        Some(InvokeSource::Content(content)) => Some(content),
        _ => None,
    };
    if params.is_empty() && content.is_none() && invoke.finalize.is_empty() {
        return out.write_str("/>\n");
    }
    out.write_str(">\n")?;
    let inner = cache.get(level + 1);
    write_params(out, params, inner)?;
    if let Some(content) = content {
        write_content(out, content, inner)?;
    }
    if !invoke.finalize.is_empty() {
        out.write_str(inner)?;
        out.write_str("<finalize>\n")?;
        for action in &invoke.finalize {
            emit_action_xml(out, action, level + 2, cache)?;
        }
        out.write_str(inner)?;
        out.write_str("</finalize>\n")?;
    }
    out.write_str(indent)?;
    out.write_str("</invoke>\n")
}

/// The closing tag of a state, written as the walk leaves it, after its
/// children; nothing for an empty element or a history state, which is
/// written whole as the walk enters it.
fn close_state_xml(
    out: &mut impl fmt::Write,
    state: &State,
    depth: usize,
    cache: &IndentCache,
) -> fmt::Result {
    if is_simple_leaf(state) || matches!(state.kind, StateKind::History(_)) {
        return Ok(());
    }
    out.write_str(cache.get(depth + 1))?;
    out.write_str("</")?;
    out.write_str(tag_of(state))?;
    out.write_str(">\n")
}

fn emit_transition_xml(
    out: &mut impl fmt::Write,
    t: &Transition,
    depth: usize,
    cache: &IndentCache,
) -> fmt::Result {
    let indent = cache.get(depth);

    out.write_str(indent)?;
    out.write_str("<transition")?;
    if let Some(ref event) = t.event {
        attr(out, "event", event)?;
    }
    if let Some(ref guard) = t.guard {
        attr(out, "cond", guard)?;
    }
    if !t.targets.is_empty() {
        // Multiple targets are space-separated in one attribute.
        attr_ids(out, "target", &t.targets)?;
    }
    if t.transition_type == TransitionType::Internal {
        attr(out, "type", "internal")?;
    }
    if let Some(delay) = &t.delay {
        attr(out, "delay", delay)?;
    }
    if let Some(quorum) = t.quorum {
        attr(out, "gnomes:quorum", &quorum.to_string())?;
    }
    write_extensions(out, &t.extensions)?;

    if t.actions.is_empty() {
        out.write_str("/>\n")
    } else {
        out.write_str(">\n")?;
        for action in &t.actions {
            emit_action_xml(out, action, depth + 1, cache)?;
        }
        out.write_str(indent)?;
        out.write_str("</transition>\n")
    }
}

/// One step of writing executable content: the emitter keeps its own stack
/// of steps, so writing nested `<if>` and `<foreach>` takes no call stack in
/// proportion to their depth.
enum Step<'a> {
    /// Write an action at an indentation level.
    Action(&'a Action, usize),
    /// Write `<elseif cond=".."/>`, or `<else/>` when there is no guard, at
    /// the indentation level of its `<if>`.
    Branch(Option<&'a str>, usize),
    /// Write a closing tag at an indentation level.
    Close(&'static str, usize),
}

/// Write one action, with the actions nested in it, at indentation level
/// `depth`.
fn emit_action_xml(
    out: &mut impl fmt::Write,
    action: &Action,
    depth: usize,
    cache: &IndentCache,
) -> fmt::Result {
    let mut steps = vec![Step::Action(action, depth)];
    while let Some(step) = steps.pop() {
        match step {
            Step::Action(action, depth) => {
                emit_one_action_xml(out, action, depth, cache, &mut steps)?
            }
            Step::Branch(guard, depth) => {
                out.write_str(cache.get(depth))?;
                match guard {
                    Some(guard) => {
                        out.write_str("  <elseif")?;
                        attr(out, "cond", guard)?;
                        out.write_str("/>\n")?;
                    }
                    None => out.write_str("  <else/>\n")?,
                }
            }
            Step::Close(tag, depth) => {
                out.write_str(cache.get(depth))?;
                out.write_str("</")?;
                out.write_str(tag)?;
                out.write_str(">\n")?;
            }
        }
    }
    Ok(())
}

/// Write one action at indentation level `depth`; push the steps for the
/// actions nested in it, last first, onto `steps`.
fn emit_one_action_xml<'a>(
    out: &mut impl fmt::Write,
    action: &'a Action,
    depth: usize,
    cache: &IndentCache,
    steps: &mut Vec<Step<'a>>,
) -> fmt::Result {
    let indent = cache.get(depth);
    match &action.kind {
        ActionKind::Raise { event } => {
            out.write_str(indent)?;
            out.write_str("<raise")?;
            attr(out, "event", event)?;
            out.write_str("/>\n")
        }
        ActionKind::Send {
            message,
            target,
            send_type,
            id,
            delay,
        } => {
            out.write_str(indent)?;
            out.write_str("<send")?;
            if let SendMessage::Event { event, .. } = message {
                pair_attr(out, Some(event), "event", "eventexpr")?;
            }
            pair_attr(out, target.as_ref(), "target", "targetexpr")?;
            pair_attr(out, send_type.as_ref(), "type", "typeexpr")?;
            pair_attr(out, id.as_ref(), "id", "idlocation")?;
            pair_attr(out, delay.as_ref(), "delay", "delayexpr")?;
            let inner = cache.get(depth + 1);
            match message {
                SendMessage::Event {
                    namelist, params, ..
                } => {
                    if !namelist.is_empty() {
                        attr_ids(out, "namelist", namelist)?;
                    }
                    if params.is_empty() {
                        return out.write_str("/>\n");
                    }
                    out.write_str(">\n")?;
                    write_params(out, params, inner)?;
                }
                SendMessage::Content(content) => {
                    out.write_str(">\n")?;
                    write_content(out, content, inner)?;
                }
            }
            out.write_str(indent)?;
            out.write_str("</send>\n")
        }
        ActionKind::Assign { location, value } => {
            out.write_str(indent)?;
            out.write_str("<assign")?;
            attr(out, "location", location)?;
            match value {
                Content::Expr(expr) => {
                    attr(out, "expr", expr)?;
                    out.write_str("/>\n")
                }
                Content::Inline(text) => {
                    out.write_char('>')?;
                    out.write_str(text)?;
                    out.write_str("</assign>\n")
                }
            }
        }
        ActionKind::Log { label, expr } => {
            out.write_str(indent)?;
            out.write_str("<log")?;
            if let Some(l) = label {
                attr(out, "label", l)?;
            }
            if let Some(e) = expr {
                attr(out, "expr", e)?;
            }
            out.write_str("/>\n")
        }
        ActionKind::Cancel { sendid } => {
            out.write_str(indent)?;
            out.write_str("<cancel")?;
            pair_attr(out, Some(sendid), "sendid", "sendidexpr")?;
            out.write_str("/>\n")
        }
        ActionKind::If {
            cond,
            actions,
            else_ifs,
            else_actions,
        } => {
            out.write_str(indent)?;
            out.write_str("<if")?;
            attr(out, "cond", cond)?;
            out.write_str(">\n")?;
            // The steps in document order, pushed last first: the `<if>`'s
            // actions, each `<elseif>` with its actions, then `<else/>` and
            // its actions.
            let mut inner: Vec<Step<'_>> =
                actions.iter().map(|a| Step::Action(a, depth + 1)).collect();
            for branch in else_ifs {
                inner.push(Step::Branch(Some(&branch.cond), depth));
                inner.extend(branch.actions.iter().map(|a| Step::Action(a, depth + 1)));
            }
            if let Some(list) = else_actions {
                inner.push(Step::Branch(None, depth));
                inner.extend(list.iter().map(|a| Step::Action(a, depth + 1)));
            }
            inner.push(Step::Close("if", depth));
            steps.extend(inner.into_iter().rev());
            Ok(())
        }
        ActionKind::Foreach {
            array,
            item,
            index,
            actions,
        } => {
            out.write_str(indent)?;
            out.write_str("<foreach")?;
            attr(out, "array", array)?;
            attr(out, "item", item)?;
            if let Some(idx) = index {
                attr(out, "index", idx)?;
            }
            if actions.is_empty() {
                out.write_str("/>\n")
            } else {
                out.write_str(">\n")?;
                steps.push(Step::Close("foreach", depth));
                steps.extend(actions.iter().rev().map(|a| Step::Action(a, depth + 1)));
                Ok(())
            }
        }
        ActionKind::Script { content } => {
            out.write_str(indent)?;
            write_script(out, content)
        }
        ActionKind::Custom { name, params } => {
            // The name and the params are attribute values, never markup, so
            // any name reads back as itself.
            out.write_str(indent)?;
            out.write_str("<gnomes:action")?;
            attr(out, "name", name)?;
            if params.is_empty() {
                return out.write_str("/>\n");
            }
            out.write_str(">\n")?;
            let inner = cache.get(depth + 1);
            for (key, value) in params {
                out.write_str(inner)?;
                out.write_str("<gnomes:param")?;
                attr(out, "name", key)?;
                attr(out, "value", value)?;
                out.write_str("/>\n")?;
            }
            out.write_str(indent)?;
            out.write_str("</gnomes:action>\n")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{State, Transition};

    #[test]
    fn xml_output_is_well_formed() {
        let chart = Statechart::new(
            "draft",
            vec![
                {
                    let mut s = State::atomic("draft");
                    s.transitions.push(Transition::new("submit", "done"));
                    s
                },
                State::final_state("done"),
            ],
        );

        let xml = to_xml(&chart).unwrap();
        assert!(xml.contains("<?xml"));
        assert!(xml.contains("<scxml"));
        assert!(xml.contains("initial=\"draft\""));
        assert!(xml.contains("<state id=\"draft\""));
        assert!(xml.contains("<transition event=\"submit\" target=\"done\""));
        assert!(xml.contains("<final id=\"done\""));
        assert!(xml.contains("</scxml>"));
    }

    /// A chart whose state `s{states}`, `states` levels down, has one entry
    /// action: `actions` levels of `<if>` around a custom action with one
    /// parameter.
    fn deep_parameter(states: usize, actions: usize) -> Statechart {
        let mut action = Action::custom("leaf");
        if let ActionKind::Custom { params, .. } = &mut action.kind {
            params.push(("k".into(), "v".into()));
        }
        for _ in 0..actions {
            action = Action {
                kind: ActionKind::If {
                    cond: "c".into(),
                    actions: vec![action],
                    else_ifs: Vec::new(),
                    else_actions: None,
                },
            };
        }
        let mut state = State::atomic(format!("s{states}"));
        state.on_entry.push(action);
        for i in (0..states).rev() {
            let initial = state.id.clone();
            state = State::compound(format!("s{i}"), initial, vec![state]);
        }
        Statechart::new("s0", vec![state])
    }

    /// The number of spaces before the parameter line of `xml`.
    fn parameter_indent(xml: &str) -> usize {
        let line = xml
            .lines()
            .find(|l| l.trim_start().starts_with("<gnomes:param"))
            .unwrap_or_default();
        line.len() - line.trim_start().len()
    }

    #[test]
    fn the_deepest_line_of_a_chart_that_reads_back_is_indented_in_full() {
        // A custom action's parameter at the action bound, in a state at the
        // depth limit: the deepest line of a chart that reads back. The state
        // stands at level DEFAULT_MAX_DEPTH + 1, its entry actions two levels
        // deeper, the action inside the `<if>`s MAX_ACTION_DEPTH levels deeper
        // again, and its parameter one more.
        let level = crate::DEFAULT_MAX_DEPTH + 1 + 2 + crate::MAX_ACTION_DEPTH + 1;
        let deepest = deep_parameter(crate::DEFAULT_MAX_DEPTH, crate::MAX_ACTION_DEPTH);
        let xml = to_xml(&deepest).unwrap();
        assert_eq!(parameter_indent(&xml), 2 * level);
        let read = crate::parse_xml(&xml);
        assert!(read.is_ok(), "{read:?}");
        // The same action in the `<finalize>` of an invocation of that state
        // stands one level deeper: the invocation is a child of the state and
        // its actions are inside `<finalize>`.
        let mut in_finalize = deepest.clone();
        let mut state = &mut in_finalize.states[0];
        while !state.children.is_empty() {
            state = &mut state.children[0];
        }
        let action = state.on_entry.remove(0);
        state.invokes.push(Invoke {
            finalize: vec![action],
            ..Invoke::new()
        });
        let xml = to_xml(&in_finalize).unwrap();
        assert_eq!(parameter_indent(&xml), 2 * (level + 1));
        assert_eq!(crate::parse_xml(&xml), Ok(in_finalize));
        // One level of actions more would not read back, and is refused.
        let deeper = deep_parameter(crate::DEFAULT_MAX_DEPTH, crate::MAX_ACTION_DEPTH + 1);
        assert_eq!(
            to_xml(&deeper),
            Err(ScxmlError::LimitExceeded {
                what: Limit::ActionNesting,
                limit: crate::MAX_ACTION_DEPTH,
                actual: crate::MAX_ACTION_DEPTH + 1,
            })
        );
    }

    #[test]
    fn a_refused_chart_writes_nothing() {
        // A chart whose last state is refused: everything before it would be
        // written if the writer wrote as it checked.
        let mut last = State::atomic("z");
        last.kind = StateKind::Compound;
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.on_entry.push(Action::raise("e"));
                    s.transitions.push(Transition::new("go", "z"));
                    s
                },
                last,
            ],
        );
        let mut out = String::new();
        assert_eq!(
            write_xml(&chart, &mut out),
            Err(ScxmlError::CompoundNoInitial("z".into()))
        );
        assert!(out.is_empty(), "{out}");
    }

    #[test]
    fn to_xml_returns_the_crate_result() {
        let chart = Statechart::new("a", vec![State::final_state("a")]);
        let xml: crate::Result<String> = to_xml(&chart);
        assert!(xml.is_ok_and(|text| text.contains("<final id=\"a\"")));
    }

    #[test]
    fn a_failing_writer_is_an_output_refusal() {
        /// A writer that refuses its first write.
        struct Refusing;
        impl fmt::Write for Refusing {
            fn write_str(&mut self, _: &str) -> fmt::Result {
                Err(fmt::Error)
            }
        }
        let chart = Statechart::new("a", vec![State::final_state("a")]);
        let refused = write_xml(&chart, &mut Refusing);
        assert_eq!(refused, Err(crate::ScxmlError::OutputRefused));
        let text = crate::ScxmlError::OutputRefused.to_string();
        assert!(!text.contains("XML parse error"), "{text}");
    }

    #[test]
    fn write_xml_matches_to_xml() {
        let chart = Statechart::new(
            "a",
            vec![
                {
                    let mut s = State::atomic("a");
                    s.transitions.push(Transition::new("go", "b"));
                    s
                },
                State::final_state("b"),
            ],
        );

        let from_to = to_xml(&chart).unwrap();
        let mut from_write = String::new();
        write_xml(&chart, &mut from_write).unwrap();
        assert_eq!(from_to, from_write);
    }
}
