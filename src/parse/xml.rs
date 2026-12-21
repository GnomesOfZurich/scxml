use compact_str::CompactString;
use quick_xml::Reader;
use quick_xml::XmlVersion;
use quick_xml::escape::resolve_xml_entity;
use quick_xml::events::{BytesRef, BytesStart, Event};

use crate::error::{Result, ScxmlError};
use crate::model::*;

use crate::model::action::MAX_ACTION_DEPTH;
use crate::model::statechart::Extension;
use crate::model::{is_xml_space, xml_tokens};

use std::borrow::Cow;

use quick_xml::events::attributes::{AttrError, Attribute};
use quick_xml::name::{
    Namespace, NamespaceError, NamespaceResolver, PrefixDeclaration, ResolveResult,
};

use crate::error::{Bounded, Field, IdKind, Limit, TextFault, Warning, bounded};
use crate::parse::sanitize::InputLimits;
pub use crate::parse::span::{Span, SpanTable};
use crate::parse::span::{SpanBuilder, StateSpans};
use crate::parse::xml_syntax::{
    Replacement, TagFault, char_name, first_non_ncname_char, is_ncname, is_qualified_name,
    is_xml_char, resolve_reference, tag_fault,
};

/// The SCXML namespace.
const SCXML_NS: &str = "http://www.w3.org/2005/07/scxml";
/// The namespace of the extension attributes and elements.
const EXT_NS: &str = "http://gnomes.dev/scxml";
/// The prefix of the extension's canonical names, whatever prefix a
/// document binds its namespace to.
const EXT_PREFIX: &str = "gnomes";
/// The longest element or attribute name the untrusted path accepts.
const MAX_NAME_BYTES: usize = 256;
/// How much of a reader message an error shows.
const READER_MESSAGE_CHARS: usize = 256;
/// The most attributes of one tag whose names the reader compares itself
/// for a repeat, on the stack; the tokenizer's own check reads a tag with
/// more.
const SCANNED_ATTRIBUTES: usize = 16;

/// Parse a W3C SCXML XML document into a [`Statechart`].
///
/// Reads every W3C SCXML element into the model: `<scxml>`, `<state>`,
/// `<parallel>`, `<final>`, `<history>`, `<transition>`, `<initial>`,
/// `<onentry>`, `<onexit>`, `<datamodel>`, `<data>`, `<raise>`, `<send>`,
/// `<assign>`, `<log>`, `<cancel>`, `<if>`/`<elseif>`/`<else>`,
/// `<foreach>`, `<script>`, `<invoke>` with its `<finalize>`, `<param>`,
/// `<content>` and `<donedata>`, and the extension (namespace
/// `http://gnomes.dev/scxml`): the `gnomes:quorum` attribute on
/// `<transition>` and the `<gnomes:action>` element with `<gnomes:param>`
/// children. Any other attribute of the extension on `<scxml>`, `<state>`,
/// `<parallel>`, `<final>`, `<history>` or `<transition>` (not the one of an
/// `<initial>`) is kept, in document order, as the element's
/// [`Extension`] data; one elsewhere,
/// where the model has no place for it, is skipped (and refused by
/// `sanitize::parse_untrusted`), and so is `gnomes:quorum` anywhere but on
/// a `<transition>`.
///
/// Executable content elements are stored as action descriptors, never
/// executed. An unknown element inside `<onentry>`, `<onexit>`,
/// `<transition>`, `<if>`, `<foreach>` or `<finalize>` becomes a custom
/// action named by its qualified name as written, its attributes not read;
/// elsewhere unknown elements and elements of other namespaces are skipped.
/// An SCXML element of the list above that stands where the reader does
/// not read it is [`ScxmlError::UnexpectedElement`] naming it and its
/// parent: a `<transition>` directly inside `<scxml>`, a `<state>` inside
/// `<history>` or `<datamodel>`, a `<state>`, `<data>` or `<invoke>` among
/// actions, an element inside `<raise>`, `<log>`, `<cancel>`, `<elseif>` or
/// `<else>`, and so on.
///
/// Of each element the reader keeps every attribute SCXML 1.0 defines for
/// it, and of `<transition>` the crate's own `delay`; an unprefixed
/// attribute the element does not define is
/// [`ScxmlError::UnexpectedAttribute`], and an attribute in another
/// namespace is skipped (Namespaces in XML 1.0 gives it no meaning here).
/// A `<send>` keeps its message (`event`, `eventexpr` or a `<content>`,
/// with `namelist` and its `<param>` children), `target`, `type`, `id` and
/// `delay`, each as a value or as an expression; one with none of `event`,
/// `eventexpr` and `<content>` is [`ScxmlError::MissingAttribute`]. A
/// `<cancel>` keeps `sendid` or `sendidexpr`, an `<assign>` its `expr` or
/// its content, and an `<invoke>`, read into its state's
/// [`State::invokes`], its `type`, its source (`src`, `srcexpr` or a
/// `<content>`), `id` or `idlocation`, `autoforward` (`true` or `false`),
/// its data (`namelist` or `<param>` children) and its `<finalize>`. A
/// state's `<donedata>` is a `<content>` or one or more `<param>`; an empty
/// one is [`ScxmlError::MissingElement`]. The chart's `<script>` is
/// [`Statechart::script`], one with `src` is `UnexpectedAttribute`, and
/// `datamodel` is [`Statechart::datamodel_language`]. Content written
/// inside `<data>`, `<assign>` and `<content>` is kept as written, markup
/// and references included. Where SCXML allows one of two forms (an
/// attribute and its `expr` form, `event` and `<content>`, `namelist` and
/// `<param>` on an invoke, `src` and `<content>`), the second in document
/// order is refused: an attribute by `UnexpectedAttribute`, an element by
/// `UnexpectedElement`, and content beside an `expr` or `src` by
/// `UnexpectedAttribute` naming the attribute.
///
/// # Namespaces
///
/// Elements are matched by namespace and local name. An element in no
/// namespace is read as an SCXML element, so a document without any `xmlns`
/// parses. The document element must be `<scxml>` in the SCXML namespace (or
/// in none), and only comments, processing instructions and whitespace may
/// follow it. A prefix is bound to the value of its declaration with the
/// references replaced, which is how XML defines the namespace name
/// (Namespaces in XML 1.0, section 3), so a namespace written with character
/// references is the namespace they spell. The extension is matched by its
/// namespace under any prefix, and a prefix no declaration binds is an
/// error, `gnomes` included (Namespaces in XML 1.0, section 5, Prefix
/// Declared); a document that writes the extension declares
/// `xmlns:gnomes="http://gnomes.dev/scxml"` or binds another prefix to that
/// namespace. The prefix `gnomes` bound to another namespace is an ordinary
/// prefix of that namespace, whose attributes the reader does not read.
///
/// # Strictness
///
/// Attribute syntax errors, element and attribute names that are not XML
/// names, a `gnomes:quorum` that is not a decimal number from 1 to
/// 4294967295, a transition `type` other than `internal` or `external`, a
/// history `type` other than `shallow` or `deep` and a `binding` other than
/// `early` or `late` are errors, as are an `<if>` or `<elseif>` without
/// `cond` ([`ScxmlError::MissingAttribute`]), an `<elseif>` or `<else>` after
/// the `<else>` of its `<if>` ([`ScxmlError::UnexpectedElement`]), a
/// DOCTYPE declaration inside or after the document element (one before it
/// is accepted and not read), a
/// `<history>` directly inside `<scxml>` and a character that XML 1.0 does not
/// allow (a control character other than tab, LF and CR, or U+FFFE or
/// U+FFFF), written as itself or as a character reference, anywhere in the
/// document. So is markup that is not well-formed (XML 1.0 and Namespaces
/// in XML 1.0) where the tokenizer leaves the rule to its caller, anywhere
/// in the document, inline content and skipped elements included: `]]>` in
/// character data, a comment that holds `--` or ends in `-`, an XML
/// declaration anywhere but at the start of the document, a processing
/// instruction whose target is `xml` in any case or not a name without a
/// colon, an attribute that follows the one before it without white space,
/// a `<` in an attribute value, two attributes of one tag with one
/// namespace and local name, and a prefix declared with the empty namespace
/// name; each is [`ScxmlError::Xml`] with its line and column. A reference
/// is replaced only when it is a character reference
/// to a character XML allows or one of the five entities XML predefines
/// (`lt`, `gt`, `amp`, `apos`, `quot`); any other reference is an error
/// wherever it stands, in an attribute value, in script text or in text the
/// reader does not keep, also when a DOCTYPE declares the entity, since the
/// reader does not read entity declarations. Which references resolve does
/// not depend on the features quick-xml is built with. An `initial`
/// attribute is a list of ids separated by XML whitespace, every one kept in
/// order, and one with no id is [`ScxmlError::InvalidAttribute`]. An
/// `<initial>` element sets the default entry of its state: it holds
/// exactly one `<transition>`, whose targets are kept in order and whose
/// content is read as the state's [`State::initial_actions`], with no event,
/// cond, delay or quorum, and it may not be combined with an `initial`
/// attribute. An initial on a `<parallel>`, a `<final>` or
/// a `<state>` without child states is [`ScxmlError::InitialNotAllowed`].
/// A document without an `initial` on `<scxml>` reads to an empty list, the
/// default entry into the first top-level state.
///
/// The `id` of a state or a data item is read without the white space
/// around it. One that is then empty or holds white space is refused, and
/// so is a data id declared twice anywhere in the document.
///
/// Ids are NCNames, as the Recommendation types them (`xsd:ID` and
/// `xsd:IDREF`): XML names of any script, without a colon, that start with
/// a letter or `_`. The rule holds for the id of a state, a data item, a
/// send and an invocation, and for each id of an `initial`, a `target` and
/// the `sendid` of a `<cancel>`. An id that is not an NCName, such as `2`,
/// `-a` or `a:b`, is [`ScxmlError::UnsafeIdentifier`], naming the field,
/// the id and its first character that breaks the rule. The id of a send
/// or an invocation and a `sendid` are read without the white space around
/// them; one that is then empty is kept empty and not checked.
///
/// A `<data>` must carry an `id`. A `<state>`, `<parallel>`, `<final>` or
/// `<history>` need not (section 3.14): the reader gives it the id
/// `_state1`, `_state2` and so on, in document order. A generated id is
/// never a name the document writes as an id or names in an `initial`, a
/// `target` or a `sendid`, so no transition targets the state. Nor does it
/// match such a name in its ASCII letters and digits, read without case,
/// so the code generator gives the state a Rust name of its own. A warning
/// or refusal raised while the reader reads such a state names it by the
/// empty id.
///
/// The `name` of `<scxml>`, `<param>`, `<gnomes:action>` and
/// `<gnomes:param>` is read without the white space around it, as SCXML's
/// `xsd:NMTOKEN` collapses it. The data of several top-level `<datamodel>`
/// blocks joins the chart's data list in document order, and a state's
/// `<datamodel>` goes to that state's [`State::datamodel`]. A `<data>` holds
/// at most one of `expr`, `src` and content: its content, as written between
/// its tags with references not replaced, is [`DataValue::Content`], and
/// content that is only XML white space is none. Both `expr` and `src` are
/// [`ScxmlError::UnexpectedAttribute`] naming `src`, and content beside
/// either is the same naming that attribute. Script text keeps its
/// entity and character references and its inner whitespace, and the
/// whitespace at its ends too when `xml:space="preserve"` is in force for it,
/// on the `<script>` itself or inherited from an ancestor (XML 1.0 section
/// 2.10); the value is read with its references replaced and the whitespace
/// around it removed, and a value other than `preserve` or `default` leaves
/// the inherited one in force. A parse error
/// that reports markup ends with its line and column.
///
/// # Bounds
///
/// This function bounds the nesting of states at [`crate::DEFAULT_MAX_DEPTH`]
/// (a top-level state is at depth 0) and refuses a deeper state with
/// [`ScxmlError::DepthLimitExceeded`], and it bounds the nesting of actions
/// through `<if>` and `<foreach>` at 32 levels. The XML reader refuses more
/// than 128 namespace declarations in scope at once and elements nested
/// deeper than 65,535 levels, also inside a skipped element. It does not
/// bound the input size, the number of states, transitions, actions and
/// targets, or the length of an attribute value: for input from an
/// untrusted source use
/// [`parse_untrusted`](crate::parse::sanitize::parse_untrusted). To read
/// deeper with no other bound, use [`parse_xml_with`] with
/// [`XmlOptions::with_max_depth`].
///
/// It is [`parse_xml_with`] with [`XmlOptions::default()`], keeping the chart
/// alone.
pub fn parse_xml(xml: &str) -> Result<Statechart> {
    read_chart(xml, &XmlOptions::default())
}

/// The chart of [`parse_xml_with`] alone, read without the span table,
/// which the caller does not keep: the reader moves no cursor over the
/// source for the spans and records none. It still records the warnings,
/// and drops them.
pub(crate) fn read_chart(xml: &str, options: &XmlOptions) -> Result<Statechart> {
    read(xml, &ParseBounds::from_options(options), false).map(|(chart, _, _)| chart)
}

/// Parse a W3C SCXML XML document with the given options.
///
/// The one XML entry: [`parse_xml`] reads with [`XmlOptions::default()`] and
/// [`parse_untrusted`](crate::parse::sanitize::parse_untrusted) with
/// [`XmlOptions::untrusted`], then runs
/// [`check`](crate::parse::sanitize::check) on the chart. This function runs
/// no check of its own beyond the reader's rules, which are those of
/// [`parse_xml`].
///
/// # Bounds
///
/// Without limits, it bounds what [`parse_xml`] bounds and refuses what
/// [`parse_xml`] refuses, with the depth of [`XmlOptions::max_depth`]: states
/// nested at most [`crate::DEFAULT_MAX_DEPTH`] levels, or the depth
/// [`XmlOptions::with_max_depth`] sets, up to [`crate::Depth::CEILING`], and
/// actions at most 32 levels; a deeper state is
/// [`ScxmlError::DepthLimitExceeded`]. With limits
/// ([`XmlOptions::with_limits`]), it applies every bound of [`InputLimits`]
/// while it reads: an input longer than [`InputLimits::max_input_bytes`] is
/// refused before it is read; a state deeper than
/// [`InputLimits::max_depth`], which may lie anywhere up to
/// [`crate::Depth::CEILING`] and governs whatever
/// [`XmlOptions::with_max_depth`] set, is
/// [`ScxmlError::DepthLimitExceeded`]; the
/// states, transitions and actions over their counts, the transition
/// targets and initial ids over [`InputLimits::max_targets`], the targets
/// of one transition or the ids of one initial list over
/// [`InputLimits::max_targets_per_transition`], and an attribute value over
/// [`InputLimits::max_attribute_bytes`] (measured as written, before it is
/// normalised) are [`ScxmlError::LimitExceeded`]. With limits it also refuses
/// element and attribute names over 256 bytes, any extension element it does
/// not read where it stands, and an extension attribute where the model has
/// no place for it, as [`parse_xml`] describes. The DOCTYPE rule is
/// [`XmlOptions::doctype`].
pub fn parse_xml_with(xml: &str, options: &XmlOptions) -> Result<ParsedXml> {
    let (chart, warnings, spans) = read(xml, &ParseBounds::from_options(options), true)?;
    Ok(ParsedXml {
        chart,
        warnings,
        spans,
    })
}

/// The options of [`parse_xml_with`]: the limits it applies, if any, its
/// depth limit and its DOCTYPE rule.
///
/// `XmlOptions::default()` is what [`parse_xml`] reads with: no input-size,
/// count or length bound, states nested at most
/// [`crate::DEFAULT_MAX_DEPTH`] levels, and a DOCTYPE accepted before the
/// document element ([`Doctype::BeforeRoot`]). [`XmlOptions::untrusted`] is
/// what [`parse_untrusted`](crate::parse::sanitize::parse_untrusted) reads
/// with.
///
/// Without limits, [`XmlOptions::with_max_depth`] sets the depth limit. With
/// limits ([`XmlOptions::with_limits`], [`XmlOptions::untrusted`]),
/// [`InputLimits::max_depth`] is the depth limit: it replaces any depth
/// [`XmlOptions::with_max_depth`] set before, and a later
/// [`XmlOptions::with_max_depth`] returns the options unchanged.
/// [`XmlOptions::max_depth`] returns the depth limit in force.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Default)]
pub struct XmlOptions {
    limits: Option<InputLimits>,
    /// The depth the reader applies: the limits' own when there are limits.
    max_depth: crate::Depth,
    doctype: Doctype,
}

impl XmlOptions {
    /// The options of [`parse_untrusted`](crate::parse::sanitize::parse_untrusted):
    /// every bound of `limits`, and a DOCTYPE refused wherever it stands
    /// ([`Doctype::Refuse`]).
    pub fn untrusted(limits: InputLimits) -> Self {
        Self {
            max_depth: limits.max_depth(),
            limits: Some(limits),
            doctype: Doctype::Refuse,
        }
    }

    /// The limits the reader applies, `None` for the bounds of [`parse_xml`].
    pub fn limits(&self) -> Option<&InputLimits> {
        self.limits.as_ref()
    }

    /// The same options reading with `limits`: every bound of
    /// [`InputLimits`], names over 256 bytes refused, and extension markup
    /// the reader neither reads nor keeps refused. The depth limit is
    /// [`InputLimits::max_depth`], whatever
    /// [`with_max_depth`](Self::with_max_depth) set before or after. The
    /// DOCTYPE rule stays as it was.
    pub fn with_limits(self, limits: InputLimits) -> Self {
        Self {
            max_depth: limits.max_depth(),
            limits: Some(limits),
            ..self
        }
    }

    /// The deepest state the reader keeps (a top-level state is at depth 0):
    /// [`InputLimits::max_depth`] with limits, otherwise the depth
    /// [`with_max_depth`](Self::with_max_depth) set, and
    /// [`crate::DEFAULT_MAX_DEPTH`] by default.
    pub const fn max_depth(&self) -> crate::Depth {
        self.max_depth
    }

    /// The same options reading states nested at most `depth` levels, which
    /// may lie anywhere up to [`Depth::CEILING`](crate::Depth::CEILING); a
    /// deeper state is [`ScxmlError::DepthLimitExceeded`].
    ///
    /// Without limits this is the only bound it changes: the reader bounds
    /// and refuses nothing else that [`parse_xml`] does not, so a document
    /// no deeper than `depth` that [`parse_xml`] reads is read the same way
    /// here, with the same warnings. A `depth` below
    /// [`crate::DEFAULT_MAX_DEPTH`] narrows the reader: a document
    /// [`parse_xml`] reads with a state deeper than `depth` is refused here.
    /// With limits, [`InputLimits::max_depth`] governs and
    /// the options are returned unchanged; set the depth there with
    /// [`InputLimits::with_max_depth`].
    ///
    /// ```rust
    /// use scxml::parse::xml::{XmlOptions, parse_xml_with};
    /// use scxml::{Depth, ScxmlError, parse_xml, stats};
    ///
    /// // A chain of 81 states, the innermost at depth 80.
    /// let mut xml = String::from(
    ///     r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" initial="s0">"#,
    /// );
    /// for level in 0..80 {
    ///     xml.push_str(&format!(r#"<state id="s{level}">"#));
    /// }
    /// xml.push_str(r#"<final id="s80"/>"#);
    /// xml.push_str(&"</state>".repeat(80));
    /// xml.push_str("</scxml>");
    ///
    /// assert!(matches!(
    ///     parse_xml(&xml),
    ///     Err(ScxmlError::DepthLimitExceeded { limit: 64, .. })
    /// ));
    /// let deep = XmlOptions::default().with_max_depth(Depth::new(100).unwrap());
    /// let parsed = parse_xml_with(&xml, &deep).unwrap();
    /// assert_eq!(stats(&parsed.chart).max_depth, 80);
    /// ```
    pub const fn with_max_depth(mut self, depth: crate::Depth) -> Self {
        if self.limits.is_none() {
            self.max_depth = depth;
        }
        self
    }

    /// Where the reader accepts a DOCTYPE declaration.
    pub const fn doctype(&self) -> Doctype {
        self.doctype
    }

    /// The same options with another DOCTYPE rule.
    pub const fn with_doctype(mut self, doctype: Doctype) -> Self {
        self.doctype = doctype;
        self
    }
}

/// Where [`parse_xml_with`] accepts a DOCTYPE declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Doctype {
    /// Before the document element, where XML allows one, and not read; a
    /// DOCTYPE inside or after the document element is not well-formed and
    /// is refused as [`ScxmlError::Xml`]. What [`parse_xml`] reads with.
    #[default]
    BeforeRoot,
    /// Nowhere: a DOCTYPE anywhere in the document, in any letter case, is
    /// [`ScxmlError::ForbiddenDeclaration`]. What
    /// [`parse_untrusted`](crate::parse::sanitize::parse_untrusted) reads with.
    Refuse,
}

/// What [`parse_xml_with`] returns: the chart, what the reader noticed and
/// did not refuse, and where the chart's parts stand in the source.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedXml {
    /// The chart read.
    pub chart: Statechart,
    /// What the reader skipped, in document order: each element it does not
    /// read and skips with its content, as one [`Warning::SkippedElement`],
    /// and each attribute in another namespace (`xml:space` aside) and,
    /// without limits, each extension attribute it neither reads nor keeps,
    /// as [`Warning::SkippedAttribute`]. Nothing inside a skipped element or
    /// inside content kept as written is warned.
    pub warnings: Vec<Warning>,
    /// Where the chart's states, transitions and actions stand in the source.
    pub spans: SpanTable,
}

/// The bounds and the strictness of one parse.
#[derive(Debug, Clone)]
pub(crate) struct ParseBounds {
    /// Refuse an input longer than this many bytes.
    pub(crate) max_input_bytes: Option<usize>,
    /// Refuse a state deeper than this (a top-level state is at depth 0).
    pub(crate) max_depth: usize,
    /// Refuse an action deeper than this (a top-level action is at depth 0).
    pub(crate) max_action_depth: usize,
    /// Refuse the state, transition or action that exceeds the count.
    pub(crate) max_states: Option<usize>,
    pub(crate) max_transitions: Option<usize>,
    pub(crate) max_actions: Option<usize>,
    /// Refuse the transition target or initial id that exceeds the count of
    /// every target and initial id read so far.
    pub(crate) max_targets: Option<usize>,
    /// Refuse a transition with more targets, or an initial list with more
    /// ids, than this.
    pub(crate) max_targets_per_transition: Option<usize>,
    /// Refuse an attribute value longer than this as written.
    pub(crate) max_attribute_bytes: Option<usize>,
    /// The untrusted path: refuse names over 256 bytes, and any extension
    /// attribute or element the parser neither reads nor keeps there.
    pub(crate) untrusted: bool,
    /// Refuse a DOCTYPE declaration wherever it stands.
    pub(crate) refuse_doctype: bool,
}

impl ParseBounds {
    /// Bounds of [`parse_xml`]: state nesting only.
    pub(crate) fn trusted(max_depth: usize) -> Self {
        Self {
            max_input_bytes: None,
            max_depth,
            max_action_depth: MAX_ACTION_DEPTH,
            max_states: None,
            max_transitions: None,
            max_actions: None,
            max_targets: None,
            max_targets_per_transition: None,
            max_attribute_bytes: None,
            untrusted: false,
            refuse_doctype: false,
        }
    }

    /// Bounds of [`parse_xml_with`]: those of [`parse_xml`] at the options'
    /// depth without limits, every bound of the limits with them.
    fn from_options(options: &XmlOptions) -> Self {
        let mut bounds = match options.limits() {
            None => Self::trusted(options.max_depth().get()),
            Some(limits) => Self {
                max_input_bytes: Some(limits.max_input_bytes()),
                max_depth: limits.max_depth().get(),
                max_action_depth: MAX_ACTION_DEPTH,
                max_states: Some(limits.max_states()),
                max_transitions: Some(limits.max_transitions()),
                max_actions: Some(limits.max_actions()),
                max_targets: Some(limits.max_targets()),
                max_targets_per_transition: Some(limits.max_targets_per_transition()),
                max_attribute_bytes: Some(limits.max_attribute_bytes()),
                untrusted: true,
                refuse_doctype: false,
            },
        };
        bounds.refuse_doctype = options.doctype() == Doctype::Refuse;
        bounds
    }
}

/// Parse with the given bounds: the input size first, then the state depth
/// and the state, transition and action counts while elements are read.
#[cfg(test)]
pub(crate) fn parse_xml_bounded(xml: &str, bounds: &ParseBounds) -> Result<Statechart> {
    read(xml, bounds, false).map(|(chart, _, _)| chart)
}

/// The chart, the reader's warnings and the span table, read with the
/// given bounds; the table is empty unless `keep_spans`.
fn read(
    xml: &str,
    bounds: &ParseBounds,
    keep_spans: bool,
) -> Result<(Statechart, Vec<Warning>, SpanTable)> {
    if let Some(limit) = bounds.max_input_bytes.filter(|limit| xml.len() > *limit) {
        return Err(ScxmlError::LimitExceeded {
            what: Limit::InputBytes,
            limit,
            actual: xml.len(),
        });
    }
    // XML 1.0, section 2.2, production [2] Char: a document holds no other
    // character, raw or (section 4.1, WFC Legal Character) as a reference.
    // The references are checked where they are resolved.
    if let Some((at, ch)) = xml.char_indices().find(|(_, c)| !is_xml_char(*c)) {
        let (line, column) = line_col(xml.as_bytes(), at as u64);
        return Err(ScxmlError::Xml(format!(
            "the character {}, which XML 1.0 does not allow, at line {line}, column {column}",
            char_name(ch)
        )));
    }
    let mut reader = Reader::from_str(xml);
    // XML 1.0, production [15] Comment: no `--` inside a comment, nor a `-`
    // before its closing `-->`, which the tokenizer checks when asked.
    reader.config_mut().check_comments = true;
    let mut parser = Parser {
        reader,
        namespaces: NamespaceResolver::default(),
        pop_namespaces: false,
        src: xml.as_bytes(),
        text: xml,
        bounds,
        pos: 0,
        states: 0,
        transitions: 0,
        actions: 0,
        targets: 0,
        data: Vec::new(),
        data_ids: std::collections::HashSet::new(),
        script: None,
        raw: false,
        space: Vec::new(),
        state_ids: Vec::new(),
        warnings: Vec::new(),
        skipping: false,
        in_initial: false,
        spans: keep_spans.then(SpanBuilder::new),
        spare_state: None,
        spare_list: None,
        unnamed: 0,
    };
    let mut chart = parser.document()?;
    if parser.unnamed > 0 {
        let ids = generated_ids(&chart, parser.unnamed);
        for (index, id) in name_unnamed(&mut chart, ids) {
            if let Some(spans) = &mut parser.spans {
                spans.name(index, &id);
            }
        }
    }
    let spans = parser.spans.map(SpanBuilder::finish).unwrap_or_default();
    Ok((chart, parser.warnings, spans))
}

/// Refuses the first of `ids`, the tokens of an `initial` or a `target` in
/// the field `context`, that is not an NCName. The refusal is
/// [`ScxmlError::UnsafeIdentifier`] and names the first character that
/// breaks the rule, the state that holds the token and the transition's
/// position among the state's transitions.
fn not_ncname_among(
    ids: &[CompactString],
    context: Field,
    state: Option<&str>,
    transition: Option<usize>,
) -> Result<()> {
    for id in ids {
        if let Some(c) = first_non_ncname_char(id) {
            return Err(ScxmlError::UnsafeIdentifier {
                context,
                state: state.map(str::to_string),
                transition,
                id: id.to_string(),
                fault: TextFault::Character(c),
            });
        }
    }
    Ok(())
}

/// The ids of the `count` states the document writes without one, in
/// document order. Section 3.14 asks for a unique id generated at load, in
/// any format. The reader takes `_state1`, `_state2` and so on, and skips
/// every name the document writes as an id (of a state, a data item, a send
/// or an invocation) or names in an `initial`, a `target` or a `sendid`. So
/// each generated id is unique, and no reference in the document names its
/// state, as section 3.14 requires.
///
/// It also skips every candidate whose ASCII letters and digits, read
/// without case, match those of such a name. The code generator names a
/// state by the ASCII letters and digits of its id, with the case changed
/// and, in a constant, underscores added, so a generated id never takes the
/// Rust name of a written one: `state1`, `State1`, `state_1` and `s-tate1`
/// each make the reader skip `_state1`.
fn generated_ids(chart: &Statechart, count: usize) -> Vec<CompactString> {
    let folded: std::collections::HashSet<String> = written_names(chart)
        .into_iter()
        .map(letters_and_digits)
        .collect();
    let mut ids = Vec::with_capacity(count);
    let mut n = 0usize;
    while ids.len() < count {
        n += 1;
        let id = compact_str::format_compact!("_state{n}");
        if !folded.contains(&letters_and_digits(&id)) {
            ids.push(id);
        }
    }
    ids
}

/// The ASCII letters and digits of `name`, in order, in upper case.
fn letters_and_digits(name: &str) -> String {
    name.chars()
        .filter(char::is_ascii_alphanumeric)
        .map(|c| c.to_ascii_uppercase())
        .collect()
}

/// Every name `chart` holds as an id, or as an id reference in an initial
/// list, a target or the `sendid` of a cancel, each written as a value.
fn written_names(chart: &Statechart) -> std::collections::HashSet<&str> {
    let mut names = std::collections::HashSet::new();
    names.extend(chart.initial.iter().map(CompactString::as_str));
    names.extend(chart.datamodel.items.iter().map(|item| item.id.as_str()));
    let mut lists: Vec<&[Action]> = Vec::new();
    for visit in chart.walk() {
        let Visit::Enter { state, .. } = visit else {
            continue;
        };
        names.insert(state.id.as_str());
        names.extend(state.initial.iter().map(CompactString::as_str));
        names.extend(state.datamodel.items.iter().map(|item| item.id.as_str()));
        for t in &state.transitions {
            names.extend(t.targets.iter().map(CompactString::as_str));
        }
        for invoke in &state.invokes {
            if let Some(ValueOrExpr::Value(id)) = &invoke.id {
                names.insert(id.as_str());
            }
        }
        lists.extend(crate::model::action::state_action_lists(state));
        while let Some(list) = lists.pop() {
            for action in list {
                match &action.kind {
                    ActionKind::Send {
                        id: Some(ValueOrExpr::Value(id)),
                        ..
                    }
                    | ActionKind::Cancel {
                        sendid: ValueOrExpr::Value(id),
                    } => {
                        names.insert(id.as_str());
                    }
                    _ => {}
                }
                lists.extend(crate::model::action::nested_lists(action));
            }
        }
    }
    names
}

/// Give each state of `chart` that holds the empty id the next of `ids`, in
/// document order. Returns the pre-order position of each state named, with
/// its id.
fn name_unnamed(chart: &mut Statechart, ids: Vec<CompactString>) -> Vec<(usize, CompactString)> {
    let mut ids = ids.into_iter();
    let mut named = Vec::new();
    let mut index = 0usize;
    let mut stack = vec![chart.states.iter_mut()];
    while let Some(top) = stack.last_mut() {
        let Some(state) = top.next() else {
            stack.pop();
            continue;
        };
        if state.id.is_empty()
            && let Some(id) = ids.next()
        {
            state.id.clone_from(&id);
            named.push((index, id));
        }
        index += 1;
        stack.push(state.children.iter_mut());
    }
    named
}

/// How an element's namespace is read.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ns {
    /// The SCXML namespace, or no namespace.
    Scxml,
    /// The extension namespace.
    Ext,
    /// Any other namespace.
    Foreign,
}

/// The elements the parser reads, by namespace and local name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Tag {
    Scxml,
    State,
    Parallel,
    Final,
    History,
    Transition,
    Initial,
    OnEntry,
    OnExit,
    Datamodel,
    Data,
    Invoke,
    Raise,
    Send,
    Assign,
    Log,
    Cancel,
    If,
    ElseIf,
    Else,
    Foreach,
    Script,
    Content,
    Param,
    DoneData,
    Finalize,
    ExtAction,
    ExtParam,
    Other,
}

fn tag_of(ns: Ns, local: &str) -> Tag {
    match ns {
        Ns::Scxml => match local {
            "scxml" => Tag::Scxml,
            "state" => Tag::State,
            "parallel" => Tag::Parallel,
            "final" => Tag::Final,
            "history" => Tag::History,
            "transition" => Tag::Transition,
            "initial" => Tag::Initial,
            "onentry" => Tag::OnEntry,
            "onexit" => Tag::OnExit,
            "datamodel" => Tag::Datamodel,
            "data" => Tag::Data,
            "invoke" => Tag::Invoke,
            "raise" => Tag::Raise,
            "send" => Tag::Send,
            "assign" => Tag::Assign,
            "log" => Tag::Log,
            "cancel" => Tag::Cancel,
            "if" => Tag::If,
            "elseif" => Tag::ElseIf,
            "else" => Tag::Else,
            "foreach" => Tag::Foreach,
            "script" => Tag::Script,
            "content" => Tag::Content,
            "param" => Tag::Param,
            "donedata" => Tag::DoneData,
            "finalize" => Tag::Finalize,
            _ => Tag::Other,
        },
        Ns::Ext => match local {
            "action" => Tag::ExtAction,
            "param" => Tag::ExtParam,
            _ => Tag::Other,
        },
        Ns::Foreign => Tag::Other,
    }
}

/// The unprefixed attributes the vocabulary defines for an element the
/// reader reads: SCXML 1.0's attributes of each element, the crate's own
/// `delay` on `<transition>`, and those of the extension's two elements.
/// `None` for an element the reader does not know, a custom action or a
/// foreign element, whose attributes are not read.
fn vocabulary(tag: Tag) -> Option<&'static [&'static str]> {
    Some(match tag {
        Tag::Scxml => &["initial", "name", "version", "datamodel", "binding"],
        // `initial` is read on every state, so the reader refuses it by
        // name where the state's kind takes none.
        Tag::State | Tag::Parallel | Tag::Final => &["id", "initial"],
        Tag::History => &["id", "type"],
        Tag::Transition => &["event", "cond", "target", "type", "delay"],
        Tag::Raise => &["event"],
        Tag::If | Tag::ElseIf => &["cond"],
        Tag::Foreach => &["array", "item", "index"],
        Tag::Log => &["label", "expr"],
        Tag::Data => &["id", "src", "expr"],
        Tag::Assign => &["location", "expr"],
        Tag::Content => &["expr"],
        Tag::Param => &["name", "expr", "location"],
        Tag::Script => &["src"],
        Tag::Send => &[
            "event",
            "eventexpr",
            "target",
            "targetexpr",
            "type",
            "typeexpr",
            "id",
            "idlocation",
            "delay",
            "delayexpr",
            "namelist",
        ],
        Tag::Cancel => &["sendid", "sendidexpr"],
        Tag::Invoke => &[
            "type",
            "typeexpr",
            "src",
            "srcexpr",
            "id",
            "idlocation",
            "autoforward",
            "namelist",
        ],
        Tag::Initial
        | Tag::OnEntry
        | Tag::OnExit
        | Tag::Datamodel
        | Tag::Else
        | Tag::DoneData
        | Tag::Finalize => &[],
        Tag::ExtAction => &["name"],
        Tag::ExtParam => &["name", "value"],
        Tag::Other => return None,
    })
}

/// Whether an element is one of the SCXML elements the parser reads
/// somewhere. One standing where the parser does not read it is refused
/// rather than skipped, since it carries meaning; unknown elements and
/// elements of other namespaces are skipped.
fn is_known_scxml(e: &Elem<'_>) -> bool {
    e.ns == Ns::Scxml && e.tag != Tag::Other
}

/// One attribute the parser may read: unprefixed, or in the extension namespace.
struct Attr {
    ext: bool,
    local: CompactString,
    value: CompactString,
}

/// A start tag (or an empty-element tag) with its resolved name and attributes.
struct Elem<'a> {
    start: BytesStart<'a>,
    ns: Ns,
    tag: Tag,
    attrs: Vec<Attr>,
    empty: bool,
    /// Byte offset of the tag's `<`.
    pos: u64,
    /// How many warnings for its skipped attributes the reader kept, the
    /// last it kept; taken back when the element itself is skipped.
    warned: usize,
}

impl Elem<'_> {
    fn qname(&self) -> &str {
        self.start.name().into_inner()
    }

    fn attr(&self, name: &str) -> Option<CompactString> {
        self.value(name).map(CompactString::from)
    }

    /// The value of an unprefixed attribute, borrowed: for a value the
    /// reader reads and does not keep as it stands.
    fn value(&self, name: &str) -> Option<&str> {
        self.attrs
            .iter()
            .find(|a| !a.ext && a.local == name)
            .map(|a| a.value.as_str())
    }

    /// The value of an unprefixed attribute, taken out of the element: for
    /// a value the reader keeps as it stands and does not read again.
    fn take(&mut self, name: &str) -> Option<CompactString> {
        self.attrs
            .iter_mut()
            .find(|a| !a.ext && a.local == name)
            .map(|a| std::mem::take(&mut a.value))
    }

    /// The position of an unprefixed attribute among the tag's attributes.
    fn attr_index(&self, name: &str) -> Option<usize> {
        self.attrs.iter().position(|a| !a.ext && a.local == name)
    }

    /// The `name` of `<scxml>`, `<param>`, `<gnomes:action>` or
    /// `<gnomes:param>`, without the XML white space around it: SCXML types
    /// the first two as `xsd:NMTOKEN`, whose white space is collapsed, and
    /// the extension's names follow.
    fn name_attr(&self) -> Option<CompactString> {
        self.attr("name").map(|name| {
            let trimmed = name.trim_matches(is_xml_space);
            if trimmed.len() == name.len() {
                name
            } else {
                CompactString::from(trimmed)
            }
        })
    }

    /// The extension attributes of the element the reader keeps as
    /// extension data, in document order: every one it read, but a
    /// `<transition>`'s `gnomes:quorum`, which is the transition's quorum.
    fn extensions(&self) -> Vec<Extension> {
        self.attrs
            .iter()
            .filter(|a| a.ext && !(self.tag == Tag::Transition && a.local == "quorum"))
            .map(|a| Extension {
                name: a.local.clone(),
                value: a.value.to_string(),
            })
            .collect()
    }

    fn ext_attr(&self, name: &str) -> Option<&CompactString> {
        self.attrs
            .iter()
            .find(|a| a.ext && a.local == name)
            .map(|a| &a.value)
    }
}

/// The events the parser acts on.
enum Ev<'a> {
    Elem(Elem<'a>),
    End,
    Text(Cow<'a, str>),
    CData(Cow<'a, str>),
    Ref(BytesRef<'a>),
    DocType,
    Eof,
    /// A comment, a processing instruction or the XML declaration.
    Other,
}

/// The parts of a state collected from its children.
#[derive(Default)]
struct StateParts {
    transitions: Vec<Transition>,
    on_entry: Vec<Action>,
    on_exit: Vec<Action>,
    children: Vec<State>,
    initial_element: Option<Vec<CompactString>>,
    initial_actions: Vec<Action>,
    invokes: Vec<Invoke>,
    datamodel: Vec<DataItem>,
    donedata: Option<DoneData>,
    /// The spans of the transitions, in document order.
    transition_spans: Vec<Span>,
    /// The spans of the actions of each list, in pre-order; those of the
    /// transitions' lists one after another in the order of the
    /// transitions, and those of the invocations' finalize lists in the
    /// order of the invocations.
    on_entry_spans: Vec<Span>,
    initial_spans: Vec<Span>,
    on_exit_spans: Vec<Span>,
    transition_action_spans: Vec<Span>,
    finalize_spans: Vec<Span>,
}

impl StateParts {
    /// The spans of the state as the table records them, the actions in
    /// the order of the state's action lists.
    fn spans(&mut self, history: bool) -> StateSpans {
        let mut actions = std::mem::take(&mut self.on_entry_spans);
        actions.append(&mut self.initial_spans);
        actions.append(&mut self.on_exit_spans);
        actions.append(&mut self.transition_action_spans);
        actions.append(&mut self.finalize_spans);
        StateSpans {
            transitions: std::mem::take(&mut self.transition_spans),
            history,
            actions,
        }
    }
}

/// A frame of the reader's stack: what an open element is filling.
enum Frame {
    /// The document element: the top-level states.
    Chart { states: Vec<State> },
    /// An open `<state>`, `<parallel>` or `<final>`.
    State(Box<StateFrame>),
    /// An open `<history>`.
    History(Box<HistoryFrame>),
    /// An open `<initial>`.
    Initial(Box<InitialFrame>),
    /// An open `<invoke>`.
    Invoke(Box<InvokeFrame>),
    /// An open element whose content is a list of actions.
    Actions(Box<ActionsFrame>),
}

impl Frame {
    /// The element's name, for the message on an unexpected end of input.
    fn name(&self) -> &str {
        match self {
            Frame::Chart { .. } => "scxml",
            Frame::State(state) => &state.qname,
            Frame::History(_) => "history",
            Frame::Initial(_) => "initial",
            Frame::Invoke(invoke) => &invoke.qname,
            Frame::Actions(list) if matches!(list.owner, ListOwner::If { .. }) => "if",
            Frame::Actions(list) => &list.qname,
        }
    }
}

/// An open state: its attributes and the parts read from its children so far.
struct StateFrame {
    id: CompactString,
    hint: StateKind,
    /// The state's depth; a top-level state is at depth 0.
    depth: usize,
    /// The element's name as written.
    qname: CompactString,
    initial_attr: Option<Vec<CompactString>>,
    /// The extension attributes of its element the reader keeps.
    extensions: Vec<Extension>,
    parts: StateParts,
    /// The state's pre-order position in the span table, if one is built.
    index: Option<usize>,
}

/// An open `<history>`: the state, its pre-order position, and its
/// transitions with their spans.
struct HistoryFrame {
    state: State,
    index: Option<usize>,
    parts: StateParts,
}

/// An open `<initial>` of the state `id`: the targets and the content of
/// its transition once read.
struct InitialFrame {
    id: CompactString,
    targets: Option<Vec<CompactString>>,
    actions: Vec<Action>,
    spans: Vec<Span>,
}

/// An open `<invoke>`: the invocation read so far.
struct InvokeFrame {
    invoke: Invoke,
    /// The element's name as written.
    qname: CompactString,
    /// Whether its `<finalize>` has been read.
    finalized: bool,
    /// The spans of its finalize actions, in pre-order.
    finalize_spans: Vec<Span>,
}

/// An open list of actions.
struct ActionsFrame {
    /// The actions read so far; in an `<if>`, those of its current branch.
    list: Vec<Action>,
    /// The action depth of the actions in `list`.
    depth: usize,
    /// The element's name as written.
    qname: CompactString,
    owner: ListOwner,
    /// The spans of the actions in `list` and of every action they hold, in
    /// pre-order.
    spans: Vec<Span>,
    /// The span of the `<if>` or `<foreach>` that holds the list.
    span: Option<Span>,
}

/// What a list of actions belongs to, and so where it goes when it ends.
enum ListOwner {
    Transition(Transition),
    OnEntry,
    OnExit,
    /// The transition of an `<initial>`: the state's initial content.
    Initial,
    /// The `<finalize>` of an `<invoke>`.
    Finalize,
    Foreach {
        array: CompactString,
        item: CompactString,
        index: Option<CompactString>,
    },
    /// An `<if>`: the branches before the current one, and which branch the
    /// list of the frame fills.
    If {
        cond: CompactString,
        actions: Vec<Action>,
        else_ifs: Vec<ElseIf>,
        branch: Branch,
    },
}

/// The branch of an `<if>` that its frame's list fills.
enum Branch {
    Then,
    /// An `<elseif>`, with its condition.
    ElseIf(CompactString),
    Else,
}

/// A value read at once, or the frame of an element whose content follows.
enum Step<T> {
    Done(T),
    Open(Frame),
}

struct Parser<'a> {
    reader: Reader<&'a [u8]>,
    /// The namespace bindings in scope. A prefix is bound to the value of its
    /// declaration with the references replaced, which is the namespace name
    /// (Namespaces in XML 1.0, section 3); quick-xml's own namespace reader
    /// binds the raw text, so the parser keeps this table itself.
    namespaces: NamespaceResolver,
    /// The bindings of an empty element are in scope for that element only
    /// and leave scope at the next event.
    pop_namespaces: bool,
    src: &'a [u8],
    /// The input as text, for content kept as written.
    text: &'a str,
    bounds: &'a ParseBounds,
    /// Byte offset where the last event started.
    pos: u64,
    states: usize,
    transitions: usize,
    actions: usize,
    /// Transition targets and initial ids read so far.
    targets: usize,
    /// Data items of every `<datamodel>` of the chart, in document order.
    data: Vec<DataItem>,
    /// The ids in `data`: the id of a data element is unique in the document.
    data_ids: std::collections::HashSet<CompactString>,
    /// The chart's `<script>`, once read.
    script: Option<CompactString>,
    /// Whether the reader is inside content kept as written, whose markup
    /// is a value and not the vocabulary.
    raw: bool,
    /// Whether `xml:space="preserve"` is in force, per open element.
    space: Vec<bool>,
    /// The ids of the states open at the current element, outermost first.
    state_ids: Vec<CompactString>,
    /// What the reader skipped, in document order.
    warnings: Vec<Warning>,
    /// Whether the reader is inside an element it skips, whose content it
    /// does not visit.
    skipping: bool,
    /// Whether the reader is inside an `<initial>`, whose `<transition>` the
    /// model holds as its state's initial list and initial actions.
    in_initial: bool,
    /// Where the states, transitions and actions stand in the source;
    /// `None` when the caller keeps the chart alone.
    spans: Option<SpanBuilder>,
    /// The box of the last state frame and of the last action-list frame
    /// the reader finished, to be filled by the next frame of its kind it
    /// opens: siblings take turns in one box.
    spare_state: Option<Box<StateFrame>>,
    spare_list: Option<Box<ActionsFrame>>,
    /// The states read so far that the document writes without an id,
    /// which hold the empty id until the document is read.
    unnamed: usize,
}

/// The value of an `xml:space` attribute (XML 1.0 section 2.10):
/// `Some(true)` for `preserve`, `Some(false)` for `default`, and `None` for
/// a value XML does not define, which leaves the inherited one in force.
/// The value is compared as XML reads it: references replaced (section
/// 3.3.3), and the whitespace around the token removed, as for the
/// enumerated type the section declares it with.
fn xml_space(attr: &Attribute<'_>) -> Option<bool> {
    let value = attr
        .normalized_value_with(XmlVersion::Implicit1_0, 1, resolve_xml_entity)
        .ok()?;
    match value.trim_matches(is_xml_space) {
        "preserve" => Some(true),
        "default" => Some(false),
        _ => None,
    }
}

/// What one reading of a tag's attributes in order found: how many it read
/// before the first fault, and that fault, as the tokenizer's checked
/// reader reports it: a syntax error, or a name the tag repeats.
struct AttrScan {
    read: usize,
    fault: Option<AttrError>,
}

/// Read the attributes of a tag once, as the tokenizer's checked reader
/// reads them. The reader compares the names of up to
/// [`SCANNED_ATTRIBUTES`] attributes for a repeat itself, on the stack; a
/// tag with more, with a repeated name or with a syntax error is read again
/// by the checked reader, whose count, fault and position stand, and which
/// hashes the names of a long tag.
fn scan_attributes(start: &BytesStart<'_>) -> AttrScan {
    let mut names = [""; SCANNED_ATTRIBUTES];
    let mut read = 0;
    let mut attributes = start.attributes();
    attributes.with_checks(false);
    for attr in attributes {
        let Ok(attr) = attr else {
            return checked_scan(start);
        };
        let name = attr.key.into_inner();
        if names.get(..read).unwrap_or_default().contains(&name) {
            return checked_scan(start);
        }
        let Some(slot) = names.get_mut(read) else {
            return checked_scan(start);
        };
        *slot = name;
        read += 1;
    }
    AttrScan { read, fault: None }
}

/// [`scan_attributes`] by the tokenizer's checked reader.
fn checked_scan(start: &BytesStart<'_>) -> AttrScan {
    let mut read = 0;
    for attr in start.attributes() {
        if let Err(fault) = attr {
            return AttrScan {
                read,
                fault: Some(fault),
            };
        }
        read += 1;
    }
    AttrScan { read, fault: None }
}

/// The attributes of a tag before the first fault `scan` found, read
/// without the tokenizer's check for a repeated name, which `scan` made.
fn scanned<'s>(start: &'s BytesStart<'_>, scan: &AttrScan) -> impl Iterator<Item = Attribute<'s>> {
    let mut attributes = start.attributes();
    attributes.with_checks(false);
    attributes.take(scan.read).flatten()
}

fn is_xml_whitespace(text: &str) -> bool {
    text.chars().all(is_xml_space)
}

/// A `gnomes:quorum` value: canonical decimal from 1 to 4294967295.
fn parse_quorum(value: &str) -> Option<u32> {
    let mut chars = value.chars();
    match chars.next() {
        Some('1'..='9') if chars.all(|c| c.is_ascii_digit()) => value.parse::<u32>().ok(),
        _ => None,
    }
}

/// The offset of an attribute error from the start of its tag.
fn attr_error_offset(error: &AttrError) -> usize {
    match error {
        AttrError::ExpectedEq(pos)
        | AttrError::ExpectedValue(pos)
        | AttrError::UnquotedValue(pos)
        | AttrError::ExpectedQuote(pos, _)
        | AttrError::Duplicated(pos, _) => *pos,
    }
}

/// Line and column (both from 1, the column in characters) of a byte offset.
fn line_col(src: &[u8], pos: u64) -> (usize, usize) {
    let end = usize::try_from(pos).unwrap_or(usize::MAX).min(src.len());
    let before = src.get(..end).unwrap_or(src);
    let line = 1 + before.iter().filter(|b| **b == b'\n').count();
    let line_start = before
        .iter()
        .rposition(|b| *b == b'\n')
        .map_or(0, |i| i + 1);
    let column = 1 + before
        .get(line_start..)
        .unwrap_or_default()
        .iter()
        .filter(|b| (**b & 0xC0) != 0x80)
        .count();
    (line, column)
}

/// The name of an element in a refusal: as written, or the canonical
/// `gnomes:` name of an element of the extension namespace whatever its
/// prefix.
fn element_name(e: &Elem<'_>) -> String {
    match e.ns {
        Ns::Ext => format!("{EXT_PREFIX}:{}", e.start.local_name().into_inner()),
        Ns::Scxml | Ns::Foreign => e.qname().to_string(),
    }
}

/// The id of the state a start tag opens, as the reader trims it, `None`
/// for a tag that opens no state or carries no id.
fn own_state_id(start: &BytesStart<'_>, tag: Tag) -> Option<String> {
    if !matches!(tag, Tag::State | Tag::Parallel | Tag::Final | Tag::History) {
        return None;
    }
    start
        .attributes()
        .flatten()
        .find(|attr| attr.key.as_ref() == "id")
        .map(|attr| attr.value.trim_matches(is_xml_space).to_string())
}

/// `LimitExceeded` for a count that has just passed its bound: the count is
/// `limit + 1`, since every step adds one and is checked.
fn over_count(what: Limit, count: usize, limit: Option<usize>) -> Result<()> {
    match limit {
        Some(limit) if count > limit => Err(ScxmlError::LimitExceeded {
            what,
            limit,
            actual: count,
        }),
        _ => Ok(()),
    }
}

/// Counts attribute values normalised in unit tests; nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_normalised_value() {}

#[cfg(test)]
thread_local! {
    /// Attribute values normalised on this thread. Thread-local, since the
    /// unit tests of one binary run in parallel.
    static NORMALISED_VALUES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_normalised_value() {
    NORMALISED_VALUES.with(|count| count.set(count.get() + 1));
}

/// A box holding `value`: the one in `spare`, else a new one.
fn boxed<T>(spare: &mut Option<Box<T>>, value: T) -> Box<T> {
    match spare.take() {
        Some(mut slot) => {
            *slot = value;
            slot
        }
        None => Box::new(value),
    }
}

/// Add `list` at the end of `into`, taking the block of `list` when `into`
/// holds nothing yet.
fn join<T>(into: &mut Vec<T>, mut list: Vec<T>) {
    if into.is_empty() {
        *into = list;
    } else {
        into.append(&mut list);
    }
}

fn state_element(hint: StateKind) -> &'static str {
    match hint {
        StateKind::Parallel => "parallel",
        StateKind::Final => "final",
        _ => "state",
    }
}

impl<'a> Parser<'a> {
    // ── Errors ─────────────────────────────────────────────────────────

    /// An error about the markup at `pos`, ending with its line and column.
    fn err_at(&self, pos: u64, message: impl std::fmt::Display) -> ScxmlError {
        let (line, column) = line_col(self.src, pos);
        ScxmlError::Xml(format!("{message} at line {line}, column {column}"))
    }

    /// An error about the markup of the last event.
    fn err(&self, message: impl std::fmt::Display) -> ScxmlError {
        self.err_at(self.pos, message)
    }

    fn namespace_error(&self, error: &NamespaceError) -> ScxmlError {
        match error {
            NamespaceError::TooManyBindings(limit) => ScxmlError::LimitExceeded {
                what: Limit::NamespaceBindings,
                limit: *limit,
                actual: limit.saturating_add(1),
            },
            NamespaceError::TooDeeplyNested(limit) => ScxmlError::LimitExceeded {
                what: Limit::ElementNesting,
                limit: *limit,
                actual: limit.saturating_add(1),
            },
            other => {
                let text = other.to_string();
                self.err(Bounded::with_max(&text, READER_MESSAGE_CHARS))
            }
        }
    }

    fn reader_error(&self, error: &quick_xml::Error) -> ScxmlError {
        match error {
            quick_xml::Error::Namespace(error) => self.namespace_error(error),
            other => {
                let text = other.to_string();
                let pos = self.reader.error_position().max(self.pos);
                self.err_at(pos, Bounded::with_max(&text, READER_MESSAGE_CHARS))
            }
        }
    }

    fn eof_in(&self, element: &str) -> ScxmlError {
        self.err(format!("unexpected EOF in <{}>", bounded(element)))
    }

    fn misplaced_doctype(&self) -> ScxmlError {
        self.err("a DOCTYPE declaration may only precede the document element")
    }

    /// The id of the innermost open state, `None` outside a state.
    fn state_id(&self) -> Option<String> {
        self.state_ids.last().map(ToString::to_string)
    }

    /// `UnexpectedElement` for `e` standing in `parent`.
    fn unexpected_element(&self, e: &Elem<'_>, parent: &str) -> ScxmlError {
        ScxmlError::UnexpectedElement {
            element: element_name(e),
            namespace: self.namespace_of(e),
            parent: Some(parent.to_string()),
            state: self.state_id(),
        }
    }

    /// In the untrusted path, refuse an element the parser does not read
    /// where it stands, as a child of `parent`, when it is in the extension
    /// namespace or carries an extension attribute, which would otherwise be
    /// dropped unseen.
    fn refuse_unread_extension(&self, e: &Elem<'_>, parent: &str) -> Result<()> {
        if !self.bounds.untrusted {
            return Ok(());
        }
        if e.ns == Ns::Ext {
            return Err(self.unexpected_element(e, parent));
        }
        if let Some(attr) = e.attrs.iter().find(|a| a.ext) {
            return Err(ScxmlError::UnexpectedAttribute {
                element: e.qname().to_string(),
                attribute: format!("{EXT_PREFIX}:{}", attr.local),
                state: self.state_id(),
            });
        }
        Ok(())
    }

    fn missing(element: &'static str, attribute: &'static str) -> ScxmlError {
        ScxmlError::MissingAttribute { element, attribute }
    }

    // ── Reading events ─────────────────────────────────────────────────

    fn next(&mut self) -> Result<Ev<'a>> {
        if std::mem::take(&mut self.pop_namespaces) {
            self.namespaces.pop();
        }
        self.pos = self.reader.buffer_position();
        let event = match self.reader.read_event() {
            Ok(event) => event,
            Err(error) => return Err(self.reader_error(&error)),
        };
        match event {
            Event::Start(start) => {
                self.check_tag(&start)?;
                let scan = scan_attributes(&start);
                self.check_attribute_bytes(&start, &scan)?;
                let space = self.bind_namespaces(&start, &scan)?;
                // XML 1.0 section 2.10: an element's xml:space applies to its
                // content, and an element without one inherits its parent's.
                let inherited = self.space.last().copied().unwrap_or(false);
                self.space.push(space.unwrap_or(inherited));
                self.element_event(start, false, &scan)
            }
            Event::Empty(start) => {
                self.check_tag(&start)?;
                let scan = scan_attributes(&start);
                self.check_attribute_bytes(&start, &scan)?;
                self.bind_namespaces(&start, &scan)?;
                self.pop_namespaces = true;
                self.element_event(start, true, &scan)
            }
            Event::End(_) => {
                self.space.pop();
                self.namespaces.pop();
                Ok(Ev::End)
            }
            Event::Text(text) => {
                // XML 1.0, production [14] CharData: `]]>` ends a CDATA
                // section and stands nowhere else.
                if let Some(at) = text.find("]]>") {
                    return Err(self.err_at(
                        self.pos + at as u64,
                        "']]>' in character data, where XML 1.0 allows it only as the end of a CDATA section",
                    ));
                }
                Ok(Ev::Text(text.xml10_content()))
            }
            Event::CData(data) => Ok(Ev::CData(data.xml10_content())),
            Event::GeneralRef(reference) => {
                // Every reference is checked here, also in text the parser
                // does not keep, so no loop that reads events sees one that
                // does not resolve.
                self.reference_text(&reference)?;
                Ok(Ev::Ref(reference))
            }
            Event::DocType(_) if self.bounds.refuse_doctype => {
                Err(ScxmlError::ForbiddenDeclaration)
            }
            Event::DocType(_) => Ok(Ev::DocType),
            Event::Eof => Ok(Ev::Eof),
            // XML 1.0, production [23] XMLDecl: the declaration stands at the
            // start of the document, after a byte order mark at most.
            Event::Decl(_)
                if !matches!(self.text.get(..self.pos as usize), Some("" | "\u{feff}")) =>
            {
                Err(self.err("an XML declaration stands only at the start of the document"))
            }
            // XML 1.0, production [17] PITarget, and Namespaces in XML 1.0,
            // section 7: a target is a name without a colon, and not `xml`
            // in any case.
            Event::PI(pi) if !is_ncname(pi.target()) || pi.target().eq_ignore_ascii_case("xml") => {
                Err(self.err(format!(
                    "the processing instruction target '{}' is not a name without a colon, or is reserved by XML 1.0",
                    bounded(pi.target())
                )))
            }
            Event::Comment(_) | Event::Decl(_) | Event::PI(_) => Ok(Ev::Other),
        }
    }

    /// Refuse a start tag whose attributes follow one another without white
    /// space, or whose attribute value holds a `<`, which the tokenizer
    /// reads (XML 1.0, productions [40], [44] and [10]). The tokenizer
    /// reports every other fault of a tag when it reads the attributes.
    fn check_tag(&self, start: &BytesStart<'_>) -> Result<()> {
        let name = || bounded(start.name().into_inner()).to_string();
        match tag_fault(start) {
            Some((TagFault::NoSpace, at)) => Err(self.err_at(
                self.pos + 1 + at as u64,
                format!(
                    "an attribute of <{}> follows the one before it without white space",
                    name()
                ),
            )),
            Some((TagFault::LessThan, at)) => Err(self.err_at(
                self.pos + 1 + at as u64,
                format!("'<' in the value of an attribute of <{}>", name()),
            )),
            Some((TagFault::Other, _)) | None => Ok(()),
        }
    }

    /// Refuse a start tag that holds an attribute value longer than the
    /// bound, measured as written, before any value of the tag is
    /// normalised. The attributes after the first fault of `scan` are not
    /// read; `attributes()` reports the fault.
    fn check_attribute_bytes(&self, start: &BytesStart<'_>, scan: &AttrScan) -> Result<()> {
        let Some(limit) = self.bounds.max_attribute_bytes else {
            return Ok(());
        };
        for attr in scanned(start, scan) {
            if attr.value.len() > limit {
                return Err(ScxmlError::LimitExceeded {
                    what: Limit::AttributeBytes,
                    limit,
                    actual: attr.value.len(),
                });
            }
        }
        Ok(())
    }

    /// Check a name the reader returned against the XML Name production.
    fn check_name(&self, name: &str, what: &str) -> Result<()> {
        if !is_qualified_name(name) {
            return Err(self.err(format!(
                "{what} name '{}' is not an XML name",
                bounded(name)
            )));
        }
        if self.bounds.untrusted && name.len() > MAX_NAME_BYTES {
            return Err(ScxmlError::LimitExceeded {
                what: Limit::NameBytes,
                limit: MAX_NAME_BYTES,
                actual: name.len(),
            });
        }
        Ok(())
    }

    fn element(
        &self,
        start: BytesStart<'a>,
        empty: bool,
        scan: &AttrScan,
    ) -> Result<(Elem<'a>, Vec<Warning>)> {
        let qname = start.name().into_inner();
        self.check_name(qname, "element")?;
        let ns = match self.namespaces.resolve_element(start.name()).0 {
            ResolveResult::Unbound => Ns::Scxml,
            ResolveResult::Bound(ns) if ns.0 == SCXML_NS => Ns::Scxml,
            ResolveResult::Bound(ns) if ns.0 == EXT_NS => Ns::Ext,
            ResolveResult::Bound(_) => Ns::Foreign,
            ResolveResult::Unknown(prefix) => {
                return Err(self.err(format!(
                    "undeclared namespace prefix '{}' on <{}>",
                    bounded(&prefix),
                    bounded(qname)
                )));
            }
        };
        let tag = tag_of(ns, start.local_name().into_inner());
        let (attrs, skipped) = self.attributes(&start, qname, tag, scan)?;
        if !self.raw
            && !self.skipping
            && let Some(allowed) = vocabulary(tag)
            && let Some(attr) = attrs
                .iter()
                .find(|attr| !attr.ext && !allowed.contains(&attr.local.as_str()))
        {
            return Err(ScxmlError::UnexpectedAttribute {
                element: qname.to_string(),
                attribute: attr.local.to_string(),
                state: own_state_id(&start, tag).or_else(|| self.state_id()),
            });
        }
        let elem = Elem {
            start,
            ns,
            tag,
            attrs,
            empty,
            pos: self.pos,
            warned: skipped.len(),
        };
        Ok((elem, skipped))
    }

    /// An element read from a start tag, with the warnings for its skipped
    /// attributes kept until the reader decides whether it reads the element.
    fn element_event(
        &mut self,
        start: BytesStart<'a>,
        empty: bool,
        scan: &AttrScan,
    ) -> Result<Ev<'a>> {
        let (elem, skipped) = self.element(start, empty, scan)?;
        self.warnings.extend(skipped);
        Ok(Ev::Elem(elem))
    }

    /// Open the namespace scope of a start tag and bind each prefix it
    /// declares to the declared value with its references replaced: that
    /// value is the namespace name (Namespaces in XML 1.0, section 3), and
    /// every comparison of a namespace name reads it from here. The checks of
    /// quick-xml's table (the reserved prefixes `xml` and `xmlns` and their
    /// namespaces, and the bound on declarations in scope) run on that value
    /// too. The same reading finds the tag's `xml:space`, which it returns:
    /// the prefix `xml` names only the XML namespace (Namespaces in XML 1.0,
    /// section 3), so the qualified name is matched as written. The
    /// attributes after the first fault of `scan` are not read;
    /// `attributes()` reports the fault.
    fn bind_namespaces(&mut self, start: &BytesStart<'_>, scan: &AttrScan) -> Result<Option<bool>> {
        let level = self.namespaces.level().checked_add(1).ok_or_else(|| {
            self.namespace_error(&NamespaceError::TooDeeplyNested(usize::from(u16::MAX)))
        })?;
        self.namespaces.set_level(level);
        let qname = start.name().into_inner();
        let mut space = None;
        for attr in scanned(start, scan) {
            let Some(prefix) = attr.key.as_namespace_binding() else {
                if attr.key.into_inner() == "xml:space" {
                    space = xml_space(&attr);
                }
                continue;
            };
            let value = self.attribute_value(&attr, qname)?;
            // Namespaces in XML 1.0, section 3: a prefix is never bound to
            // the empty name; only the default namespace may be undeclared.
            if let PrefixDeclaration::Named(named) = prefix
                && value.is_empty()
            {
                return Err(self.err(format!(
                    "the prefix '{}' is declared with the empty namespace name on <{}>",
                    bounded(named),
                    bounded(qname)
                )));
            }
            if let Err(error) = self.namespaces.add(prefix, Namespace(&value)) {
                return Err(self.namespace_error(&error));
            }
        }
        Ok(space)
    }

    /// The value of an attribute as XML reads it (section 3.3.3): white
    /// space normalised and references replaced. Each reference in the raw
    /// text is first checked by [`resolve_reference`], the rule content
    /// follows, so a reference that does not resolve is refused by name, and
    /// the normalisation is given the five predefined entities alone. The raw
    /// text holds only characters of `Char` (the input was scanned) and every
    /// reference names one, so the value does too.
    fn attribute_value<'v>(&self, attr: &Attribute<'v>, qname: &str) -> Result<Cow<'v, str>> {
        let key = attr.key.into_inner();
        self.check_name(key, "attribute")?;
        note_normalised_value();
        let context = || format!("attribute {} on <{}>", bounded(key), bounded(qname));
        let raw: &str = &attr.value;
        for (amp, _) in raw.match_indices('&') {
            // A '&' without a ';' after it is left to the normalisation,
            // which reports it.
            let Some(length) = raw[amp + 1..].find(';') else {
                break;
            };
            if let Err(message) = resolve_reference(&raw[amp + 1..amp + 1 + length]) {
                return Err(self.err(format!("{}: {message}", context())));
            }
        }
        let value = attr
            .normalized_value_with(XmlVersion::Implicit1_0, 1, resolve_xml_entity)
            .map_err(|error| {
                self.err(format!(
                    "{}: {}",
                    context(),
                    Bounded::with_max(&error.to_string(), READER_MESSAGE_CHARS)
                ))
            })?;
        Ok(value)
    }

    /// Read every attribute of a tag once, propagating the first fault of
    /// `scan` after the attributes before it, with the warnings for the
    /// attributes it skips.
    fn attributes(
        &self,
        start: &BytesStart<'_>,
        qname: &str,
        tag: Tag,
        scan: &AttrScan,
    ) -> Result<(Vec<Attr>, Vec<Warning>)> {
        let warn = !self.raw && !self.skipping;
        let mut skipped = Vec::new();
        let skip = |attribute: String| Warning::SkippedAttribute {
            element: qname.to_string(),
            attribute,
            state: own_state_id(start, tag).or_else(|| self.state_id()),
        };
        let mut attrs = Vec::new();
        // The namespace and local name of each attribute in a namespace read
        // so far: Namespaces in XML 1.0, section 6.3, allows no two attributes
        // of a tag to share them, which the tokenizer checks only for one
        // prefix.
        let mut expanded: std::collections::HashSet<(&str, &str)> =
            std::collections::HashSet::new();
        for attr in scanned(start, scan) {
            // A namespace declaration was read, checked and bound by
            // `bind_namespaces` from the same reading of the tag.
            if attr.key.as_namespace_binding().is_some() {
                continue;
            }
            let key = attr.key.into_inner();
            let value = self.attribute_value(&attr, qname)?;
            let (resolved, local) = self.namespaces.resolve_attribute(attr.key);
            let local = local.into_inner();
            if let ResolveResult::Bound(ns) = &resolved
                && !expanded.insert((ns.0, local))
            {
                return Err(self.err(format!(
                    "two attributes of <{}> have the namespace '{}' and the local name '{}'",
                    bounded(qname),
                    bounded(ns.0),
                    bounded(local)
                )));
            }
            let ext = match resolved {
                ResolveResult::Unbound => false,
                ResolveResult::Bound(ns) if ns.0 == EXT_NS => true,
                // An attribute in another namespace is not read.
                ResolveResult::Bound(_) => {
                    if warn && key != "xml:space" {
                        skipped.push(skip(key.to_string()));
                    }
                    continue;
                }
                ResolveResult::Unknown(prefix) => {
                    return Err(self.err(format!(
                        "undeclared namespace prefix '{}' on attribute {} of <{}>",
                        bounded(&prefix),
                        bounded(key),
                        bounded(qname)
                    )));
                }
            };
            if ext {
                if tag == Tag::Transition && local == "quorum" {
                    // Read by the transition; a second one, through another
                    // prefix, is refused above.
                } else if local != "quorum" && self.keeps_extensions(tag) {
                    // Kept as extension data by the reader of the element.
                } else if self.bounds.untrusted && !self.raw {
                    return Err(ScxmlError::UnexpectedAttribute {
                        element: qname.to_string(),
                        attribute: format!("{EXT_PREFIX}:{local}"),
                        state: own_state_id(start, tag).or_else(|| self.state_id()),
                    });
                } else {
                    if warn {
                        skipped.push(skip(format!("{EXT_PREFIX}:{local}")));
                    }
                    continue;
                }
            }
            attrs.push(Attr {
                ext,
                local: CompactString::from(local),
                value: CompactString::from(value),
            });
        }
        if let Some(error) = &scan.fault {
            let pos = self.pos + 1 + attr_error_offset(error) as u64;
            return Err(self.err_at(
                pos,
                format!("malformed attribute on <{}>: {error}", bounded(qname)),
            ));
        }
        Ok((attrs, skipped))
    }

    /// Whether an element of `tag` read here keeps the extension attributes
    /// the reader does not interpret as extension data: `<scxml>`, a state
    /// and a `<transition>`, the elements the model has a place for them
    /// on, read as the vocabulary, not inside content kept as written or a
    /// skipped element, and not the `<transition>` of an `<initial>`, which
    /// the model holds as its state's initial list.
    fn keeps_extensions(&self, tag: Tag) -> bool {
        let holder = match tag {
            Tag::Scxml | Tag::State | Tag::Parallel | Tag::Final | Tag::History => true,
            Tag::Transition => !self.in_initial,
            _ => false,
        };
        holder && !self.raw && !self.skipping
    }

    /// Skip the content of the start tag of `name` that was just read. The
    /// names of the open elements inside it are kept for the messages.
    fn skip(&mut self, name: &str) -> Result<()> {
        let mut open = vec![CompactString::from(name)];
        self.skipping = true;
        loop {
            match self.next()? {
                Ev::Elem(e) => {
                    let parent = open.last().map_or(name, |parent| parent.as_str());
                    self.refuse_unread_extension(&e, parent)?;
                    if !e.empty {
                        open.push(CompactString::from(e.qname()));
                    }
                }
                Ev::End => {
                    open.pop();
                    if open.is_empty() {
                        self.skipping = false;
                        return Ok(());
                    }
                }
                Ev::Eof => return Err(self.err("unexpected EOF in a skipped element")),
                Ev::DocType => return Err(self.misplaced_doctype()),
                _ => {}
            }
        }
    }

    /// Skip the content of an element whose content the parser does not read.
    fn finish(&mut self, e: &Elem<'_>) -> Result<()> {
        if e.empty {
            Ok(())
        } else {
            self.skip(e.qname())
        }
    }

    /// An element the parser does not read where it stands, as a child of
    /// `parent`: refused when it is an SCXML element the parser knows, which
    /// carries meaning the chart would lose; else skipped, or refused in the
    /// untrusted path when it is extension markup.
    fn unread(&mut self, e: &Elem<'_>, parent: &str) -> Result<()> {
        if is_known_scxml(e) {
            return Err(self.unexpected_element(e, parent));
        }
        self.refuse_unread_extension(e, parent)?;
        let kept = self.warnings.len().saturating_sub(e.warned);
        self.warnings.truncate(kept);
        self.warnings.push(Warning::SkippedElement {
            element: e.qname().to_string(),
            state: self.state_id(),
        });
        self.finish(e)
    }

    /// Skip the content of an element that SCXML gives no children (`<raise>`,
    /// `<log>`, `<cancel>`, `<elseif>`, `<else>`), refusing a child that is
    /// an SCXML element the parser knows, which would otherwise be dropped.
    /// Other children are skipped with their content, as elsewhere.
    fn finish_childless(&mut self, e: &Elem<'_>) -> Result<()> {
        if e.empty {
            return Ok(());
        }
        loop {
            match self.next()? {
                Ev::Elem(child) => self.unread(&child, e.qname())?,
                Ev::End => return Ok(()),
                Ev::Eof => return Err(self.eof_in(e.qname())),
                Ev::DocType => return Err(self.misplaced_doctype()),
                _ => {}
            }
        }
    }

    // ── Counts and depth ───────────────────────────────────────────────

    fn enter_state(&mut self, e: &Elem<'_>, depth: usize) -> Result<()> {
        if depth > self.bounds.max_depth {
            return Err(ScxmlError::DepthLimitExceeded {
                state: e.value("id").map(String::from).unwrap_or_default(),
                limit: self.bounds.max_depth,
            });
        }
        self.states += 1;
        over_count(Limit::States, self.states, self.bounds.max_states)
    }

    fn count_transition(&mut self) -> Result<()> {
        self.transitions += 1;
        over_count(
            Limit::Transitions,
            self.transitions,
            self.bounds.max_transitions,
        )
    }

    fn count_action(&mut self) -> Result<()> {
        self.actions += 1;
        over_count(Limit::Actions, self.actions, self.bounds.max_actions)
    }

    /// Count the `count` targets of one transition or ids of one initial
    /// list: the list against its own bound, then every target and initial
    /// id read so far against theirs.
    fn count_targets(&mut self, count: usize) -> Result<()> {
        if let Some(limit) = self.bounds.max_targets_per_transition
            && count > limit
        {
            return Err(ScxmlError::LimitExceeded {
                what: Limit::TransitionTargets,
                limit,
                actual: count,
            });
        }
        self.targets = self.targets.saturating_add(count);
        match self.bounds.max_targets {
            Some(limit) if self.targets > limit => Err(ScxmlError::LimitExceeded {
                what: Limit::Targets,
                limit,
                actual: self.targets,
            }),
            _ => Ok(()),
        }
    }

    // ── Document ───────────────────────────────────────────────────────

    fn document(&mut self) -> Result<Statechart> {
        loop {
            match self.next()? {
                Ev::Elem(e) => {
                    let chart = self.document_element(e)?;
                    self.after_document_element()?;
                    return Ok(chart);
                }
                Ev::Eof => return Err(self.err("no <scxml> root element found")),
                Ev::Text(text) if !is_xml_whitespace(&text) => {
                    return Err(self.err("text before the document element"));
                }
                Ev::Ref(_) | Ev::CData(_) => {
                    return Err(self.err("text before the document element"));
                }
                _ => {}
            }
        }
    }

    fn after_document_element(&mut self) -> Result<()> {
        loop {
            match self.next()? {
                Ev::Eof => return Ok(()),
                Ev::Other => {}
                Ev::Text(text) if is_xml_whitespace(&text) => {}
                Ev::Elem(e) => {
                    return Err(self.err(format!(
                        "element <{}> after the end of the document element",
                        bounded(e.qname())
                    )));
                }
                Ev::DocType => return Err(self.misplaced_doctype()),
                Ev::End | Ev::Text(_) | Ev::CData(_) | Ev::Ref(_) => {
                    return Err(self.err("text after the end of the document element"));
                }
            }
        }
    }

    /// An `initial` attribute: a list of ids separated by XML whitespace
    /// (IDREFS), every one kept in order. Whitespace around an id is not
    /// part of it. An attribute with no id (empty, or only whitespace) is
    /// [`ScxmlError::InvalidAttribute`], and an id that is not an NCName is
    /// [`ScxmlError::UnsafeIdentifier`]. `element` is the name of the
    /// element that carries it, and `owner` the id of its state, `None` for
    /// `<scxml>`.
    fn initial_list(
        &mut self,
        e: &Elem<'_>,
        element: &'static str,
        owner: Option<&str>,
    ) -> Result<Option<Vec<CompactString>>> {
        let Some(value) = e.value("initial") else {
            return Ok(None);
        };
        let ids: Vec<CompactString> = xml_tokens(value).map(CompactString::from).collect();
        self.count_targets(ids.len())?;
        if ids.is_empty() {
            return Err(ScxmlError::InvalidAttribute {
                element,
                attribute: "initial",
                value: value.to_string(),
            });
        }
        let context = match owner {
            None => Field::ChartInitial,
            Some(_) => Field::StateInitial,
        };
        not_ncname_among(&ids, context, owner, None)?;
        Ok(Some(ids))
    }

    /// The required `id` attribute of a data element, read by
    /// [`Self::written_id`].
    fn id_attr(&self, e: &mut Elem<'_>, element: &'static str) -> Result<CompactString> {
        let value = e.take("id").ok_or_else(|| Self::missing(element, "id"))?;
        self.written_id(value, element, Field::DataId)
    }

    /// The optional `id` attribute (section 3.14) of a `<state>`,
    /// `<parallel>`, `<final>` or `<history>`, read by [`Self::written_id`].
    /// An element without one gets the empty id, which [`name_unnamed`]
    /// replaces once the document is read.
    fn state_id_attr(&mut self, e: &mut Elem<'_>, element: &'static str) -> Result<CompactString> {
        match e.take("id") {
            Some(value) => self.written_id(value, element, Field::StateId),
            None => {
                self.unnamed += 1;
                Ok(CompactString::default())
            }
        }
    }

    /// An `id` as written, in the field `context`, with the white space
    /// around it removed: the standard types it as an XML ID, one name.
    ///
    /// An id that is then empty or holds white space inside is
    /// [`ScxmlError::InvalidAttribute`] with the value as written, since no
    /// target or initial could name it. An id that is not an NCName is
    /// [`ScxmlError::UnsafeIdentifier`]. It names the first character that
    /// breaks the rule and the state: the state itself for a state id, the
    /// state that holds the data model for a data id.
    fn written_id(
        &self,
        value: CompactString,
        element: &'static str,
        context: Field,
    ) -> Result<CompactString> {
        let id = value.trim_matches(is_xml_space);
        if id.is_empty() || id.contains(is_xml_space) {
            return Err(ScxmlError::InvalidAttribute {
                element,
                attribute: "id",
                value: value.to_string(),
            });
        }
        if let Some(c) = first_non_ncname_char(id) {
            return Err(ScxmlError::UnsafeIdentifier {
                context,
                state: match context {
                    Field::StateId => Some(id.to_string()),
                    _ => self.state_id(),
                },
                transition: None,
                id: id.to_string(),
                fault: TextFault::Character(c),
            });
        }
        if id.len() == value.len() {
            return Ok(value);
        }
        Ok(CompactString::from(id))
    }

    fn document_element(&mut self, e: Elem<'a>) -> Result<Statechart> {
        if e.ns != Ns::Scxml || e.tag != Tag::Scxml {
            return Err(ScxmlError::UnexpectedElement {
                element: element_name(&e),
                namespace: self.namespace_of(&e),
                parent: None,
                state: None,
            });
        }
        if let Some(span) = self.span(&e)
            && let Some(spans) = &mut self.spans
        {
            spans.chart(span);
        }
        let initial = self.initial_list(&e, "scxml", None)?.unwrap_or_default();
        let name = e.name_attr();
        let datamodel_language = e.attr("datamodel");
        let extensions = e.extensions();
        let version = e
            .attr("version")
            .unwrap_or_else(|| CompactString::const_new("1.0"));
        let binding = match e.value("binding") {
            None | Some("early") => Binding::Early,
            Some("late") => Binding::Late,
            Some(other) => {
                return Err(ScxmlError::InvalidAttribute {
                    element: "scxml",
                    attribute: "binding",
                    value: other.to_string(),
                });
            }
        };

        let states = if e.empty {
            Vec::new()
        } else {
            self.read_states()?
        };

        Ok(Statechart {
            name,
            initial,
            states,
            datamodel: DataModel {
                items: std::mem::take(&mut self.data),
            },
            binding,
            version,
            xmlns: CompactString::const_new(SCXML_NS),
            script: self.script.take(),
            datamodel_language,
            extensions,
        })
    }

    // ── States ─────────────────────────────────────────────────────────

    /// The content of the document element, read on an explicit stack of
    /// frames, one per open state and one per open list of actions, held in
    /// `frames`. A start tag that opens a container pushes a frame, its end
    /// tag pops it and hands the finished value to the frame below, so no
    /// function of the reader calls itself for a nested state or action, and
    /// the reader's own stack does not grow with the nesting of the document.
    fn read_states(&mut self) -> Result<Vec<State>> {
        let mut frames = vec![Frame::Chart { states: Vec::new() }];
        loop {
            match self.next()? {
                Ev::Elem(child) => self.open(&mut frames, child)?,
                Ev::End => {
                    if let Some(states) = self.close(&mut frames)? {
                        return Ok(states);
                    }
                }
                Ev::Eof => return Err(self.eof_in(frames.last().map_or("scxml", Frame::name))),
                Ev::DocType => return Err(self.misplaced_doctype()),
                _ => {}
            }
        }
    }

    /// The error for a value that has no frame to go to, which the order in
    /// which frames are pushed rules out.
    fn lost(&self) -> ScxmlError {
        self.err("the reader holds no open element for this one")
    }

    /// A start tag read inside the frame on top of `frames`.
    fn open(&mut self, frames: &mut Vec<Frame>, child: Elem<'a>) -> Result<()> {
        let Some(top) = frames.last_mut() else {
            return Err(self.lost());
        };
        match top {
            Frame::Chart { states } => {
                let hint = match child.tag {
                    Tag::State => StateKind::Compound,
                    Tag::Parallel => StateKind::Parallel,
                    Tag::Final => StateKind::Final,
                    Tag::Datamodel => {
                        let items = self.datamodel(&child)?;
                        join(&mut self.data, items);
                        return Ok(());
                    }
                    // SCXML allows <history> only inside <state> and
                    // <parallel>; one here would otherwise be skipped as
                    // unknown content, and the chart would lose a state
                    // without a word.
                    Tag::History => {
                        let id = child.value("id").unwrap_or_default();
                        return Err(ScxmlError::OrphanHistory(
                            id.trim_matches(is_xml_space).to_string(),
                        ));
                    }
                    // The chart's script, run when the document is loaded.
                    Tag::Script => {
                        if self.script.is_some() {
                            return Err(self.unexpected_element(&child, "scxml"));
                        }
                        let content = self.script(&child)?;
                        self.script = Some(content);
                        return Ok(());
                    }
                    _ => return self.unread(&child, "scxml"),
                };
                self.enter_state(&child, 0)?;
                match self.open_state(child, hint, 0)? {
                    Step::Done(state) => states.push(state),
                    Step::Open(frame) => frames.push(frame),
                }
            }
            Frame::State(state) => {
                let depth = state.depth + 1;
                let hint = match child.tag {
                    Tag::State => StateKind::Compound,
                    Tag::Parallel => StateKind::Parallel,
                    Tag::Final => StateKind::Final,
                    Tag::History => {
                        self.enter_state(&child, depth)?;
                        match self.open_history(child)? {
                            Step::Done(history) => state.parts.children.push(history),
                            Step::Open(frame) => frames.push(frame),
                        }
                        return Ok(());
                    }
                    Tag::Transition => {
                        if let Some(frame) = self.open_transition(child, &mut state.parts)? {
                            frames.push(frame);
                        }
                        return Ok(());
                    }
                    Tag::OnEntry => {
                        if !child.empty {
                            frames.push(self.open_list(&child, 0, ListOwner::OnEntry));
                        }
                        return Ok(());
                    }
                    Tag::OnExit => {
                        if !child.empty {
                            frames.push(self.open_list(&child, 0, ListOwner::OnExit));
                        }
                        return Ok(());
                    }
                    Tag::Initial => {
                        let frame =
                            self.open_initial(&state.parts, &child, state.hint, &state.id)?;
                        frames.push(frame);
                        self.in_initial = true;
                        return Ok(());
                    }
                    Tag::Datamodel => {
                        let items = self.datamodel(&child)?;
                        join(&mut state.parts.datamodel, items);
                        return Ok(());
                    }
                    Tag::Invoke => {
                        self.count_action()?;
                        match self.open_invoke(&child)? {
                            Step::Done(invoke) => state.parts.invokes.push(invoke),
                            Step::Open(frame) => frames.push(frame),
                        }
                        return Ok(());
                    }
                    Tag::DoneData => {
                        if state.parts.donedata.is_some() {
                            return Err(self.unexpected_element(&child, state_element(state.hint)));
                        }
                        state.parts.donedata = Some(self.donedata(&child)?);
                        return Ok(());
                    }
                    _ => return self.unread(&child, state_element(state.hint)),
                };
                self.enter_state(&child, depth)?;
                match self.open_state(child, hint, depth)? {
                    Step::Done(nested) => state.parts.children.push(nested),
                    Step::Open(frame) => frames.push(frame),
                }
            }
            Frame::History(history) => match child.tag {
                Tag::Transition => {
                    if let Some(frame) = self.open_transition(child, &mut history.parts)? {
                        frames.push(frame);
                    }
                }
                _ => self.unread(&child, "history")?,
            },
            Frame::Invoke(invoke) => {
                if let Some(frame) = self.invoke_child(invoke, &child)? {
                    frames.push(frame);
                }
            }
            Frame::Initial(initial) => {
                if child.tag != Tag::Transition || initial.targets.is_some() {
                    return Err(self.unexpected_element(&child, "initial"));
                }
                initial.targets = Some(self.initial_transition(&child, &initial.id)?);
                if !child.empty {
                    frames.push(self.open_list(&child, 0, ListOwner::Initial));
                }
            }
            Frame::Actions(list) => {
                if matches!(list.owner, ListOwner::If { .. })
                    && matches!(child.tag, Tag::ElseIf | Tag::Else)
                {
                    self.branch(list, &child)?;
                } else {
                    match self.open_action(child, list.depth, &list.qname)? {
                        (Step::Done(action), span) => {
                            list.list.push(action);
                            list.spans.extend(span);
                        }
                        (Step::Open(mut frame), span) => {
                            if let Frame::Actions(nested) = &mut frame {
                                nested.span = span;
                            }
                            frames.push(frame);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// An end tag: the frame on top of `frames` is finished and handed to the
    /// frame below. Returns the top-level states when the document element
    /// ends.
    fn close(&mut self, frames: &mut Vec<Frame>) -> Result<Option<Vec<State>>> {
        let Some(frame) = frames.pop() else {
            return Err(self.lost());
        };
        match frame {
            Frame::Chart { states } => return Ok(Some(states)),
            Frame::State(mut frame) => {
                let state = self.finish_state(&mut frame)?;
                self.spare_state = Some(frame);
                self.give_state(frames, state)?;
            }
            Frame::History(history) => {
                self.state_ids.pop();
                let HistoryFrame {
                    mut state,
                    index,
                    mut parts,
                } = *history;
                state.transitions = std::mem::take(&mut parts.transitions);
                self.finish_spans(index, &mut parts, true);
                self.give_state(frames, state)?;
            }
            Frame::Invoke(invoke) => {
                let Some(Frame::State(state)) = frames.last_mut() else {
                    return Err(self.lost());
                };
                state.parts.invokes.push(invoke.invoke);
                join(&mut state.parts.finalize_spans, invoke.finalize_spans);
            }
            Frame::Initial(initial) => {
                self.in_initial = false;
                let InitialFrame {
                    id,
                    targets,
                    actions,
                    spans,
                } = *initial;
                let Some(targets) = targets else {
                    return Err(Self::no_initial_transition(&id));
                };
                let Some(Frame::State(state)) = frames.last_mut() else {
                    return Err(self.lost());
                };
                state.parts.initial_element = Some(targets);
                state.parts.initial_actions = actions;
                state.parts.initial_spans = spans;
            }
            Frame::Actions(mut frame) => {
                self.finish_list(frames, &mut frame)?;
                self.spare_list = Some(frame);
            }
        }
        Ok(None)
    }

    /// Hand a finished state to the chart or the state that holds it.
    fn give_state(&self, frames: &mut [Frame], state: State) -> Result<()> {
        match frames.last_mut() {
            Some(Frame::Chart { states }) => states.push(state),
            Some(Frame::State(parent)) => parent.parts.children.push(state),
            _ => return Err(self.lost()),
        }
        Ok(())
    }

    /// A `<state>`, `<parallel>` or `<final>` at `depth`, which the caller
    /// has already checked against the depth limit and counted: finished at
    /// once when the element is empty, else a frame for its content.
    fn open_state(
        &mut self,
        mut e: Elem<'a>,
        hint: StateKind,
        depth: usize,
    ) -> Result<Step<State>> {
        let id = self.state_id_attr(&mut e, state_element(hint))?;
        if hint != StateKind::Compound && e.value("initial").is_some() {
            return Err(ScxmlError::InitialNotAllowed(id.to_string()));
        }
        let initial_attr = self.initial_list(&e, state_element(hint), Some(&id))?;
        let index = self.state_span(&id, &e);
        self.state_ids.push(id.clone());
        let mut frame = StateFrame {
            id,
            hint,
            depth,
            qname: CompactString::from(e.qname()),
            initial_attr,
            extensions: e.extensions(),
            parts: StateParts::default(),
            index,
        };
        if e.empty {
            return self.finish_state(&mut frame).map(Step::Done);
        }
        Ok(Step::Open(Frame::State(boxed(
            &mut self.spare_state,
            frame,
        ))))
    }

    /// The state of a frame whose end tag was read, taken out of the frame.
    fn finish_state(&mut self, frame: &mut StateFrame) -> Result<State> {
        self.state_ids.pop();
        let id = std::mem::take(&mut frame.id);
        let hint = frame.hint;
        let qname = std::mem::take(&mut frame.qname);
        let initial_attr = frame.initial_attr.take();
        let extensions = std::mem::take(&mut frame.extensions);
        let mut parts = std::mem::take(&mut frame.parts);
        self.finish_spans(frame.index, &mut parts, false);
        if initial_attr.is_some() && parts.initial_element.is_some() {
            return Err(ScxmlError::UnexpectedAttribute {
                element: qname.to_string(),
                attribute: "initial".to_string(),
                state: Some(id.to_string()),
            });
        }
        let kind = match hint {
            StateKind::Final => StateKind::Final,
            StateKind::Parallel => StateKind::Parallel,
            _ if parts.children.is_empty() => StateKind::Atomic,
            _ => StateKind::Compound,
        };
        // A state without children takes no initial, by attribute or by
        // element.
        if kind == StateKind::Atomic && (initial_attr.is_some() || parts.initial_element.is_some())
        {
            return Err(ScxmlError::InitialNotAllowed(id.to_string()));
        }
        Ok(State {
            id,
            kind,
            transitions: parts.transitions,
            on_entry: parts.on_entry,
            on_exit: parts.on_exit,
            children: parts.children,
            initial: initial_attr.or(parts.initial_element).unwrap_or_default(),
            initial_actions: parts.initial_actions,
            invokes: parts.invokes,
            datamodel: DataModel {
                items: parts.datamodel,
            },
            donedata: parts.donedata.unwrap_or_default(),
            extensions,
        })
    }

    /// A `<history>`, which the caller has checked against the depth limit
    /// and counted. Its one child the reader reads is a `<transition>`.
    fn open_history(&mut self, mut e: Elem<'a>) -> Result<Step<State>> {
        let id = self.state_id_attr(&mut e, "history")?;
        let kind = match e.value("type") {
            None | Some("shallow") => HistoryKind::Shallow,
            Some("deep") => HistoryKind::Deep,
            Some(other) => {
                return Err(ScxmlError::InvalidAttribute {
                    element: "history",
                    attribute: "type",
                    value: other.to_string(),
                });
            }
        };
        let index = self.state_span(&id, &e);
        let mut state = State::history(id.clone(), kind);
        state.extensions = e.extensions();
        if e.empty {
            self.finish_spans(index, &mut StateParts::default(), true);
            return Ok(Step::Done(state));
        }
        self.state_ids.push(id);
        Ok(Step::Open(Frame::History(Box::new(HistoryFrame {
            state,
            index,
            parts: StateParts::default(),
        }))))
    }

    /// `UnexpectedAttribute` for an attribute of the transition of `<initial>`.
    fn initial_attribute(attribute: &str, id: &str) -> ScxmlError {
        ScxmlError::UnexpectedAttribute {
            element: "transition".to_string(),
            attribute: attribute.to_string(),
            state: Some(id.to_string()),
        }
    }

    /// An `<initial>` child of the state `id`, which reads its one
    /// transition in a frame of its own.
    fn open_initial(
        &self,
        parts: &StateParts,
        e: &Elem<'a>,
        hint: StateKind,
        id: &str,
    ) -> Result<Frame> {
        if hint != StateKind::Compound {
            return Err(ScxmlError::InitialNotAllowed(id.to_string()));
        }
        if parts.initial_element.is_some() {
            return Err(self.unexpected_element(e, state_element(hint)));
        }
        if e.empty {
            return Err(Self::no_initial_transition(id));
        }
        Ok(Frame::Initial(Box::new(InitialFrame {
            id: CompactString::from(id),
            targets: None,
            actions: Vec::new(),
            spans: Vec::new(),
        })))
    }

    /// `MissingElement` for an `<initial>` without a `<transition>`.
    fn no_initial_transition(id: &str) -> ScxmlError {
        ScxmlError::MissingElement {
            element: "transition",
            parent: "initial",
            state: Some(id.to_string()),
        }
    }

    /// The targets of the transition of `<initial>` in the state `id`, every
    /// one kept in order. The transition carries no event, cond, delay or
    /// quorum; its content is read as the state's initial content.
    fn initial_transition(&mut self, e: &Elem<'a>, id: &str) -> Result<Vec<CompactString>> {
        for attribute in ["event", "cond", "delay"] {
            if e.value(attribute).is_some() {
                return Err(Self::initial_attribute(attribute, id));
            }
        }
        if e.ext_attr("quorum").is_some() {
            return Err(Self::initial_attribute("gnomes:quorum", id));
        }
        match e.value("type") {
            None | Some("external") | Some("internal") => {}
            Some(other) => {
                return Err(ScxmlError::InvalidAttribute {
                    element: "transition",
                    attribute: "type",
                    value: other.to_string(),
                });
            }
        }
        let Some(written) = e.value("target") else {
            return Err(Self::missing("transition", "target"));
        };
        let targets: Vec<CompactString> = xml_tokens(written).map(CompactString::from).collect();
        self.count_targets(targets.len())?;
        if targets.is_empty() {
            return Err(Self::missing("transition", "target"));
        }
        not_ncname_among(&targets, Field::StateInitial, Some(id), None)?;
        Ok(targets)
    }

    /// A `<transition>`, recorded in `parts` at once when the element is
    /// empty, else a frame for its actions.
    fn open_transition(
        &mut self,
        mut e: Elem<'a>,
        parts: &mut StateParts,
    ) -> Result<Option<Frame>> {
        let span = self.span(&e);
        self.count_transition()?;
        let quorum = match e.ext_attr("quorum") {
            None => None,
            Some(value) => {
                Some(
                    parse_quorum(value).ok_or_else(|| ScxmlError::InvalidAttribute {
                        element: "transition",
                        attribute: "gnomes:quorum",
                        value: value.to_string(),
                    })?,
                )
            }
        };
        let transition_type = match e.value("type") {
            None | Some("external") => TransitionType::External,
            Some("internal") => TransitionType::Internal,
            Some(other) => {
                return Err(ScxmlError::InvalidAttribute {
                    element: "transition",
                    attribute: "type",
                    value: other.to_string(),
                });
            }
        };
        let transition = Transition {
            event: e.take("event"),
            guard: e.take("cond"),
            targets: e
                .value("target")
                .map(|t| xml_tokens(t).map(CompactString::from).collect())
                .unwrap_or_default(),
            transition_type,
            actions: Vec::new(),
            delay: e.take("delay"),
            quorum,
            extensions: e.extensions(),
            children_before: u32::try_from(parts.children.len()).unwrap_or(u32::MAX),
        };
        self.count_targets(transition.targets.len())?;
        not_ncname_among(
            &transition.targets,
            Field::TransitionTarget,
            self.state_ids.last().map(CompactString::as_str),
            Some(parts.transitions.len()),
        )?;
        parts.transition_spans.extend(span);
        if e.empty {
            parts.transitions.push(transition);
            return Ok(None);
        }
        Ok(Some(self.open_list(
            &e,
            0,
            ListOwner::Transition(transition),
        )))
    }

    /// The items of a `<datamodel>`, in document order. A `<data>` holds at
    /// most one of `expr`, `src` and content (SCXML 1.0, 5.3); its content
    /// is kept as written.
    fn datamodel(&mut self, e: &Elem<'a>) -> Result<Vec<DataItem>> {
        let mut items = Vec::new();
        if e.empty {
            return Ok(items);
        }
        loop {
            match self.next()? {
                Ev::Elem(mut child) if child.tag == Tag::Data => {
                    let id = self.id_attr(&mut child, "data")?;
                    if !self.data_ids.insert(id.clone()) {
                        return Err(ScxmlError::DuplicateId {
                            kind: IdKind::Data,
                            state: self.state_id(),
                            transition: None,
                            id: id.to_string(),
                        });
                    }
                    let value = match (child.take("expr"), child.take("src")) {
                        (Some(_), Some(_)) => {
                            return Err(self.unexpected_attribute("data", "src"));
                        }
                        (Some(expr), None) => Some(DataValue::Expr(expr)),
                        (None, Some(src)) => Some(DataValue::Src(src)),
                        (None, None) => None,
                    };
                    let content = self.raw_content(&child)?;
                    let value = match (value, content) {
                        (Some(DataValue::Expr(_)), Some(_)) => {
                            return Err(self.unexpected_attribute("data", "expr"));
                        }
                        (Some(_), Some(_)) => {
                            return Err(self.unexpected_attribute("data", "src"));
                        }
                        (None, Some(content)) => Some(DataValue::Content(content)),
                        (value, None) => value,
                    };
                    items.push(DataItem { id, value });
                }
                Ev::Elem(child) => self.unread(&child, "datamodel")?,
                Ev::End => return Ok(items),
                Ev::Eof => return Err(self.eof_in("datamodel")),
                Ev::DocType => return Err(self.misplaced_doctype()),
                _ => {}
            }
        }
    }

    /// `UnexpectedAttribute` for `attribute` of `element` in the innermost
    /// open state.
    fn unexpected_attribute(&self, element: &str, attribute: &str) -> ScxmlError {
        ScxmlError::UnexpectedAttribute {
            element: element.to_string(),
            attribute: attribute.to_string(),
            state: self.state_id(),
        }
    }

    /// The content of `e` as written: the source text between its start tag
    /// and its end tag, references not replaced and markup kept. `None` when
    /// the element is empty or holds only XML white space.
    fn raw_content(&mut self, e: &Elem<'a>) -> Result<Option<CompactString>> {
        if e.empty {
            return Ok(None);
        }
        let start = self.reader.buffer_position();
        let mut open = 0usize;
        self.raw = true;
        loop {
            match self.next()? {
                Ev::Elem(child) if !child.empty => open += 1,
                Ev::End if open == 0 => break,
                Ev::End => open -= 1,
                Ev::Eof => return Err(self.eof_in(e.qname())),
                Ev::DocType => return Err(self.misplaced_doctype()),
                _ => {}
            }
        }
        self.raw = false;
        let range =
            usize::try_from(start).unwrap_or(usize::MAX)..usize::try_from(self.pos).unwrap_or(0);
        let Some(text) = self.text.get(range) else {
            return Err(self.lost());
        };
        if is_xml_whitespace(text) {
            return Ok(None);
        }
        Ok(Some(CompactString::from(text)))
    }

    // ── Executable content ─────────────────────────────────────────────

    /// The frame of an element whose content is a list of actions at action
    /// depth `depth`.
    fn open_list(&mut self, e: &Elem<'_>, depth: usize, owner: ListOwner) -> Frame {
        let frame = ActionsFrame {
            list: Vec::new(),
            depth,
            qname: CompactString::from(e.qname()),
            owner,
            spans: Vec::new(),
            span: None,
        };
        Frame::Actions(boxed(&mut self.spare_list, frame))
    }

    /// One element of executable content at action depth `depth`, a child
    /// of `parent`: finished at once, or a frame for an `<if>` or a
    /// `<foreach>` that holds actions.
    fn open_action(
        &mut self,
        mut e: Elem<'a>,
        depth: usize,
        parent: &str,
    ) -> Result<(Step<Action>, Option<Span>)> {
        let span = self.span(&e);
        if depth > self.bounds.max_action_depth {
            return Err(ScxmlError::LimitExceeded {
                what: Limit::ActionNesting,
                limit: self.bounds.max_action_depth,
                actual: depth,
            });
        }
        self.count_action()?;
        let kind = match e.tag {
            Tag::Raise => {
                let event = e
                    .take("event")
                    .ok_or_else(|| Self::missing("raise", "event"))?;
                self.finish_childless(&e)?;
                ActionKind::Raise { event }
            }
            Tag::Send => self.send(&e)?,
            Tag::Assign => {
                let location = e
                    .take("location")
                    .ok_or_else(|| Self::missing("assign", "location"))?;
                let expr = e.take("expr");
                let value = match (expr, self.raw_content(&e)?) {
                    (Some(_), Some(_)) => return Err(self.unexpected_attribute(e.qname(), "expr")),
                    (Some(expr), None) => Content::Expr(expr),
                    (None, Some(inline)) => Content::Inline(inline),
                    (None, None) => Content::Expr(CompactString::default()),
                };
                ActionKind::Assign { location, value }
            }
            Tag::Log => {
                let kind = ActionKind::Log {
                    label: e.take("label"),
                    expr: e.take("expr"),
                };
                self.finish_childless(&e)?;
                kind
            }
            Tag::Cancel => {
                let sendid = self
                    .id_value(self.pair(&e, "sendid", "sendidexpr")?, Field::CancelSendId)?
                    .unwrap_or_else(|| ValueOrExpr::Value(CompactString::default()));
                self.finish_childless(&e)?;
                ActionKind::Cancel { sendid }
            }
            // The `<if>` and each `<elseif>` must carry `cond`, and nothing
            // follows an `<else>` but its actions.
            Tag::If => {
                let cond = e.take("cond").ok_or_else(|| Self::missing("if", "cond"))?;
                if !e.empty {
                    let owner = ListOwner::If {
                        cond,
                        actions: Vec::new(),
                        else_ifs: Vec::new(),
                        branch: Branch::Then,
                    };
                    return Ok((Step::Open(self.open_list(&e, depth + 1, owner)), span));
                }
                ActionKind::If {
                    cond,
                    actions: Vec::new(),
                    else_ifs: Vec::new(),
                    else_actions: None,
                }
            }
            Tag::Foreach => {
                let array = e.take("array").unwrap_or_default();
                let item = e.take("item").unwrap_or_default();
                let index = e.take("index");
                if !e.empty {
                    let owner = ListOwner::Foreach { array, item, index };
                    return Ok((Step::Open(self.open_list(&e, depth + 1, owner)), span));
                }
                ActionKind::Foreach {
                    array,
                    item,
                    index,
                    actions: Vec::new(),
                }
            }
            Tag::Script => ActionKind::Script {
                content: self.script(&e)?,
            },
            // An invocation belongs to a state, not to executable content.
            Tag::Invoke => {
                return Err(ScxmlError::UnexpectedElement {
                    element: "invoke".to_string(),
                    namespace: self.namespace_of(&e),
                    parent: Some(parent.to_string()),
                    state: self.state_ids.last().map(|id| id.to_string()),
                });
            }
            Tag::ExtAction => self.extension_action(&e)?,
            // An SCXML element that is not executable content (a state, a
            // transition, <onentry>, <data>, an <elseif> outside an <if>)
            // would otherwise be read as a custom action of its name.
            _ if is_known_scxml(&e) => return Err(self.unexpected_element(&e, parent)),
            _ => {
                self.refuse_unread_extension(&e, parent)?;
                let name = CompactString::from(e.qname());
                self.finish(&e)?;
                ActionKind::Custom {
                    name,
                    params: Vec::new(),
                }
            }
        };
        Ok((Step::Done(Action { kind }), span))
    }

    /// An `<elseif>` or an `<else>` in the `<if>` of `frame`: the actions
    /// read so far go to the branch they belong to, and the ones that follow
    /// fill the new branch.
    fn branch(&mut self, frame: &mut ActionsFrame, child: &Elem<'a>) -> Result<()> {
        let ListOwner::If {
            actions,
            else_ifs,
            branch,
            ..
        } = &mut frame.owner
        else {
            return Err(self.lost());
        };
        if matches!(branch, Branch::Else) {
            let element = if child.tag == Tag::ElseIf {
                "elseif"
            } else {
                "else"
            };
            return Err(ScxmlError::UnexpectedElement {
                element: element.to_string(),
                namespace: self.namespace_of(child),
                parent: Some("if".to_string()),
                state: self.state_ids.last().map(|id| id.to_string()),
            });
        }
        let next = if child.tag == Tag::ElseIf {
            let cond = child
                .attr("cond")
                .ok_or_else(|| Self::missing("elseif", "cond"))?;
            Branch::ElseIf(cond)
        } else {
            Branch::Else
        };
        let read = std::mem::take(&mut frame.list);
        match std::mem::replace(branch, next) {
            Branch::Then => *actions = read,
            Branch::ElseIf(cond) => else_ifs.push(ElseIf {
                cond,
                actions: read,
            }),
            Branch::Else => {}
        }
        self.finish_childless(child)
    }

    /// The end of a list of actions: the list goes to the transition, the
    /// state or the action it belongs to.
    /// The frame is left with nothing to hand on, to be filled again.
    fn finish_list(&self, frames: &mut [Frame], frame: &mut ActionsFrame) -> Result<()> {
        let list = std::mem::take(&mut frame.list);
        let spans = std::mem::take(&mut frame.spans);
        let span = frame.span.take();
        // The owner of a frame whose list was handed on is never read: the
        // next `open_list` that takes the frame sets its own.
        let owner = std::mem::replace(&mut frame.owner, ListOwner::OnEntry);
        let action = match owner {
            ListOwner::Transition(mut transition) => {
                transition.actions = list;
                let parts = match frames.last_mut() {
                    Some(Frame::State(state)) => &mut state.parts,
                    Some(Frame::History(history)) => &mut history.parts,
                    _ => return Err(self.lost()),
                };
                parts.transitions.push(transition);
                join(&mut parts.transition_action_spans, spans);
                return Ok(());
            }
            ListOwner::OnEntry => {
                let Some(Frame::State(state)) = frames.last_mut() else {
                    return Err(self.lost());
                };
                join(&mut state.parts.on_entry, list);
                join(&mut state.parts.on_entry_spans, spans);
                return Ok(());
            }
            ListOwner::OnExit => {
                let Some(Frame::State(state)) = frames.last_mut() else {
                    return Err(self.lost());
                };
                join(&mut state.parts.on_exit, list);
                join(&mut state.parts.on_exit_spans, spans);
                return Ok(());
            }
            ListOwner::Initial => {
                let Some(Frame::Initial(initial)) = frames.last_mut() else {
                    return Err(self.lost());
                };
                initial.actions = list;
                initial.spans = spans;
                return Ok(());
            }
            ListOwner::Finalize => {
                let Some(Frame::Invoke(invoke)) = frames.last_mut() else {
                    return Err(self.lost());
                };
                invoke.invoke.finalize = list;
                invoke.finalize_spans = spans;
                return Ok(());
            }
            ListOwner::Foreach { array, item, index } => ActionKind::Foreach {
                array,
                item,
                index,
                actions: list,
            },
            ListOwner::If {
                cond,
                mut actions,
                mut else_ifs,
                branch,
            } => {
                let mut else_actions = None;
                match branch {
                    Branch::Then => actions = list,
                    Branch::ElseIf(cond) => else_ifs.push(ElseIf {
                        cond,
                        actions: list,
                    }),
                    Branch::Else => else_actions = Some(list),
                }
                ActionKind::If {
                    cond,
                    actions,
                    else_ifs,
                    else_actions,
                }
            }
        };
        let Some(Frame::Actions(below)) = frames.last_mut() else {
            return Err(self.lost());
        };
        below.list.push(Action { kind: action });
        below.spans.extend(span);
        below.spans.extend(spans);
        Ok(())
    }

    /// The span of an element's start tag, `None` when the reader builds
    /// no span table.
    fn span(&mut self, e: &Elem<'_>) -> Option<Span> {
        let offset = usize::try_from(e.pos).unwrap_or(usize::MAX);
        let src = self.src;
        self.spans.as_mut().map(|spans| spans.at(src, offset))
    }

    /// Record the next state in pre-order, `id` at the start tag `e`, in
    /// the span table: its position there, `None` when there is no table.
    fn state_span(&mut self, id: &str, e: &Elem<'_>) -> Option<usize> {
        let span = self.span(e)?;
        self.spans.as_mut().map(|spans| spans.state(id, span))
    }

    /// Record the spans of `parts` for the state at `index` in the span
    /// table, `history` for a history state.
    fn finish_spans(&mut self, index: Option<usize>, parts: &mut StateParts, history: bool) {
        if let Some(spans) = &mut self.spans
            && let Some(index) = index
        {
            spans.finish_state(index, parts.spans(history));
        }
    }

    /// The pair of attributes `value` and `expr` of `e`: the first as
    /// [`ValueOrExpr::Value`], the second as [`ValueOrExpr::Expr`]. Both is
    /// `UnexpectedAttribute` naming the later in document order.
    fn pair(&self, e: &Elem<'_>, value: &str, expr: &str) -> Result<Option<ValueOrExpr>> {
        match (e.attr_index(value), e.attr_index(expr)) {
            (Some(first), Some(second)) => {
                let later = if first < second { expr } else { value };
                Err(self.unexpected_attribute(e.qname(), later))
            }
            (Some(_), None) => Ok(e.attr(value).map(ValueOrExpr::Value)),
            (None, Some(_)) => Ok(e.attr(expr).map(ValueOrExpr::Expr)),
            (None, None) => Ok(None),
        }
    }

    /// The value form of the `id` of a `<send>` or an `<invoke>`, or of the
    /// `sendid` of a `<cancel>`, in the field `context`. It is an XML ID or
    /// IDREF, read without the XML white space around it. One that is then
    /// empty stays the empty value, which is how the model holds a
    /// `<cancel>` without either attribute. Any other that is not an NCName
    /// is [`ScxmlError::UnsafeIdentifier`], naming the state that holds it.
    fn id_value(&self, pair: Option<ValueOrExpr>, context: Field) -> Result<Option<ValueOrExpr>> {
        let Some(ValueOrExpr::Value(value)) = pair else {
            return Ok(pair);
        };
        let id = value.trim_matches(is_xml_space);
        if let Some(c) = first_non_ncname_char(id) {
            return Err(ScxmlError::UnsafeIdentifier {
                context,
                state: self.state_id(),
                transition: None,
                id: id.to_string(),
                fault: TextFault::Character(c),
            });
        }
        if id.len() == value.len() {
            return Ok(Some(ValueOrExpr::Value(value)));
        }
        Ok(Some(ValueOrExpr::Value(CompactString::from(id))))
    }

    /// The ids of a `namelist` attribute, split by XML white space.
    fn namelist(e: &Elem<'_>) -> Option<Vec<CompactString>> {
        e.value("namelist")
            .map(|names| xml_tokens(names).map(CompactString::from).collect())
    }

    /// A `<send>`: its message from `event`, `eventexpr` or `<content>`,
    /// with `namelist` and `<param>`; `target`, `type`, `id` and `delay`,
    /// each as a value or as an expression.
    fn send(&mut self, e: &Elem<'a>) -> Result<ActionKind> {
        let event = self.pair(e, "event", "eventexpr")?;
        let target = self.pair(e, "target", "targetexpr")?;
        let send_type = self.pair(e, "type", "typeexpr")?;
        let id = self.id_value(self.pair(e, "id", "idlocation")?, Field::SendId)?;
        let delay = self.pair(e, "delay", "delayexpr")?;
        let namelist = Self::namelist(e);
        let content_allowed = event.is_none() && namelist.is_none();
        let (params, content) = self.message_children(e, "send", content_allowed)?;
        let message = match (event, content) {
            (_, Some(content)) => SendMessage::Content(content),
            (Some(event), None) => SendMessage::Event {
                event,
                namelist: namelist.unwrap_or_default(),
                params,
            },
            (None, None) => return Err(Self::missing("send", "event")),
        };
        Ok(ActionKind::Send {
            message,
            target,
            send_type,
            id,
            delay,
        })
    }

    /// The `<param>` and `<content>` children of a `<send>` or a
    /// `<donedata>` named `parent`: params, or one content, which is refused
    /// unless `content_allowed`. The second of a pair is refused, as is a
    /// known SCXML element; other children are skipped.
    fn message_children(
        &mut self,
        e: &Elem<'a>,
        parent: &str,
        content_allowed: bool,
    ) -> Result<(Vec<Param>, Option<Content>)> {
        let mut params = Vec::new();
        let mut content = None;
        if e.empty {
            return Ok((params, content));
        }
        loop {
            match self.next()? {
                Ev::Elem(child) if child.tag == Tag::Param => {
                    if content.is_some() {
                        return Err(self.unexpected_element(&child, parent));
                    }
                    params.push(self.param(&child)?);
                }
                Ev::Elem(child) if child.tag == Tag::Content => {
                    if !content_allowed || content.is_some() || !params.is_empty() {
                        return Err(self.unexpected_element(&child, parent));
                    }
                    content = Some(self.content(&child)?);
                }
                Ev::Elem(child) => self.unread(&child, parent)?,
                Ev::End => return Ok((params, content)),
                Ev::Eof => return Err(self.eof_in(e.qname())),
                Ev::DocType => return Err(self.misplaced_doctype()),
                _ => {}
            }
        }
    }

    /// A `<param>`: its `name` and one of `expr` and `location`.
    fn param(&mut self, e: &Elem<'a>) -> Result<Param> {
        let name = e
            .name_attr()
            .ok_or_else(|| Self::missing("param", "name"))?;
        let value = match self.pair(e, "expr", "location")? {
            Some(ValueOrExpr::Value(expr)) => ParamValue::Expr(expr),
            Some(ValueOrExpr::Expr(location)) => ParamValue::Location(location),
            None => return Err(Self::missing("param", "expr")),
        };
        self.finish_childless(e)?;
        Ok(Param { name, value })
    }

    /// A `<content>`: its `expr`, or its content as written.
    fn content(&mut self, e: &Elem<'a>) -> Result<Content> {
        let expr = e.attr("expr");
        match (expr, self.raw_content(e)?) {
            (Some(_), Some(_)) => Err(self.unexpected_attribute(e.qname(), "expr")),
            (Some(expr), None) => Ok(Content::Expr(expr)),
            (None, inline) => Ok(Content::Inline(inline.unwrap_or_default())),
        }
    }

    /// A `<donedata>`: a `<content>` or one or more `<param>`.
    fn donedata(&mut self, e: &Elem<'a>) -> Result<DoneData> {
        match self.message_children(e, "donedata", true)? {
            (_, Some(content)) => Ok(DoneData::Content(content)),
            (params, None) if !params.is_empty() => Ok(DoneData::Params(params)),
            (_, None) => Err(ScxmlError::MissingElement {
                element: "param",
                parent: "donedata",
                state: self.state_id(),
            }),
        }
    }

    /// A state's `<invoke>`: `type`, `src`, `id` and `autoforward` from its
    /// attributes, finished at once when the element is empty, else a frame
    /// for its `<content>`, `<param>` and `<finalize>`.
    fn open_invoke(&mut self, e: &Elem<'a>) -> Result<Step<Invoke>> {
        let invoke_type = self.pair(e, "type", "typeexpr")?;
        let source = self.pair(e, "src", "srcexpr")?.map(InvokeSource::Src);
        let id = self.id_value(self.pair(e, "id", "idlocation")?, Field::InvokeId)?;
        let autoforward = match e.value("autoforward") {
            None | Some("false") => false,
            Some("true") => true,
            Some(other) => {
                return Err(ScxmlError::InvalidAttribute {
                    element: "invoke",
                    attribute: "autoforward",
                    value: other.to_string(),
                });
            }
        };
        let data = Self::namelist(e).map_or_else(InvokeData::default, InvokeData::Namelist);
        let invoke = Invoke {
            id,
            invoke_type,
            source,
            autoforward,
            data,
            finalize: Vec::new(),
        };
        if e.empty {
            return Ok(Step::Done(invoke));
        }
        Ok(Step::Open(Frame::Invoke(Box::new(InvokeFrame {
            invoke,
            qname: CompactString::from(e.qname()),
            finalized: false,
            finalize_spans: Vec::new(),
        }))))
    }

    /// A child of an open `<invoke>`.
    fn invoke_child(&mut self, frame: &mut InvokeFrame, e: &Elem<'a>) -> Result<Option<Frame>> {
        match e.tag {
            Tag::Param => {
                let InvokeData::Params(params) = &mut frame.invoke.data else {
                    return Err(self.unexpected_element(e, &frame.qname));
                };
                params.push(self.param(e)?);
            }
            Tag::Content => {
                if frame.invoke.source.is_some() {
                    return Err(self.unexpected_element(e, &frame.qname));
                }
                frame.invoke.source = Some(InvokeSource::Content(self.content(e)?));
            }
            Tag::Finalize => {
                if frame.finalized {
                    return Err(self.unexpected_element(e, &frame.qname));
                }
                frame.finalized = true;
                if !e.empty {
                    return Ok(Some(self.open_list(e, 0, ListOwner::Finalize)));
                }
            }
            _ => self.unread(e, &frame.qname)?,
        }
        Ok(None)
    }

    /// The namespace an element resolved to, `None` for an element in no
    /// namespace. Called while the element's own bindings are in scope.
    fn namespace_of(&self, e: &Elem<'_>) -> Option<String> {
        match self.namespaces.resolve_element(e.start.name()).0 {
            ResolveResult::Bound(ns) => Some(ns.0.to_string()),
            ResolveResult::Unbound | ResolveResult::Unknown(_) => None,
        }
    }

    /// The text of a `<script>`: text, CDATA and references, trimmed once,
    /// unless `xml:space="preserve"` is in force for it.
    fn script(&mut self, e: &Elem<'a>) -> Result<CompactString> {
        // A script loaded from elsewhere has no place in the model.
        if e.value("src").is_some() {
            return Err(self.unexpected_attribute("script", "src"));
        }
        // The start tag of a non-empty script pushed its own value.
        let preserve = !e.empty && self.space.last() == Some(&true);
        let mut content = String::new();
        if !e.empty {
            loop {
                match self.next()? {
                    Ev::Text(text) | Ev::CData(text) => content.push_str(&text),
                    Ev::Ref(reference) => self.push_reference(&mut content, &reference)?,
                    Ev::Elem(child) => return Err(self.unexpected_element(&child, "script")),
                    Ev::End => break,
                    Ev::Eof => return Err(self.eof_in("script")),
                    Ev::DocType => return Err(self.misplaced_doctype()),
                    Ev::Other => {}
                }
            }
        }
        if preserve {
            return Ok(CompactString::from(content));
        }
        Ok(CompactString::from(content.trim_matches(is_xml_space)))
    }

    fn push_reference(&self, content: &mut String, reference: &BytesRef<'_>) -> Result<()> {
        match self.reference_text(reference)? {
            Replacement::Char(ch) => content.push(ch),
            Replacement::Entity(text) => content.push_str(text),
        }
        Ok(())
    }

    /// What a reference in content stands for, by the rule of
    /// [`resolve_reference`], refused at the reference's position.
    fn reference_text(&self, reference: &BytesRef<'_>) -> Result<Replacement> {
        resolve_reference(reference.as_ref()).map_err(|message| self.err(message))
    }

    /// `<gnomes:action name="..">` with `<gnomes:param name=".." value=".."/>` children.
    fn extension_action(&mut self, e: &Elem<'a>) -> Result<ActionKind> {
        let name = e
            .name_attr()
            .ok_or_else(|| Self::missing("gnomes:action", "name"))?;
        let mut params = Vec::new();
        if !e.empty {
            loop {
                match self.next()? {
                    Ev::Elem(child) if child.tag == Tag::ExtParam => {
                        let param_name = child
                            .name_attr()
                            .ok_or_else(|| Self::missing("gnomes:param", "name"))?;
                        let value = child
                            .attr("value")
                            .ok_or_else(|| Self::missing("gnomes:param", "value"))?;
                        self.no_element_content(&child, "gnomes:param")?;
                        params.push((param_name, value));
                    }
                    Ev::Elem(child) => {
                        return Err(self.unexpected_element(&child, "gnomes:action"));
                    }
                    Ev::End => break,
                    Ev::Eof => return Err(self.eof_in(e.qname())),
                    Ev::DocType => return Err(self.misplaced_doctype()),
                    _ => {}
                }
            }
        }
        Ok(ActionKind::Custom { name, params })
    }

    /// The content of an element that may hold text but no elements, named
    /// `name` in the refusal of a child.
    fn no_element_content(&mut self, e: &Elem<'a>, name: &str) -> Result<()> {
        if e.empty {
            return Ok(());
        }
        loop {
            match self.next()? {
                Ev::Elem(child) => return Err(self.unexpected_element(&child, name)),
                Ev::End => return Ok(()),
                Ev::Eof => return Err(self.eof_in(e.qname())),
                Ev::DocType => return Err(self.misplaced_doctype()),
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn reading_at_the_depth_ceiling_fits_a_small_stack() {
        use super::{MAX_ACTION_DEPTH, ParseBounds, parse_xml_bounded};

        let levels = crate::ceiling_factor() * crate::Depth::CEILING;
        // States `s0` to `s{levels}`, the deepest holding `<if>`s nested
        // `MAX_ACTION_DEPTH` levels, each in the `<elseif>` branch of the one
        // above it.
        let mut xml = String::from(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s0">"#,
        );
        for depth in 0..=levels {
            xml.push_str(&format!(r#"<state id="s{depth}">"#));
        }
        xml.push_str("<onentry>");
        for _ in 0..MAX_ACTION_DEPTH {
            xml.push_str(r#"<if cond="c"><elseif cond="d"/>"#);
        }
        xml.push_str(r#"<raise event="deepest"/>"#);
        for _ in 0..MAX_ACTION_DEPTH {
            xml.push_str("</if>");
        }
        xml.push_str("</onentry>");
        for _ in 0..=levels {
            xml.push_str("</state>");
        }
        xml.push_str("</scxml>");

        let read = std::thread::Builder::new()
            .stack_size(crate::CEILING_STACK)
            .spawn(move || {
                parse_xml_bounded(&xml, &ParseBounds::trusted(levels))
                    .map(|chart| chart.states.len())
            })
            .expect("a thread")
            .join()
            .expect("the reader returns on a 2 MiB stack");
        assert_eq!(read, Ok(1));
    }

    #[test]
    fn the_attribute_bound_is_checked_before_any_value_is_normalised() {
        use super::{Limit, NORMALISED_VALUES, ParseBounds, parse_xml_bounded};

        let document = |name: &str| {
            format!(
                r#"<scxml name="{name}" xmlns="http://www.w3.org/2005/07/scxml"><state id="a"/></scxml>"#
            )
        };
        let bounds = ParseBounds {
            max_attribute_bytes: Some(64),
            ..ParseBounds::trusted(crate::DEFAULT_MAX_DEPTH)
        };
        NORMALISED_VALUES.with(|count| count.set(0));
        let read = parse_xml_bounded(&document(&"n".repeat(65)), &bounds);
        assert_eq!(
            read,
            Err(ScxmlError::LimitExceeded {
                what: Limit::AttributeBytes,
                limit: 64,
                actual: 65,
            })
        );
        assert_eq!(NORMALISED_VALUES.with(std::cell::Cell::get), 0);

        let read = parse_xml_bounded(&document(&"n".repeat(64)), &bounds);
        assert!(read.is_ok(), "{read:?}");
        assert!(NORMALISED_VALUES.with(std::cell::Cell::get) > 0);
    }

    #[test]
    fn a_namespace_declaration_is_read_once() {
        use super::{NORMALISED_VALUES, parse_xml};

        NORMALISED_VALUES.with(|count| count.set(0));
        let read = parse_xml(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:x="urn:x" initial="a"><final id="a"/></scxml>"#,
        );
        assert!(read.is_ok(), "{read:?}");
        // The two declarations, `initial` and `id`, each once.
        assert_eq!(NORMALISED_VALUES.with(std::cell::Cell::get), 4);
    }

    #[test]
    fn reading_the_chart_alone_builds_no_span_table() {
        use super::parse_xml;
        use crate::parse::sanitize::{InputLimits, parse_untrusted};
        use crate::parse::span::CURSOR_BYTES;

        let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" initial="a">
            <state id="a"><onentry><log label="in"/></onentry><transition event="e" target="b"/></state>
            <final id="b"/>
        </scxml>"#;
        CURSOR_BYTES.with(|count| count.set(0));
        assert!(parse_xml(xml).is_ok());
        assert!(parse_untrusted(xml, &InputLimits::default()).is_ok());
        assert_eq!(CURSOR_BYTES.with(std::cell::Cell::get), 0);
    }

    #[test]
    fn the_span_table_is_built_in_linear_steps() {
        use super::{XmlOptions, parse_xml_with};
        use crate::parse::span::CURSOR_BYTES;

        let chart = |states: usize| {
            let mut xml = String::from(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml">"#);
            for i in 0..states {
                xml.push_str(&format!(
                    "<state id=\"s{i}\">\n<onentry><log label=\"l\"/></onentry>\n<transition event=\"e\" target=\"s0\"/></state>\n"
                ));
            }
            xml.push_str("</scxml>");
            xml
        };
        for states in [1_000, 8_000] {
            let xml = chart(states);
            CURSOR_BYTES.with(|count| count.set(0));
            let parsed = parse_xml_with(&xml, &XmlOptions::default()).expect("the chart reads");
            let passed = CURSOR_BYTES.with(std::cell::Cell::get);
            assert!(
                passed <= xml.len() as u64,
                "{passed} cursor steps for {} bytes",
                xml.len()
            );
            assert_eq!(parsed.chart.states.len(), states);
        }
    }

    /// The stack of the threads that show a descent keeps no call depth.
    const SMALL_STACK: usize = 256 * 1024;

    /// Run `read` on a thread of [`SMALL_STACK`] bytes.
    fn on_a_small_stack<T: Send + 'static>(read: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(read)
            .expect("a thread")
            .join()
            .expect("the reader returns on a 256 KiB stack")
    }

    #[test]
    fn the_state_descent_keeps_no_call_depth() {
        use super::{ParseBounds, parse_xml_bounded};

        const LEVELS: usize = 10_000;
        let mut xml = String::from(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml">"#);
        for depth in 0..LEVELS {
            xml.push_str(&format!(r#"<state id="s{depth}">"#));
        }
        xml.push_str(&"</state>".repeat(LEVELS));
        xml.push_str("</scxml>");
        let read = on_a_small_stack(move || {
            parse_xml_bounded(&xml, &ParseBounds::trusted(LEVELS)).map(|chart| chart.states.len())
        });
        assert_eq!(read, Ok(1));
    }

    #[test]
    fn the_action_descent_keeps_no_call_depth() {
        use super::{MAX_ACTION_DEPTH, ParseBounds, parse_xml_bounded};

        /// A state whose entry holds `ifs` nested `<if>`s around a raise,
        /// which stands at action depth `ifs`.
        fn nested_ifs(ifs: usize) -> String {
            format!(
                r#"<scxml xmlns="http://www.w3.org/2005/07/scxml"><state id="s"><onentry>{}<raise event="x"/>{}</onentry></state></scxml>"#,
                r#"<if cond="c">"#.repeat(ifs),
                "</if>".repeat(ifs)
            )
        }

        const LEVELS: usize = 10_000;
        let deep = nested_ifs(LEVELS);
        let read = on_a_small_stack(move || {
            let bounds = ParseBounds {
                max_action_depth: LEVELS,
                ..ParseBounds::trusted(crate::DEFAULT_MAX_DEPTH)
            };
            parse_xml_bounded(&deep, &bounds).map(|chart| chart.states[0].on_entry.len())
        });
        assert_eq!(read, Ok(1));

        let bounds = ParseBounds::trusted(crate::DEFAULT_MAX_DEPTH);
        assert!(parse_xml_bounded(&nested_ifs(MAX_ACTION_DEPTH), &bounds).is_ok());
        assert_eq!(
            parse_xml_bounded(&nested_ifs(MAX_ACTION_DEPTH + 1), &bounds),
            Err(ScxmlError::LimitExceeded {
                what: crate::error::Limit::ActionNesting,
                limit: MAX_ACTION_DEPTH,
                actual: MAX_ACTION_DEPTH + 1,
            })
        );
    }

    use super::*;

    #[test]
    fn parse_simple_scxml() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="draft">
                <state id="draft">
                    <transition event="submit" target="review"/>
                </state>
                <state id="review">
                    <transition event="approve" target="approved"/>
                    <transition event="reject" target="draft"/>
                </state>
                <final id="approved"/>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        assert_eq!(chart.initial, ["draft"]);
        assert_eq!(chart.states.len(), 3);
        assert_eq!(chart.states[0].id.as_str(), "draft");
        assert_eq!(chart.states[0].transitions.len(), 1);
        assert_eq!(chart.states[1].transitions.len(), 2);
        assert_eq!(chart.states[2].kind, StateKind::Final);
    }

    #[test]
    fn parse_with_guards() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="pending">
                <state id="pending">
                    <transition event="advance" target="approved" cond="quant_approved"/>
                    <transition event="advance" target="rejected" cond="quant_rejected"/>
                </state>
                <final id="approved"/>
                <final id="rejected"/>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        let pending = &chart.states[0];
        assert_eq!(
            pending.transitions[0].guard.as_deref(),
            Some("quant_approved")
        );
        assert_eq!(
            pending.transitions[1].guard.as_deref(),
            Some("quant_rejected")
        );
    }

    #[test]
    fn parse_parallel_state() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="active">
                <parallel id="active">
                    <state id="region1" initial="r1_idle">
                        <state id="r1_idle"/>
                    </state>
                    <state id="region2" initial="r2_idle">
                        <state id="r2_idle"/>
                    </state>
                </parallel>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        assert_eq!(chart.states[0].kind, StateKind::Parallel);
        assert_eq!(chart.states[0].children.len(), 2);
    }

    #[test]
    fn parse_history_state() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="main">
                <state id="main" initial="a">
                    <history id="hist" type="deep">
                        <transition target="a"/>
                    </history>
                    <state id="a">
                        <transition event="next" target="b"/>
                    </state>
                    <state id="b"/>
                </state>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        let main = &chart.states[0];
        let hist = &main.children[0];
        assert_eq!(hist.kind, StateKind::History(HistoryKind::Deep));
        assert_eq!(hist.transitions.len(), 1);
    }

    #[test]
    fn parse_actions() {
        let xml = r##"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
                <state id="s1">
                    <onentry>
                        <raise event="entered"/>
                        <log label="info" expr="entering s1"/>
                    </onentry>
                    <transition event="go" target="s2">
                        <send event="notify" target="#_parent"/>
                    </transition>
                </state>
                <state id="s2"/>
            </scxml>
        "##;

        let chart = parse_xml(xml).unwrap();
        let s1 = &chart.states[0];
        assert_eq!(s1.on_entry.len(), 2);
        assert!(matches!(s1.on_entry[0].kind, ActionKind::Raise { .. }));
        assert!(matches!(s1.on_entry[1].kind, ActionKind::Log { .. }));
        assert_eq!(s1.transitions[0].actions.len(), 1);
        assert!(matches!(
            s1.transitions[0].actions[0].kind,
            ActionKind::Send { .. }
        ));
    }

    #[test]
    fn parse_script_as_descriptor() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
                <state id="s1">
                    <onentry>
                        <script>console.log("hello")</script>
                    </onentry>
                </state>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        let s1 = &chart.states[0];
        assert_eq!(s1.on_entry.len(), 1);
        assert!(
            matches!(&s1.on_entry[0].kind, ActionKind::Script { content } if content == "console.log(\"hello\")")
        );
    }

    #[test]
    fn parse_if_block() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
                <state id="s1">
                    <onentry>
                        <if cond="x > 0">
                            <log label="positive"/>
                        <elseif cond="x == 0"/>
                            <log label="zero"/>
                        <else/>
                            <log label="negative"/>
                        </if>
                    </onentry>
                </state>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        let s1 = &chart.states[0];
        assert_eq!(s1.on_entry.len(), 1);
        if let ActionKind::If {
            cond,
            actions,
            else_ifs,
            else_actions,
        } = &s1.on_entry[0].kind
        {
            assert_eq!(cond, "x > 0");
            assert_eq!(actions.len(), 1);
            assert_eq!(else_ifs.len(), 1);
            assert_eq!(else_ifs[0].cond, "x == 0");
            assert_eq!(else_ifs[0].actions.len(), 1);
            assert_eq!(else_actions.as_ref().map(Vec::len), Some(1));
        } else {
            panic!("expected If action");
        }
    }

    #[test]
    fn parse_foreach_block() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
                <state id="s1">
                    <onentry>
                        <foreach array="items" item="x" index="i">
                            <log label="item"/>
                        </foreach>
                    </onentry>
                </state>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        let s1 = &chart.states[0];
        assert_eq!(s1.on_entry.len(), 1);
        if let ActionKind::Foreach {
            array,
            item,
            index,
            actions,
        } = &s1.on_entry[0].kind
        {
            assert_eq!(array.as_str(), "items");
            assert_eq!(item.as_str(), "x");
            assert_eq!(index.as_deref(), Some("i"));
            assert_eq!(actions.len(), 1);
        } else {
            panic!("expected Foreach action");
        }
    }

    #[test]
    fn parse_cancel_element() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
                <state id="s1">
                    <onentry>
                        <cancel sendid="timer1"/>
                    </onentry>
                </state>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        let s1 = &chart.states[0];
        assert_eq!(s1.on_entry.len(), 1);
        assert!(
            matches!(&s1.on_entry[0].kind, ActionKind::Cancel { sendid: ValueOrExpr::Value(sendid) } if sendid == "timer1")
        );
    }

    #[test]
    fn parse_invoke_element() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
                <state id="s1">
                    <invoke type="scxml" src="child.scxml" id="child1"/>
                </state>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        let s1 = &chart.states[0];
        assert!(s1.on_entry.is_empty());
        assert_eq!(
            s1.invokes,
            [Invoke {
                id: Some(ValueOrExpr::Value("child1".into())),
                invoke_type: Some(ValueOrExpr::Value("scxml".into())),
                source: Some(InvokeSource::Src(ValueOrExpr::Value("child.scxml".into()))),
                ..Invoke::default()
            }]
        );
    }

    #[test]
    fn parse_datamodel() {
        let xml = r#"
            <scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="s1">
                <datamodel>
                    <data id="counter" expr="0"/>
                    <data id="name"/>
                </datamodel>
                <state id="s1"/>
            </scxml>
        "#;

        let chart = parse_xml(xml).unwrap();
        assert_eq!(chart.datamodel.items.len(), 2);
        assert_eq!(chart.datamodel.items[0].id.as_str(), "counter");
        assert_eq!(
            chart.datamodel.items[0].value,
            Some(DataValue::Expr("0".into()))
        );
        assert!(chart.datamodel.items[1].value.is_none());
    }
}
