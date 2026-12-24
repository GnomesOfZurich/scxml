use compact_str::CompactString;
use quick_xml::Reader;
use quick_xml::XmlVersion;
use quick_xml::errors::IllFormedError;
use quick_xml::escape::resolve_xml_entity;
use quick_xml::events::{BytesRef, BytesStart, Event};

use crate::error::{Result, ScxmlError};
use crate::model::*;

use crate::model::action::MAX_ACTION_DEPTH;
use crate::model::statechart::Extension;
use crate::model::{is_xml_space, xml_tokens};

use std::borrow::Cow;
use std::cell::{Cell, OnceCell, RefCell};
use std::collections::hash_map::Entry;
use std::ops::Range;

use quick_xml::events::attributes::{AttrError, Attribute};
use quick_xml::name::{
    Namespace, NamespaceError, NamespaceResolver, PrefixDeclaration, ResolveResult,
};

use crate::error::{Bounded, Field, IdKind, Limit, TextFault, Warning, bounded};
use crate::parse::sanitize::{InputLimits, MAX_IDENTIFIER_BYTES, check_state_id};
#[cfg(test)]
pub(crate) use crate::parse::span::ELEMENTS_READ;
pub(crate) use crate::parse::span::Place;
pub use crate::parse::span::{IdReference, Located, Position, Span, SpanTable};
use crate::parse::span::{ReadAttribute, SpanBuilder, StateSpans, offset_in, raw_words};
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
/// `cond`, a `<foreach>` without `array` or `item` and a `<cancel>` with
/// neither `sendid` nor `sendidexpr` ([`ScxmlError::MissingAttribute`]), an
/// `<elseif>` or `<else>` after the `<else>` of its `<if>`
/// ([`ScxmlError::UnexpectedElement`]), a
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
    match read(xml, &ParseBounds::from_options(options), false) {
        Ok((chart, _, _)) => Ok(chart),
        Err(refusal) => Err(refusal.error),
    }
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
/// element and attribute names and state ids over 256 bytes, any extension
/// element it does not read where it stands, and an extension attribute
/// where the model has no place for it, as [`parse_xml`] describes. The
/// DOCTYPE rule is [`XmlOptions::doctype`].
pub fn parse_xml_with(xml: &str, options: &XmlOptions) -> Result<ParsedXml> {
    parse_with_spans(xml, options).map_err(|refusal| refusal.error)
}

/// [`parse_xml_with`], whose refusal comes with the range of the source it
/// is about: the attribute value, or the word of it, that breaks a rule, the
/// name of an attribute that has no place, the start tag of an element, or
/// the markup that is not well-formed. The range is empty at the end of a
/// document that ends too early. The refusal is boxed for its size.
///
/// ```
/// use scxml::{ScxmlError, XmlOptions, parse_xml_located};
///
/// let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml">
///   <state id="a" colour="red"/>
/// </scxml>"#;
/// let refusal = parse_xml_located(xml, &XmlOptions::default()).unwrap_err();
/// assert!(matches!(refusal.item, ScxmlError::UnexpectedAttribute { .. }));
/// assert_eq!(&xml[refusal.span.range()], "colour");
/// assert_eq!((refusal.span.line, refusal.span.column), (2, 17));
/// ```
pub fn parse_xml_located(
    xml: &str,
    options: &XmlOptions,
) -> std::result::Result<ParsedXml, Box<Located<ScxmlError>>> {
    parse_with_spans(xml, options).map_err(|refusal| {
        Box::new(Located {
            span: Span::of(xml, refusal.at),
            item: refusal.error,
        })
    })
}

fn parse_with_spans(xml: &str, options: &XmlOptions) -> Read<ParsedXml> {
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
    /// The untrusted path: refuse names and state ids over 256 bytes, and
    /// any extension attribute or element the parser neither reads nor
    /// keeps there.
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

/// A refusal of the reader with the byte range of the source it is about.
#[derive(Debug)]
struct Refusal {
    error: ScxmlError,
    at: Range<usize>,
}

/// What reading a part of the document gives. The refusal is boxed: it is
/// larger than the values the reader hands on.
type Read<T> = std::result::Result<T, Box<Refusal>>;

fn refusal(error: ScxmlError, at: Range<usize>) -> Box<Refusal> {
    Box::new(Refusal { error, at })
}

/// A byte offset of the tokenizer as an index of the source.
fn index(offset: u64) -> usize {
    usize::try_from(offset).unwrap_or(usize::MAX)
}

/// Parse with the given bounds: the input size first, then the state depth
/// and the state, transition and action counts while elements are read.
#[cfg(test)]
pub(crate) fn parse_xml_bounded(xml: &str, bounds: &ParseBounds) -> Result<Statechart> {
    match read(xml, bounds, false) {
        Ok((chart, _, _)) => Ok(chart),
        Err(refusal) => Err(refusal.error),
    }
}

/// The chart, the reader's warnings and the span table, read with the
/// given bounds; the table is empty unless `keep_spans`.
fn read(
    xml: &str,
    bounds: &ParseBounds,
    keep_spans: bool,
) -> Read<(Statechart, Vec<Warning>, SpanTable)> {
    let mut parser = Parser::new(xml, bounds, keep_spans, None);
    parser.check_input()?;
    parser.read()
}

/// What [`read_on`] gives for a document.
pub(crate) struct Recovered {
    /// The chart read past the refusals, `None` when a limit or a document
    /// element that is not `<scxml>` ended the reading.
    pub(crate) parsed: Option<ParsedXml>,
    /// The refusals, in the order the reader met them; the one
    /// [`parse_xml_located`] returns is among them.
    pub(crate) refusals: Vec<Located<ScxmlError>>,
    /// What the reader left out of the chart.
    pub(crate) lost: Lost,
}

/// Reads as [`parse_xml_located`] does and does not stop at a refusal: it
/// records it, leaves out the part refused or reads it with a default, and
/// goes on. Only a limit, a document element that is not `<scxml>` and the
/// [`MAX_REFUSALS`]-th refusal end the reading.
///
/// - An element left open ends where an element starts that its parent
///   takes and it does not: a `<transition>` inside a `<transition>`.
/// - An end tag ends the nearest open element of its name, and the ones
///   open inside it; one that names no open element is left out.
/// - A tag without its `>` ends before the next `<`.
pub(crate) fn read_on(xml: &str, options: &XmlOptions) -> Recovered {
    let bounds = ParseBounds::from_options(options);
    let mut parser = Parser::new(xml, &bounds, true, Some(Recovery::default()));
    let read = parser.check_input().and_then(|()| parser.read());
    let recovery = parser.recovery.take().unwrap_or_default();
    let mut refusals = recovery.refusals.into_inner();
    let parsed = match read {
        Ok((chart, warnings, spans)) => Some(ParsedXml {
            chart,
            warnings,
            spans,
        }),
        Err(last) => {
            refusals.push(*last);
            None
        }
    };
    Recovered {
        parsed,
        refusals: located(xml, refusals),
        lost: recovery.lost.into_inner(),
    }
}

/// Each of `refusals` with the lines and columns of its range, which are
/// counted from one to the next in the order they stand in the source.
fn located(source: &str, refusals: Vec<Refusal>) -> Vec<Located<ScxmlError>> {
    let mut order: Vec<_> = refusals.into_iter().enumerate().collect();
    order.sort_by_key(|(_, refusal)| refusal.at.start);
    let mut start = Position::START;
    let mut placed: Vec<_> = order
        .into_iter()
        .map(|(met, Refusal { error: item, at })| {
            let between = |from: usize, to: usize| source.as_bytes().get(from..to);
            start = start.after(between(start.offset, at.start).unwrap_or_default());
            let end = start.after(between(at.start, at.end).unwrap_or_default());
            let span = Span::between(start, end);
            (met, Located { item, span })
        })
        .collect();
    placed.sort_by_key(|(met, _)| *met);
    placed.into_iter().map(|(_, located)| located).collect()
}

/// The most refusals [`read_on`] records.
const MAX_REFUSALS: usize = 1000;

/// What the reader left out of the chart when it read past a refusal.
#[derive(Debug, Default)]
pub(crate) struct Lost {
    /// Whether it left out an element of the vocabulary or an attribute of
    /// one, so that a rule about what the chart lacks has no ground.
    pub(crate) parts: bool,
    /// The ids of the states among them.
    pub(crate) ids: std::collections::HashSet<String>,
    /// Whether one of them has an id the reader could not read.
    pub(crate) unknown_id: bool,
}

/// The state of a reader that goes on after a refusal.
struct Recovery<'a> {
    refusals: RefCell<Vec<Refusal>>,
    /// How many refusals the reader met, those left out among them.
    met: Cell<usize>,
    /// The place the last text of a refusal named, from which the next one
    /// counts its line and column.
    last: Cell<Position>,
    /// The start of the markup it was in, for a refusal of that markup that
    /// stands before the last one.
    event: Cell<Position>,
    lost: RefCell<Lost>,
    /// Whether refusals of markup are left out: those of a tag cut short,
    /// which one refusal names already.
    muted: Cell<bool>,
    /// Whether the reader skips an element it left out.
    leaving_out: Cell<bool>,
    /// An element read, to be handed out again to the element it belongs to.
    pushed: Option<Elem<'a>>,
    /// The ends still to be handed out for the end tag read last.
    ends: usize,
    /// The names of elements without content whose tag was cut short, whose
    /// end tags may follow.
    cut: Vec<&'a str>,
}

impl Default for Recovery<'_> {
    fn default() -> Self {
        Self {
            refusals: RefCell::default(),
            met: Cell::new(0),
            last: Cell::new(Position::START),
            event: Cell::new(Position::START),
            lost: RefCell::default(),
            muted: Cell::new(false),
            leaving_out: Cell::new(false),
            pushed: None,
            ends: 0,
            cut: Vec::new(),
        }
    }
}

/// An open element.
struct Open<'a> {
    /// Its name as written.
    name: &'a str,
    /// Its number in the span table, `None` for one that is not recorded.
    index: Option<usize>,
    /// Whether the reader ended it before its end tag.
    ended: bool,
    /// Whether its start tag was cut short.
    cut: bool,
}

impl<'a> Parser<'a> {
    fn new(
        xml: &'a str,
        bounds: &'a ParseBounds,
        keep_spans: bool,
        recovery: Option<Recovery<'a>>,
    ) -> Self {
        let (reader, base) = tokenizer(xml, 0, recovery.is_some());
        Self {
            reader,
            base,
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
            places: Vec::new(),
            open: Vec::new(),
            recovery,
            spare_state: None,
            spare_list: None,
            unnamed: 0,
        }
    }

    /// Refuse an input over its bound, and a character XML does not allow.
    fn check_input(&self) -> Read<()> {
        let xml = self.text;
        if let Some(limit) = self
            .bounds
            .max_input_bytes
            .filter(|limit| xml.len() > *limit)
        {
            let error = ScxmlError::LimitExceeded {
                what: Limit::InputBytes,
                limit,
                actual: xml.len(),
            };
            return Err(refusal(error, 0..xml.len()));
        }
        // XML 1.0, section 2.2, production [2] Char: a document holds no other
        // character, raw or (section 4.1, WFC Legal Character) as a reference.
        // The references are checked where they are resolved.
        for (at, ch) in xml.char_indices().filter(|(_, c)| !is_xml_char(*c)) {
            let (line, column) = self.line_col(at);
            let error = ScxmlError::Xml(format!(
                "the character {}, which XML 1.0 does not allow, at line {line}, column {column}",
                char_name(ch)
            ));
            self.refuse(refusal(error, at..at + ch.len_utf8()))?;
        }
        Ok(())
    }

    /// The chart, the warnings and the span table.
    fn read(&mut self) -> Read<(Statechart, Vec<Warning>, SpanTable)> {
        let mut chart = self.document()?;
        if self.unnamed > 0 {
            let ids = generated_ids(&chart, self.unnamed);
            for (index, id) in name_unnamed(&mut chart, ids) {
                if let Some(spans) = &mut self.spans {
                    spans.name(index, &id);
                }
            }
        }
        let spans = self.spans.take().map(SpanBuilder::finish);
        let warnings = std::mem::take(&mut self.warnings);
        Ok((chart, warnings, spans.unwrap_or_default()))
    }
}

/// The tokenizer of the source from byte `at` on, and the offset it counts
/// its own from: it drops a byte order mark there without counting it. For a
/// reader that goes on after a refusal it leaves the names of end tags to
/// the reader.
fn tokenizer(source: &str, at: usize, recovering: bool) -> (Reader<&[u8]>, usize) {
    const MARK: char = '\u{feff}';
    let text = source.get(at..).unwrap_or_default();
    let base = if text.starts_with(MARK) {
        at + MARK.len_utf8()
    } else {
        at
    };
    let mut reader = Reader::from_str(text);
    // XML 1.0, production [15] Comment: no `--` inside a comment, nor a `-`
    // before its closing `-->`, which the tokenizer checks when asked.
    reader.config_mut().check_comments = true;
    if recovering {
        reader.config_mut().check_end_names = false;
        reader.config_mut().allow_unmatched_ends = true;
    }
    (reader, base)
}

/// Those of `ids`, the tokens of an `initial` or a `target` in the field
/// `context`, that are not NCNames: the position of each in the list and its
/// refusal. The refusal is [`ScxmlError::UnsafeIdentifier`] and names the
/// first character that breaks the rule, the state that holds the token and
/// the transition's position among the state's transitions.
fn not_ncnames_among(
    ids: &[CompactString],
    context: Field,
    state: Option<&str>,
    transition: Option<usize>,
) -> impl Iterator<Item = (usize, ScxmlError)> {
    ids.iter().enumerate().filter_map(move |(at, id)| {
        let c = first_non_ncname_char(id)?;
        let error = ScxmlError::UnsafeIdentifier {
            context,
            state: state.map(str::to_string),
            transition,
            id: id.to_string(),
            fault: TextFault::Character(c),
        };
        Some((at, error))
    })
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

/// The name of an element the reader reads as the span table keeps it, the
/// empty text for any other.
fn tag_name(tag: Tag) -> &'static str {
    match tag {
        Tag::Scxml => "scxml",
        Tag::State => "state",
        Tag::Parallel => "parallel",
        Tag::Final => "final",
        Tag::History => "history",
        Tag::Transition => "transition",
        Tag::Initial => "initial",
        Tag::OnEntry => "onentry",
        Tag::OnExit => "onexit",
        Tag::Datamodel => "datamodel",
        Tag::Data => "data",
        Tag::Invoke => "invoke",
        Tag::Raise => "raise",
        Tag::Send => "send",
        Tag::Assign => "assign",
        Tag::Log => "log",
        Tag::Cancel => "cancel",
        Tag::If => "if",
        Tag::ElseIf => "elseif",
        Tag::Else => "else",
        Tag::Foreach => "foreach",
        Tag::Script => "script",
        Tag::Content => "content",
        Tag::Param => "param",
        Tag::DoneData => "donedata",
        Tag::Finalize => "finalize",
        Tag::ExtAction => "gnomes:action",
        Tag::ExtParam => "gnomes:param",
        Tag::Other => "",
    }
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

/// Where an attribute of a tag stands in the source, as byte ranges.
struct AttrPlace {
    name: Range<usize>,
    /// Its value, the quotes left out.
    value: Range<usize>,
    /// Whether the reader keeps the attribute; else it warned about it.
    kept: bool,
}

/// A start tag (or an empty-element tag) with its resolved name and attributes.
struct Elem<'a> {
    start: BytesStart<'a>,
    ns: Ns,
    tag: Tag,
    attrs: Vec<Attr>,
    empty: bool,
    /// The byte range of the tag, from its `<` past its `>`.
    at: Range<usize>,
    /// Its number in the span table, if one is built.
    index: Option<usize>,
    /// How many warnings for its skipped attributes the reader kept, the
    /// last it kept; taken back when the element itself is skipped.
    warned: usize,
    /// Whether the reader went on past a fault of the tag's syntax, so an
    /// attribute may be written and not read.
    broken: bool,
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
    /// The elements of the transitions in the span table, in document order.
    transition_spans: Vec<usize>,
    /// Those of the actions of each list, in pre-order; those of the
    /// transitions' lists one after another in the order of the
    /// transitions, and those of the invocations' finalize lists in the
    /// order of the invocations.
    on_entry_spans: Vec<usize>,
    initial_spans: Vec<usize>,
    on_exit_spans: Vec<usize>,
    transition_action_spans: Vec<usize>,
    finalize_spans: Vec<usize>,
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

/// Whether an open element of `frame` ends before `child`, for a reader that
/// goes on after a refusal: `child` is a part of a state, or of what holds
/// the frame, and the frame does not take it.
fn ends_frame(frame: &Frame, child: &Elem<'_>) -> bool {
    let part = matches!(
        child.tag,
        Tag::State
            | Tag::Parallel
            | Tag::Final
            | Tag::History
            | Tag::Transition
            | Tag::OnEntry
            | Tag::OnExit
            | Tag::Initial
            | Tag::Datamodel
            | Tag::Invoke
            | Tag::DoneData
    );
    match frame {
        Frame::Chart { .. } | Frame::State(_) => false,
        Frame::History(_) => part && child.tag != Tag::Transition,
        Frame::Initial(initial) => {
            part && (child.tag != Tag::Transition || initial.targets.is_some())
        }
        Frame::Invoke(_) => part,
        Frame::Actions(list) => {
            part || (matches!(child.tag, Tag::ElseIf | Tag::Else)
                && matches!(list.owner, ListOwner::Foreach { .. }))
        }
    }
}

impl Frame {
    /// The element's name as a refusal of its child names it.
    fn holder(&self) -> &str {
        match self {
            Frame::Actions(list) => &list.qname,
            frame => frame.name(),
        }
    }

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
    /// The byte range of its start tag, and that of its `<initial>`.
    at: Range<usize>,
    initial_at: Range<usize>,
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
    spans: Vec<usize>,
    /// The byte range of its start tag.
    at: Range<usize>,
}

/// An open `<invoke>`: the invocation read so far.
struct InvokeFrame {
    invoke: Invoke,
    /// The element's name as written.
    qname: CompactString,
    /// Whether its `<finalize>` has been read.
    finalized: bool,
    /// The elements of its finalize actions in the span table, in pre-order.
    finalize_spans: Vec<usize>,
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
    /// The elements of the actions in `list` and of every action they hold
    /// in the span table, in pre-order.
    spans: Vec<usize>,
    /// That of the `<if>` or `<foreach>` that holds the list.
    span: Option<usize>,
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
    /// The byte offset `reader` counts its own from: that of its text, past
    /// a byte order mark. The text is the source, unless the reader went on
    /// past markup the tokenizer refuses.
    base: usize,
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
    /// The attributes of the last tag, for the span table: empty when none
    /// is built.
    places: Vec<AttrPlace>,
    /// The open elements, when a span table is built.
    open: Vec<Open<'a>>,
    /// What a reader that goes on after a refusal keeps; `None` for one that
    /// stops at the first.
    recovery: Option<Recovery<'a>>,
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
    /// Whether the attributes after the fault are read too, each that has a
    /// fault of its own left out.
    past_fault: bool,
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
    AttrScan {
        read,
        fault: None,
        past_fault: false,
    }
}

/// [`scan_attributes`] by the tokenizer's checked reader.
fn checked_scan(start: &BytesStart<'_>) -> AttrScan {
    let mut read = 0;
    for attr in start.attributes() {
        if let Err(fault) = attr {
            return AttrScan {
                read,
                fault: Some(fault),
                past_fault: false,
            };
        }
        read += 1;
    }
    AttrScan {
        read,
        fault: None,
        past_fault: false,
    }
}

/// The attributes of a tag before the first fault `scan` found, read
/// without the tokenizer's check for a repeated name, which `scan` made; or
/// every attribute without a fault.
fn scanned<'s>(start: &'s BytesStart<'_>, scan: &AttrScan) -> impl Iterator<Item = Attribute<'s>> {
    let past = scan.past_fault.then(|| read_past_faults(start).flatten());
    let mut attributes = start.attributes();
    attributes.with_checks(false);
    let read = if scan.past_fault { 0 } else { scan.read };
    past.into_iter()
        .flatten()
        .chain(attributes.take(read).flatten())
}

/// Every attribute of a tag, and in the place of each that is at fault what
/// the tokenizer's checked reader says of it. That reader goes on inside the
/// value of a name the tag repeats; this one goes on after it.
fn read_past_faults<'s>(
    start: &'s BytesStart<'_>,
) -> impl Iterator<Item = std::result::Result<Attribute<'s>, AttrError>> {
    let mut attributes = start.attributes();
    attributes.with_checks(false);
    let mut names = std::collections::HashMap::new();
    attributes.map(move |attr| {
        let attr = attr?;
        let name = attr.key.into_inner();
        let at = offset_in(start, name);
        match names.entry(name) {
            Entry::Occupied(first) => Err(AttrError::Duplicated(at, *first.get())),
            Entry::Vacant(first) => {
                first.insert(at);
                Ok(attr)
            }
        }
    })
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

/// The byte range of the attribute that starts at `at`, up to its closing
/// quote; up to the next white space or the end of the tag, and one
/// character at least, when it is not written as one.
fn attribute_extent(text: &str, at: usize) -> Range<usize> {
    let rest = text.get(at..).unwrap_or_default();
    let tag = rest.get(..rest.find('>').unwrap_or(rest.len()));
    let quoted = || {
        let eq = rest.find('=')?;
        let named = rest.get(..eq)?.trim_end_matches(is_xml_space);
        if named.contains(|c| is_xml_space(c) || c == '>') {
            return None;
        }
        let value = rest.get(eq + 1..)?.trim_start_matches(is_xml_space);
        let quote = value.chars().next().filter(|c| matches!(c, '"' | '\''))?;
        let close = value.get(1..)?.find(quote)?;
        Some(rest.len() - value.len() + close + 2)
    };
    let length = quoted().unwrap_or_else(|| {
        let word = tag.unwrap_or_default().find(is_xml_space);
        let first = rest.chars().next().map_or(0, char::len_utf8);
        word.or(tag.map(str::len)).unwrap_or(0).max(first)
    });
    at..at + length
}

/// The end of the tag that starts at `at` when it is cut short: when a `<`
/// stands before its `>`, outside a quoted value or at the start of a line
/// inside one, or when the document ends first. That is the end of what is
/// written before that `<`, or before the end of the first line. `None` for
/// a tag that has its `>` and for anything but a tag.
fn cut_tag(text: &str, at: usize) -> Option<usize> {
    let body = text.get(at..)?.strip_prefix('<')?;
    if body.starts_with(['!', '?']) {
        return None;
    }
    let mut quote = None;
    let mut line_start = false;
    let end = body.char_indices().find_map(|(i, c)| {
        let found = match (c, quote) {
            ('<', None) => Some(Some(i)),
            ('<', Some(_)) if line_start => Some(Some(i)),
            ('>', None) => Some(None),
            ('"' | '\'', None) => {
                quote = Some(c);
                None
            }
            (c, Some(open)) if c == open => {
                quote = None;
                None
            }
            _ => None,
        };
        line_start = c == '\n' || (line_start && is_xml_space(c));
        found
    });
    let end = match end {
        Some(end) => end?,
        None => body.find('\n').unwrap_or(body.len()),
    };
    let written = body.get(..end)?.trim_end_matches(is_xml_space);
    Some(at + 1 + written.len())
}

/// Whether an element whose start tag is cut short is taken to have
/// content: one that is written with a start and an end tag as a rule.
fn holds_content(tag: Tag) -> bool {
    matches!(
        tag,
        Tag::Scxml
            | Tag::State
            | Tag::Parallel
            | Tag::Initial
            | Tag::OnEntry
            | Tag::OnExit
            | Tag::Datamodel
            | Tag::If
            | Tag::Foreach
            | Tag::DoneData
            | Tag::Finalize
    )
}

/// The byte range of the markup that starts at `at`: up to its `>` when that
/// is on the same line, else to the end of the line.
fn markup_extent(text: &str, at: usize) -> Range<usize> {
    let rest = text.get(at..).unwrap_or_default();
    let line = rest.split('\n').next().unwrap_or_default();
    let line = line.trim_end_matches(is_xml_space);
    at..at + line.find('>').map_or(line.len(), |close| close + 1)
}

/// Line and column (both from 1, the column in characters) of a byte offset.
fn line_col(src: &[u8], pos: u64) -> (usize, usize) {
    let end = usize::try_from(pos).unwrap_or(usize::MAX).min(src.len());
    let before = src.get(..end).unwrap_or(src);
    let place = Position::START.after(before);
    (place.line, place.column)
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

fn opens_state(tag: Tag) -> bool {
    matches!(tag, Tag::State | Tag::Parallel | Tag::Final | Tag::History)
}

/// The id of the state a start tag opens, as the reader reads it, `None`
/// for a tag that opens no state or carries no id. An id with a reference
/// that does not resolve is given as written.
fn own_state_id(start: &BytesStart<'_>, tag: Tag) -> Option<String> {
    if !opens_state(tag) {
        return None;
    }
    note_own_id();
    start
        .attributes()
        .flatten()
        .find(|attr| attr.key.as_ref() == "id")
        .map(|attr| {
            let read = attr.normalized_value_with(XmlVersion::Implicit1_0, 1, resolve_xml_entity);
            let value = read.unwrap_or_else(|_| attr.value.clone());
            value.trim_matches(is_xml_space).to_string()
        })
}

/// `LimitExceeded` for a count that has just passed its bound: the count is
/// `limit + 1`, since every step adds one and is checked.
fn over_count(what: Limit, count: usize, limit: Option<usize>, at: &Range<usize>) -> Read<()> {
    match limit {
        Some(limit) if count > limit => {
            let error = ScxmlError::LimitExceeded {
                what,
                limit,
                actual: count,
            };
            Err(refusal(error, at.clone()))
        }
        _ => Ok(()),
    }
}

/// Counts the tags read again for a state's id in unit tests; nothing
/// outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_own_id() {}

/// Counts the tags read again for the place of an attribute in unit tests;
/// nothing outside them.
#[cfg(not(test))]
#[inline(always)]
fn note_read_again() {}

#[cfg(test)]
thread_local! {
    static TAGS_READ_AGAIN: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_read_again() {
    TAGS_READ_AGAIN.with(|count| count.set(count.get() + 1));
}

#[cfg(test)]
thread_local! {
    static OWN_IDS_READ: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn note_own_id() {
    OWN_IDS_READ.with(|count| count.set(count.get() + 1));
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

    /// The byte offset up to which the source is read.
    fn position(&self) -> usize {
        self.base + index(self.reader.buffer_position())
    }

    /// Record a refusal and go on, or hand it back to stop there: a reader
    /// that stops at the first one, a limit, and one refusal too many. A
    /// refusal of the range of an earlier one, or of a part of markup
    /// refused before, is left out.
    fn refuse(&self, refusal: Box<Refusal>) -> Read<()> {
        let Some(recovery) = &self.recovery else {
            return Err(refusal);
        };
        let mut refusals = recovery.refusals.borrow_mut();
        let markup = matches!(refusal.error, ScxmlError::Xml(_));
        let limit = matches!(
            refusal.error,
            ScxmlError::LimitExceeded { .. } | ScxmlError::DepthLimitExceeded { .. }
        );
        recovery.met.set(recovery.met.get() + 1);
        if limit || recovery.met.get() >= MAX_REFUSALS {
            return Err(refusal);
        }
        let known = refusals.iter().any(|earlier| {
            earlier.at == refusal.at
                || (matches!(earlier.error, ScxmlError::Xml(_))
                    && earlier.at.start <= refusal.at.start
                    && refusal.at.end <= earlier.at.end)
        });
        if !known && !(markup && recovery.muted.get()) {
            refusals.push(*refusal);
        }
        Ok(())
    }

    /// Whether something after byte `at` is refused, which may be what an
    /// element whose start tag ends there lacks.
    fn refused_after(&self, at: usize) -> bool {
        self.recovery.as_ref().is_some_and(|recovery| {
            let refusals = recovery.refusals.borrow();
            refusals.iter().any(|refusal| refusal.at.start >= at)
        })
    }

    /// Note that the chart lacks an element of `tag`, whose id is `id`, or a
    /// part of one.
    fn lose(&self, tag: Tag, id: Option<&str>) {
        let Some(recovery) = &self.recovery else {
            return;
        };
        let mut lost = recovery.lost.borrow_mut();
        lost.parts = true;
        if opens_state(tag) {
            match id {
                Some(id) => {
                    lost.ids.insert(id.trim_matches(is_xml_space).to_string());
                }
                None => lost.unknown_id = true,
            }
        }
    }

    /// Note that `text` is not read as markup. A tag in it may open a state
    /// of any id.
    fn pass_over(&self, text: &str) {
        if text.contains('<') {
            self.lose(Tag::State, None);
        }
    }

    /// Note that the value of the attribute `key` is kept as written, since
    /// a reference in it names nothing.
    fn lose_value(&self, key: &str) {
        if !self.raw && !self.skipping {
            let tag = if key == "id" { Tag::State } else { Tag::Other };
            self.lose(tag, None);
        }
    }

    fn lose_all(&self, held: &[(Tag, Option<String>)]) {
        for (tag, id) in held {
            self.lose(*tag, id.as_deref());
        }
    }

    /// Refuse the element `e`, for which the reader has no place, by
    /// `refusal`, and leave it out with its content.
    fn leave_out(&mut self, e: &Elem<'_>, refusal: Box<Refusal>) -> Read<()> {
        self.refuse(refusal)?;
        self.lose(e.tag, e.value("id"));
        if let Some(recovery) = &self.recovery {
            recovery.leaving_out.set(true);
        }
        let finished = self.finish(e);
        if let Some(recovery) = &self.recovery {
            recovery.leaving_out.set(false);
        }
        finished
    }

    /// Whether the content being skipped is that of an element left out.
    fn losing(&self) -> bool {
        self.recovery
            .as_ref()
            .is_some_and(|recovery| recovery.leaving_out.get())
    }

    /// The value of a required attribute, or `default` when a reader that
    /// goes on refused its absence.
    fn required(
        &self,
        value: Option<CompactString>,
        e: &Elem<'_>,
        element: &'static str,
        attribute: &'static str,
        default: &'static str,
    ) -> Read<CompactString> {
        match value {
            Some(value) => Ok(value),
            None => {
                self.refuse_missing(e, element, attribute)?;
                Ok(CompactString::const_new(default))
            }
        }
    }

    /// `MissingAttribute`, unless the tag has a fault that may have hidden
    /// the attribute.
    fn refuse_missing(
        &self,
        e: &Elem<'_>,
        element: &'static str,
        attribute: &'static str,
    ) -> Read<()> {
        if e.broken {
            return Ok(());
        }
        self.refuse(Self::missing(e, element, attribute))
    }

    /// The byte range of the last event.
    fn event(&self) -> Range<usize> {
        index(self.pos)..self.position()
    }

    /// The byte range of the last event without the white space around it.
    fn text_at(&self) -> Range<usize> {
        let event = self.event();
        let text = self.text.get(event.clone()).unwrap_or_default();
        let start = event.end - text.trim_start_matches(is_xml_space).len();
        start..start + text.trim_matches(is_xml_space).len()
    }

    /// The line and column of a byte offset. A reader that goes on after a
    /// refusal counts from the last one asked for, or from the start of the
    /// markup it is in, so that many refusals do not each read the document
    /// from its start.
    fn line_col(&self, at: usize) -> (usize, usize) {
        let Some(recovery) = &self.recovery else {
            return line_col(self.src, at as u64);
        };
        let count = |from: Position, to: usize| {
            from.after(self.src.get(from.offset..to).unwrap_or_default())
        };
        let (mut last, mut event) = (recovery.last.get(), recovery.event.get());
        let start = index(self.pos);
        if event.offset < start {
            let near = if last.offset <= start { last } else { event };
            event = count(near, start);
            recovery.event.set(event);
        }
        if at < last.offset {
            last = if at < event.offset {
                Position::START
            } else {
                event
            };
        }
        let place = count(last, at);
        recovery.last.set(place);
        (place.line, place.column)
    }

    /// A refusal of the markup at `at`, whose text ends with the line and
    /// column where that starts.
    fn err_at(&self, at: Range<usize>, message: impl std::fmt::Display) -> Box<Refusal> {
        let (line, column) = self.line_col(at.start);
        let text = format!("{message} at line {line}, column {column}");
        refusal(ScxmlError::Xml(text), at)
    }

    /// A refusal of the markup of the last event.
    fn err(&self, message: impl std::fmt::Display) -> Box<Refusal> {
        self.err_at(self.event(), message)
    }

    /// A refusal of a part of the last event, whose text ends with the line
    /// and column where the event starts.
    fn err_in(&self, at: Range<usize>, message: impl std::fmt::Display) -> Box<Refusal> {
        let mut refusal = self.err(message);
        refusal.at = at;
        refusal
    }

    /// Where the attribute `local` of the tag at `tag` stands, `ext` for one
    /// in the extension namespace: the ranges of its name and of its value.
    /// The tag is read again, which only a refusal asks for.
    fn attribute_at(
        &self,
        tag: &Range<usize>,
        ext: bool,
        local: &str,
    ) -> Option<(Range<usize>, Range<usize>)> {
        note_read_again();
        let body = self.text.get(tag.start + 1..tag.end)?;
        // A tag cut off by the end of the document has no `>`.
        let body = body.strip_suffix('>').unwrap_or(body);
        let body = body.strip_suffix('/').unwrap_or(body);
        let name = body.find(is_xml_space)?;
        let start = BytesStart::from_content(body, name);
        let mut attributes = start.attributes();
        attributes.with_checks(false);
        attributes.flatten().find_map(|attr| {
            let (space, name) = self.namespaces.resolve_attribute(attr.key);
            let found = match space {
                ResolveResult::Unbound => !ext,
                ResolveResult::Bound(space) => ext && space.0 == EXT_NS,
                ResolveResult::Unknown(_) => false,
            };
            (found && name.into_inner() == local).then(|| self.place(&attr))
        })
    }

    /// The byte ranges of the name and of the value of an attribute, which
    /// the tokenizer borrows from the source.
    fn place(&self, attr: &Attribute<'_>) -> (Range<usize>, Range<usize>) {
        let range = |part: &str| {
            let start = offset_in(self.text, part);
            start..start + part.len()
        };
        (range(attr.key.into_inner()), range(&attr.value))
    }

    /// The range of the value of the unprefixed attribute `local` of the tag
    /// at `tag`: the whole attribute when the value is empty, the tag
    /// without the attribute.
    fn value_at(&self, tag: &Range<usize>, local: &str) -> Range<usize> {
        self.fault_at(tag, false, local)
    }

    fn fault_at(&self, tag: &Range<usize>, ext: bool, local: &str) -> Range<usize> {
        match self.attribute_at(tag, ext, local) {
            Some((name, value)) if value.is_empty() => name.start..value.end + 1,
            Some((_, value)) => value,
            None => tag.clone(),
        }
    }

    /// The range of the first word of the unprefixed attribute `local` of the
    /// tag at `tag`.
    fn word_at(&self, tag: &Range<usize>, local: &str) -> Range<usize> {
        let value = self.value_at(tag, local);
        let raw = self.text.get(value.clone()).unwrap_or_default();
        match raw_words(raw).next() {
            Some(word) => value.start + word.start..value.start + word.end,
            None => value,
        }
    }

    /// Refuses words of the unprefixed attribute `local` of the tag at `tag`:
    /// `faults` holds the position of each in the list, in order, and its
    /// error. The list is read once for all of them.
    fn refuse_words(
        &self,
        tag: &Range<usize>,
        local: &str,
        faults: impl Iterator<Item = (usize, ScxmlError)>,
    ) -> Read<()> {
        let mut faults = faults.peekable();
        if faults.peek().is_none() {
            return Ok(());
        }
        let value = self.value_at(tag, local);
        let raw = self.text.get(value.clone()).unwrap_or_default();
        let mut words = raw_words(raw).enumerate();
        for (at, error) in faults {
            let word = words.find(|(position, _)| *position == at);
            let range = word.map_or_else(
                || value.clone(),
                |(_, word)| value.start + word.start..value.start + word.end,
            );
            self.refuse(refusal(error, range))?;
        }
        Ok(())
    }

    /// The range of the value of the unprefixed attribute `local` of the tag
    /// at `tag` without the white space around it.
    fn trimmed_at(&self, tag: &Range<usize>, local: &str) -> Range<usize> {
        let value = self.value_at(tag, local);
        let raw = self.text.get(value.clone()).unwrap_or_default();
        let mut words = raw_words(raw);
        match words.next() {
            Some(first) => {
                let last = words.last().map_or(first.end, |word| word.end);
                value.start + first.start..value.start + last
            }
            None => value,
        }
    }

    /// The range of the name of the attribute `local` of the tag at `tag`,
    /// `ext` for one in the extension namespace.
    fn name_at(&self, tag: &Range<usize>, ext: bool, local: &str) -> Range<usize> {
        self.attribute_at(tag, ext, local)
            .map_or_else(|| tag.clone(), |(name, _)| name)
    }

    fn namespace_error(&self, error: &NamespaceError) -> Box<Refusal> {
        let limit = |what, limit: usize| {
            let error = ScxmlError::LimitExceeded {
                what,
                limit,
                actual: limit.saturating_add(1),
            };
            refusal(error, self.event())
        };
        match error {
            NamespaceError::TooManyBindings(most) => limit(Limit::NamespaceBindings, *most),
            NamespaceError::TooDeeplyNested(most) => limit(Limit::ElementNesting, *most),
            other => {
                let text = other.to_string();
                self.err(Bounded::with_max(&text, READER_MESSAGE_CHARS))
            }
        }
    }

    fn reader_error(&self, error: &quick_xml::Error) -> Box<Refusal> {
        match error {
            quick_xml::Error::Namespace(error) => self.namespace_error(error),
            other => {
                let text = other.to_string();
                self.err_at(
                    markup_extent(self.text, self.error_start(other)),
                    Bounded::with_max(&text, READER_MESSAGE_CHARS),
                )
            }
        }
    }

    /// The byte offset at which the tokenizer met `error`, never before the
    /// markup being read and never inside a character.
    fn error_start(&self, error: &quick_xml::Error) -> usize {
        let start = index(self.pos);
        // quick-xml counts the place of a `--` in a comment from the last
        // single hyphen before it, so the place is found here.
        if matches!(
            error,
            quick_xml::Error::IllFormed(IllFormedError::DoubleHyphenInComment)
        ) && let Some(comment) = self.text.get(start..)
            && let Some(at) = comment
                .strip_prefix("<!--")
                .and_then(|content| content.find("--"))
        {
            return start + "<!--".len() + at;
        }
        let mut at = (self.base + index(self.reader.error_position()))
            .max(start)
            .min(self.text.len());
        while !self.text.is_char_boundary(at) {
            at -= 1;
        }
        at
    }

    fn eof_in(&self, element: &str) -> Box<Refusal> {
        self.err(format!("unexpected EOF in <{}>", bounded(element)))
    }

    fn misplaced_doctype(&self) -> Box<Refusal> {
        self.err("a DOCTYPE declaration may only precede the document element")
    }

    /// The id of the innermost open state, `None` outside a state.
    fn state_id(&self) -> Option<String> {
        self.state_ids.last().map(ToString::to_string)
    }

    /// `UnexpectedElement` for `e` standing in `parent`.
    fn unexpected_element(&self, e: &Elem<'_>, parent: &str) -> Box<Refusal> {
        let error = ScxmlError::UnexpectedElement {
            element: element_name(e),
            namespace: self.namespace_of(e),
            parent: Some(parent.to_string()),
            state: self.state_id(),
        };
        refusal(error, e.at.clone())
    }

    /// In the untrusted path, refuse an element the parser does not read
    /// where it stands, as a child of `parent`, when it is in the extension
    /// namespace or carries an extension attribute, which would otherwise be
    /// dropped unseen.
    fn refuse_unread_extension(&self, e: &Elem<'_>, parent: &str) -> Read<()> {
        if !self.bounds.untrusted {
            return Ok(());
        }
        if e.ns == Ns::Ext {
            return self.refuse(self.unexpected_element(e, parent));
        }
        if let Some(attr) = e.attrs.iter().find(|a| a.ext) {
            let error = ScxmlError::UnexpectedAttribute {
                element: e.qname().to_string(),
                attribute: format!("{EXT_PREFIX}:{}", attr.local),
                state: self.state_id(),
            };
            self.refuse(refusal(error, self.name_at(&e.at, true, &attr.local)))?;
        }
        Ok(())
    }

    /// `MissingAttribute` for `attribute` of the element `e`, named
    /// `element` in the refusal.
    fn missing(e: &Elem<'_>, element: &'static str, attribute: &'static str) -> Box<Refusal> {
        refusal(
            ScxmlError::MissingAttribute { element, attribute },
            e.at.clone(),
        )
    }

    /// `InvalidAttribute` for the value `value` of the unprefixed
    /// `attribute` of the element `e`, named `element` in the refusal.
    fn invalid(
        &self,
        e: &Elem<'_>,
        element: &'static str,
        attribute: &'static str,
        value: &str,
    ) -> Box<Refusal> {
        let error = ScxmlError::InvalidAttribute {
            element,
            attribute,
            value: value.to_string(),
        };
        refusal(error, self.value_at(&e.at, attribute))
    }

    // ── Reading events ─────────────────────────────────────────────────

    /// The next event of the document.
    fn next(&mut self) -> Read<Ev<'a>> {
        if self.recovery.is_some() {
            return self.next_past_refusals();
        }
        self.read_event()
            .map_err(|refusal| self.in_cut_tag(refusal))
    }

    /// The refusal of the last event, whose range is the tag up to where the
    /// author left it when the tag lacks its `>` or a closing quote and the
    /// tokenizer took the markup after it for a part of the tag.
    fn in_cut_tag(&self, mut refusal: Box<Refusal>) -> Box<Refusal> {
        if matches!(refusal.error, ScxmlError::Xml(_))
            && let Some(end) = cut_tag(self.text, index(self.pos))
        {
            refusal.at = index(self.pos)..end;
        }
        refusal
    }

    /// [`Self::next`] for a reader that goes on after a refusal: the element
    /// handed back, the ends an end tag stands for, or the next event, with
    /// a tag that lacks its `>` read up to where its author left it.
    fn next_past_refusals(&mut self) -> Read<Ev<'a>> {
        if let Some(recovery) = &mut self.recovery {
            if let Some(e) = recovery.pushed.take() {
                if let (Some(spans), Some(index)) = (&mut self.spans, e.index) {
                    spans.adopt(index);
                }
                return Ok(Ev::Elem(e));
            }
            if recovery.ends > 0 {
                recovery.ends -= 1;
                return Ok(Ev::End);
            }
        }
        let start = self.position();
        let Some(end) = cut_tag(self.text, start) else {
            return self.read_event();
        };
        self.refuse_cut_tag(end)?;
        self.go_on_at(end);
        self.pos = start as u64;
        let text = self.text;
        let body = text.get(start + 1..end).unwrap_or_default();
        self.pass_over(body);
        if let Some(name) = body.strip_prefix('/') {
            return self.end_tag(name.trim_matches(is_xml_space), true);
        }
        let empty = body.ends_with('/');
        let body = body.strip_suffix('/').unwrap_or(body);
        let name = body.find(is_xml_space).unwrap_or(body.len());
        if !is_qualified_name(body.get(..name).unwrap_or_default()) {
            // It may become any element.
            self.lose(Tag::Other, None);
            return Ok(Ev::Other);
        }
        self.mute(true);
        let event = self.start_tag(BytesStart::from_content(body, name), empty, true);
        self.mute(false);
        event
    }

    fn mute(&self, muted: bool) {
        if let Some(recovery) = &self.recovery {
            recovery.muted.set(muted);
        }
    }

    /// Record the refusal the strict reader has for the tag that starts
    /// here, which [`cut_tag`] found cut short, and leave the reader as it
    /// was but for the tokenizer, which the tag has misled.
    fn refuse_cut_tag(&mut self, end: usize) -> Read<()> {
        if std::mem::take(&mut self.pop_namespaces) {
            self.namespaces.pop();
        }
        let start = self.position();
        self.pos = start as u64;
        // The first refusal is that of the strict reader, which reads on to
        // the next `>`. One after it says what is wrong, and is not read for.
        if self.recovery.as_ref().is_some_and(|r| r.met.get() > 0) {
            let at = start..end;
            let tag = self.text.get(at.clone()).unwrap_or_default();
            let name = tag.split(is_xml_space).next().unwrap_or_default();
            let message = format!("the tag '{}' has no closing '>'", bounded(name));
            return self.refuse(self.err_at(at, message));
        }
        let end_tag = self.text.get(start..).unwrap_or_default().starts_with("</");
        let refusal = if end_tag {
            match self.reader.read_event() {
                Ok(Event::End(end)) => self.end_error(end.name().into_inner()),
                Ok(_) => self.lost(),
                Err(error) => self.reader_error(&error),
            }
        } else {
            let recovery = self.recovery.take();
            let spans = self.spans.take();
            let (level, spaces) = (self.namespaces.level(), self.space.len());
            let read = self.read_event();
            self.recovery = recovery;
            self.spans = spans;
            self.pop_namespaces = false;
            self.space.truncate(spaces);
            if self.namespaces.level() > level {
                self.namespaces.pop();
            }
            match read {
                Ok(_) => self.lost(),
                Err(refusal) => refusal,
            }
        };
        self.refuse(self.in_cut_tag(refusal))
    }

    /// Go on reading at byte `at` of the source.
    fn go_on_at(&mut self, at: usize) {
        (self.reader, self.base) = tokenizer(self.text, at.min(self.text.len()), true);
    }

    /// The refusal of an end tag of `name` that is not the end of the
    /// innermost open element, in the tokenizer's words.
    fn end_error(&self, name: &str) -> Box<Refusal> {
        let found = name.to_string();
        let error = match self.open.last() {
            Some(open) => IllFormedError::MismatchedEndTag {
                expected: open.name.to_string(),
                found,
            },
            None => IllFormedError::UnmatchedEndTag(found),
        };
        let text = quick_xml::Error::IllFormed(error).to_string();
        self.err_at(
            markup_extent(self.text, index(self.pos)),
            Bounded::with_max(&text, READER_MESSAGE_CHARS),
        )
    }

    /// The end tag of `name`, for a reader that goes on after a refusal: it
    /// ends the nearest open element of that name and every one inside it.
    /// The strict reader's rule, that it is the innermost, is refused here.
    fn end_tag(&mut self, name: &str, quiet: bool) -> Read<Ev<'a>> {
        let Some(at) = self.open.iter().rposition(|open| open.name == name) else {
            let cut = self.recovery.as_mut().and_then(|recovery| {
                let at = recovery.cut.iter().position(|cut| *cut == name)?;
                Some(recovery.cut.swap_remove(at))
            });
            if cut.is_none() && !quiet {
                self.refuse(self.end_error(name))?;
            }
            self.pass_over(name);
            return Ok(Ev::Other);
        };
        let inside = self.open.get(at + 1..).unwrap_or_default();
        if !quiet && inside.iter().any(|open| !open.ended && !open.cut) {
            self.refuse(self.end_error(name))?;
        }
        let (start, end) = (index(self.pos), self.position());
        let mut ends = 0;
        while self.open.len() > at {
            let Some(open) = self.open.pop() else { break };
            self.space.pop();
            self.namespaces.pop();
            if open.ended {
                continue;
            }
            ends += 1;
            let end = if self.open.len() == at { end } else { start };
            if let (Some(spans), Some(index)) = (&mut self.spans, open.index) {
                spans.close(index, self.src, end);
            }
        }
        if ends == 0 {
            return Ok(Ev::Other);
        }
        if let Some(recovery) = &mut self.recovery {
            recovery.ends = ends - 1;
        }
        Ok(Ev::End)
    }

    /// End the element that holds `child` before it, and hand `child` out
    /// again as the next element, for the element around to take.
    fn end_before(&mut self, child: Elem<'a>) {
        let inside = usize::from(!child.empty);
        let holder = self
            .open
            .iter_mut()
            .rev()
            .skip(inside)
            .find(|open| !open.ended);
        if let Some(holder) = holder {
            holder.ended = true;
            if let (Some(spans), Some(holder), Some(child)) =
                (&mut self.spans, holder.index, child.index)
            {
                spans.close_before(holder, child);
            }
        }
        if let Some(recovery) = &mut self.recovery {
            recovery.pushed = Some(child);
        }
    }

    /// A child the open element `parent` does not take. Returns whether
    /// `parent` ends before it: a reader that goes on after the refusal
    /// takes `parent` for left open when the child is an element of the
    /// vocabulary, which the element around may take. Every other child is
    /// [`Self::unread`].
    fn stray(&mut self, child: Elem<'a>, parent: &str) -> Read<bool> {
        if self.recovery.is_some() && is_known_scxml(&child) {
            self.refuse(self.unexpected_element(&child, parent))?;
            self.end_before(child);
            return Ok(true);
        }
        self.unread(&child, parent)?;
        Ok(false)
    }

    /// The document ends inside `element`. A reader that goes on after the
    /// refusal reads the end of the document as the end of the element.
    fn refuse_eof(&self, element: &str) -> Read<()> {
        self.refuse(self.eof_in(element))
    }

    fn read_event(&mut self) -> Read<Ev<'a>> {
        if std::mem::take(&mut self.pop_namespaces) {
            self.namespaces.pop();
        }
        self.pos = self.position() as u64;
        let event = match self.reader.read_event() {
            Ok(event) => event,
            Err(error) => {
                self.refuse(self.reader_error(&error))?;
                // The tokenizer goes on after markup that is not well-formed
                // and gives up at markup without an end, past which the
                // reader goes on at the next line.
                let start = index(self.pos);
                if !matches!(error, quick_xml::Error::IllFormed(_)) || self.position() <= start {
                    let rest = self.text.get(start..).unwrap_or_default();
                    let line = rest.find('\n').map_or(rest.len(), |line| line + 1);
                    self.go_on_at(start + line);
                    self.lose(Tag::Other, None);
                    self.pass_over(rest.get(1..line).unwrap_or_default());
                } else {
                    // A comment that is not closed runs on to the end of the
                    // next one, over what stands between them.
                    let read = self.text.get(start + 1..self.position());
                    self.pass_over(read.unwrap_or_default());
                }
                return Ok(Ev::Other);
            }
        };
        match event {
            Event::Start(start) => self.start_tag(start, false, false),
            Event::Empty(start) => self.start_tag(start, true, false),
            Event::End(end) if self.recovery.is_some() => {
                self.end_tag(end.name().into_inner(), false)
            }
            Event::End(_) => {
                self.space.pop();
                self.namespaces.pop();
                let end = self.position();
                if let Some(spans) = &mut self.spans
                    && let Some(open) = self.open.pop()
                    && let Some(index) = open.index
                {
                    spans.close(index, self.src, end);
                }
                Ok(Ev::End)
            }
            Event::Text(text) => {
                // XML 1.0, production [14] CharData: `]]>` ends a CDATA
                // section and stands nowhere else.
                if let Some(at) = text.find("]]>") {
                    let at = index(self.pos) + at;
                    self.refuse(self.err_at(
                        at..at + 3,
                        "']]>' in character data, where XML 1.0 allows it only as the end of a CDATA section",
                    ))?;
                }
                Ok(Ev::Text(text.xml10_content()))
            }
            Event::CData(data) => Ok(Ev::CData(data.xml10_content())),
            Event::GeneralRef(reference) => {
                // Every reference is checked here, also in text the parser
                // does not keep, so no loop that reads events sees one that
                // does not resolve.
                if let Err(refusal) = self.reference_text(&reference) {
                    self.refuse(refusal)?;
                    return Ok(Ev::Other);
                }
                Ok(Ev::Ref(reference))
            }
            Event::DocType(_) if self.bounds.refuse_doctype => {
                self.refuse(refusal(ScxmlError::ForbiddenDeclaration, self.event()))?;
                Ok(Ev::Other)
            }
            Event::DocType(_) => Ok(Ev::DocType),
            Event::Eof => {
                if self.recovery.is_some() {
                    let end = self.text.len();
                    for open in self.open.drain(..).rev() {
                        if let (Some(spans), Some(index), false) =
                            (&mut self.spans, open.index, open.ended)
                        {
                            spans.close(index, self.src, end);
                        }
                    }
                }
                Ok(Ev::Eof)
            }
            // XML 1.0, production [23] XMLDecl: the declaration stands at the
            // start of the document, after a byte order mark at most.
            Event::Decl(_)
                if !matches!(self.text.get(..self.pos as usize), Some("" | "\u{feff}")) =>
            {
                let message = "an XML declaration stands only at the start of the document";
                self.refuse(self.err(message))?;
                Ok(Ev::Other)
            }
            // XML 1.0, production [17] PITarget, and Namespaces in XML 1.0,
            // section 7: a target is a name without a colon, and not `xml`
            // in any case.
            Event::PI(pi) if !is_ncname(pi.target()) || pi.target().eq_ignore_ascii_case("xml") => {
                self.refuse(self.err(format!(
                    "the processing instruction target '{}' is not a name without a colon, or is reserved by XML 1.0",
                    bounded(pi.target())
                )))?;
                Ok(Ev::Other)
            }
            Event::Comment(_) | Event::Decl(_) | Event::PI(_) => Ok(Ev::Other),
        }
    }

    /// The start tag or the empty-element tag of an element, `cut` for one
    /// that lacks its `>`. An element without content whose tag is cut short
    /// is read as empty: its author has only begun to write it.
    fn start_tag(&mut self, start: BytesStart<'a>, empty: bool, cut: bool) -> Read<Ev<'a>> {
        self.check_tag(&start)?;
        self.check_name(start.name().into_inner(), "element")?;
        let mut scan = scan_attributes(&start);
        scan.past_fault = scan.fault.is_some() && self.recovery.is_some();
        self.check_attribute_syntax(&start, &scan)?;
        self.check_attribute_bytes(&start, &scan)?;
        let space = self.bind_namespaces(&start, &scan)?;
        let mut event = self.element_event(start, empty, &scan)?;
        let Ev::Elem(e) = &mut event else {
            return Ok(event);
        };
        let at = index(self.pos) + 1;
        let name = self.text.get(at..at + e.qname().len()).unwrap_or_default();
        if cut {
            e.broken = true;
            self.lose(Tag::Other, None);
            if !e.empty && !holds_content(e.tag) {
                e.empty = true;
                if let Some(recovery) = &mut self.recovery {
                    recovery.cut.push(name);
                }
            }
        }
        if e.empty {
            self.pop_namespaces = true;
            return Ok(event);
        }
        // XML 1.0 section 2.10: an element's xml:space applies to its
        // content, and an element without one inherits its parent's.
        let inherited = self.space.last().copied().unwrap_or(false);
        self.space.push(space.unwrap_or(inherited));
        if self.spans.is_some() {
            self.open.push(Open {
                name,
                index: e.index,
                ended: false,
                cut,
            });
        }
        Ok(event)
    }

    /// Refuse a start tag whose attributes follow one another without white
    /// space, or whose attribute value holds a `<`, which the tokenizer
    /// reads (XML 1.0, productions [40], [44] and [10]). The tokenizer
    /// reports every other fault of a tag when it reads the attributes.
    fn check_tag(&self, start: &BytesStart<'_>) -> Read<()> {
        let name = || bounded(start.name().into_inner()).to_string();
        match tag_fault(start) {
            Some((TagFault::NoSpace, at)) => self.refuse(self.err_at(
                attribute_extent(self.text, index(self.pos) + 1 + at),
                format!(
                    "an attribute of <{}> follows the one before it without white space",
                    name()
                ),
            )),
            Some((TagFault::LessThan, at)) => self.refuse(self.err_at(
                index(self.pos) + 1 + at..index(self.pos) + 2 + at,
                format!("'<' in the value of an attribute of <{}>", name()),
            )),
            Some((TagFault::Other, _)) | None => Ok(()),
        }
    }

    /// Refuse a start tag by the first fault of `scan`, before anything the
    /// tag says is read: what follows the fault can bind a prefix that is
    /// written before it, so a reader that goes on would not find the same
    /// first refusal otherwise. It then refuses the faults after the first.
    fn check_attribute_syntax(&self, start: &BytesStart<'_>, scan: &AttrScan) -> Read<()> {
        let Some(error) = &scan.fault else {
            return Ok(());
        };
        let qname = start.name().into_inner();
        self.refuse(self.attribute_error(error, qname))?;
        let muted = self.recovery.as_ref().is_none_or(|r| r.muted.get());
        let more = if muted { 0 } else { MAX_REFUSALS };
        let faults = read_past_faults(start).filter_map(|attr| attr.err());
        for error in faults.skip(1).take(more) {
            self.refuse(self.attribute_error(&error, qname))?;
        }
        if !self.raw && !self.skipping && !matches!(error, AttrError::Duplicated(..)) {
            self.lose(Tag::Other, None);
            // A quote too many pairs the others another way, so that the tag
            // goes on through those after it.
            let at = self.event();
            self.pass_over(self.text.get(at.start + 1..at.end).unwrap_or_default());
        }
        Ok(())
    }

    /// Refuse a start tag that holds an attribute value longer than the
    /// bound, measured as written, before any value of the tag is
    /// normalised.
    fn check_attribute_bytes(&self, start: &BytesStart<'_>, scan: &AttrScan) -> Read<()> {
        let Some(limit) = self.bounds.max_attribute_bytes else {
            return Ok(());
        };
        for attr in scanned(start, scan) {
            if attr.value.len() > limit {
                let error = ScxmlError::LimitExceeded {
                    what: Limit::AttributeBytes,
                    limit,
                    actual: attr.value.len(),
                };
                return Err(refusal(error, self.place(&attr).1));
            }
        }
        Ok(())
    }

    /// Check a name the reader returned against the XML Name production.
    /// The name is borrowed from the source.
    fn check_name(&self, name: &str, what: &str) -> Read<()> {
        let at = || {
            let start = offset_in(self.text, name);
            start..start + name.len()
        };
        if !is_qualified_name(name) {
            self.refuse(self.err_in(
                at(),
                format!("{what} name '{}' is not an XML name", bounded(name)),
            ))?;
        }
        if self.bounds.untrusted && name.len() > MAX_NAME_BYTES {
            let error = ScxmlError::LimitExceeded {
                what: Limit::NameBytes,
                limit: MAX_NAME_BYTES,
                actual: name.len(),
            };
            return Err(refusal(error, at()));
        }
        Ok(())
    }

    /// In the untrusted path, end the reading at a state id over the bound
    /// of [`check`](crate::parse::sanitize::check), with the refusal the
    /// reader has for its form, or else the one `check` has. Every refusal,
    /// warning and error about a state names it, so a long id would be
    /// copied once for each.
    fn check_long_id(&self, start: &BytesStart<'_>, tag: Tag, scan: &AttrScan) -> Read<()> {
        if !self.bounds.untrusted || self.raw || self.skipping || !opens_state(tag) {
            return Ok(());
        }
        let long = scanned(start, scan)
            .find(|attr| attr.key.as_ref() == "id" && attr.value.len() > MAX_IDENTIFIER_BYTES);
        let Some(attr) = long else {
            return Ok(());
        };
        let value = self.attribute_value(&attr, start.name().into_inner())?;
        let id = value.trim_matches(is_xml_space);
        if id.len() <= MAX_IDENTIFIER_BYTES {
            return Ok(());
        }
        let at = self.event();
        if let Some(fault) = self.id_fault(&at, &value, tag_name(tag), Field::StateId) {
            return Err(fault);
        }
        check_state_id(id).map_err(|error| refusal(error, self.trimmed_at(&at, "id")))
    }

    fn element(
        &self,
        start: BytesStart<'a>,
        empty: bool,
        scan: &AttrScan,
        places: &mut Vec<AttrPlace>,
    ) -> Read<(Elem<'a>, Vec<Warning>)> {
        let qname = start.name().into_inner();
        let ns = match self.namespaces.resolve_element(start.name()).0 {
            ResolveResult::Unbound => Ns::Scxml,
            ResolveResult::Bound(ns) if ns.0 == SCXML_NS => Ns::Scxml,
            ResolveResult::Bound(ns) if ns.0 == EXT_NS => Ns::Ext,
            ResolveResult::Bound(_) => Ns::Foreign,
            ResolveResult::Unknown(prefix) => {
                self.refuse(self.err(format!(
                    "undeclared namespace prefix '{}' on <{}>",
                    bounded(&prefix),
                    bounded(qname)
                )))?;
                Ns::Foreign
            }
        };
        let tag = tag_of(ns, start.local_name().into_inner());
        self.check_long_id(&start, tag, scan)?;
        let (attrs, skipped) = self.attributes(&start, qname, tag, scan, places)?;
        let allowed = vocabulary(tag).filter(|_| !self.raw && !self.skipping);
        let undefined = |attr: &&Attr| {
            !attr.ext && allowed.is_some_and(|names| !names.contains(&attr.local.as_str()))
        };
        // The state the tag opens or stands in, read once for all of them,
        // and the places of the attributes, noted with a span table. A reader
        // without one ends at the first refusal.
        let state = OnceCell::new();
        let mut noted = places.iter().filter(|place| place.kept);
        for attr in &attrs {
            let place = noted.next();
            if !undefined(&attr) {
                continue;
            }
            let found = || own_state_id(&start, tag).or_else(|| self.state_id());
            let error = ScxmlError::UnexpectedAttribute {
                element: qname.to_string(),
                attribute: attr.local.to_string(),
                state: state.get_or_init(found).clone(),
            };
            let at = place.map_or_else(
                || self.name_at(&self.event(), false, &attr.local),
                |place| place.name.clone(),
            );
            self.refuse(refusal(error, at))?;
        }
        let elem = Elem {
            start,
            ns,
            tag,
            attrs,
            empty,
            at: self.event(),
            index: None,
            warned: skipped.len(),
            broken: scan
                .fault
                .as_ref()
                .is_some_and(|fault| !matches!(fault, AttrError::Duplicated(..))),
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
    ) -> Read<Ev<'a>> {
        let mut places = std::mem::take(&mut self.places);
        places.clear();
        let (mut elem, skipped) = self.element(start, empty, scan, &mut places)?;
        self.warnings.extend(skipped);
        if !self.raw
            && !self.skipping
            && let Some(spans) = &mut self.spans
        {
            let mut read = elem.attrs.iter();
            let attributes = places.iter().map(|place| ReadAttribute {
                name: place.name.clone(),
                written: place.value.clone(),
                read: match read.as_slice().first() {
                    Some(attr) if place.kept => {
                        read.next();
                        Some((attr.ext, attr.local.as_str(), attr.value.as_str()))
                    }
                    _ => None,
                },
            });
            let name = tag_name(elem.tag);
            elem.index = Some(spans.element(self.text, name, elem.at.clone(), attributes));
        }
        self.places = places;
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
    /// section 3), so the qualified name is matched as written.
    fn bind_namespaces(&mut self, start: &BytesStart<'_>, scan: &AttrScan) -> Read<Option<bool>> {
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
                let (name, written) = self.place(&attr);
                self.refuse(self.err_in(
                    name.start..written.end + 1,
                    format!(
                        "the prefix '{}' is declared with the empty namespace name on <{}>",
                        bounded(named),
                        bounded(qname)
                    ),
                ))?;
            }
            if let Err(error) = self.namespaces.add(prefix, Namespace(&value)) {
                self.refuse(self.namespace_error(&error))?;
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
    fn attribute_value<'v>(&self, attr: &Attribute<'v>, qname: &str) -> Read<Cow<'v, str>> {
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
                self.refuse(self.err_in(self.place(attr).1, format!("{}: {message}", context())))?;
                self.lose_value(key);
                return Ok(attr.value.clone());
            }
        }
        let value = attr
            .normalized_value_with(XmlVersion::Implicit1_0, 1, resolve_xml_entity)
            .or_else(|error| {
                self.refuse(self.err_in(
                    self.place(attr).1,
                    format!(
                        "{}: {}",
                        context(),
                        Bounded::with_max(&error.to_string(), READER_MESSAGE_CHARS)
                    ),
                ))?;
                self.lose_value(key);
                Ok::<_, Box<Refusal>>(attr.value.clone())
            })?;
        Ok(value)
    }

    /// Read every attribute of a tag once, with the warnings for the
    /// attributes it skips. With a span table, `places` takes the ranges of
    /// the attributes read and of those skipped.
    fn attributes(
        &self,
        start: &BytesStart<'_>,
        qname: &str,
        tag: Tag,
        scan: &AttrScan,
        places: &mut Vec<AttrPlace>,
    ) -> Read<(Vec<Attr>, Vec<Warning>)> {
        let warn = !self.raw && !self.skipping;
        let mut skipped = Vec::new();
        // The state the tag opens or stands in, read once for all of them.
        let state = OnceCell::new();
        let state = || {
            let found = || own_state_id(start, tag).or_else(|| self.state_id());
            state.get_or_init(found).clone()
        };
        let skip = |attribute: String| Warning::SkippedAttribute {
            element: qname.to_string(),
            attribute,
            state: state(),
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
                self.refuse(self.err_in(
                    self.place(&attr).0,
                    format!(
                        "two attributes of <{}> have the namespace '{}' and the local name '{}'",
                        bounded(qname),
                        bounded(ns.0),
                        bounded(local)
                    ),
                ))?;
                continue;
            }
            let mut place = |kept| {
                if warn && self.spans.is_some() {
                    let (name, value) = self.place(&attr);
                    places.push(AttrPlace { name, value, kept });
                }
            };
            let ext = match resolved {
                ResolveResult::Unbound => false,
                ResolveResult::Bound(ns) if ns.0 == EXT_NS => true,
                // An attribute in another namespace is not read.
                ResolveResult::Bound(_) => {
                    if warn && key != "xml:space" {
                        skipped.push(skip(key.to_string()));
                        place(false);
                    }
                    continue;
                }
                ResolveResult::Unknown(prefix) => {
                    let (name, written) = self.place(&attr);
                    self.refuse(self.err_in(
                        name.start..written.end + 1,
                        format!(
                            "undeclared namespace prefix '{}' on attribute {} of <{}>",
                            bounded(&prefix),
                            bounded(key),
                            bounded(qname)
                        ),
                    ))?;
                    continue;
                }
            };
            if ext {
                if tag == Tag::Transition && local == "quorum" {
                    // Read by the transition; a second one, through another
                    // prefix, is refused above.
                } else if local != "quorum" && self.keeps_extensions(tag) {
                    // Kept as extension data by the reader of the element.
                } else if self.bounds.untrusted && !self.raw {
                    let error = ScxmlError::UnexpectedAttribute {
                        element: qname.to_string(),
                        attribute: format!("{EXT_PREFIX}:{local}"),
                        state: state(),
                    };
                    self.refuse(refusal(error, self.place(&attr).0))?;
                    continue;
                } else {
                    if warn {
                        skipped.push(skip(format!("{EXT_PREFIX}:{local}")));
                        place(false);
                    }
                    continue;
                }
            }
            place(true);
            attrs.push(Attr {
                ext,
                local: CompactString::from(local),
                value: CompactString::from(value),
            });
        }
        Ok((attrs, skipped))
    }

    /// The refusal of an attribute of the last tag that is not written as
    /// one, or that the tag repeats.
    fn attribute_error(&self, error: &AttrError, qname: &str) -> Box<Refusal> {
        let pos = index(self.pos) + 1 + attr_error_offset(error);
        let message = format!("malformed attribute on <{}>: {error}", bounded(qname));
        let mut refusal = self.err_at(attribute_extent(self.text, pos), message);
        // The tokenizer reports a name without `=` where the `=` should be.
        if let AttrError::ExpectedEq(_) = error {
            let before = self.text.get(..pos).unwrap_or_default();
            let end = before.trim_end_matches(is_xml_space).len();
            let start = before
                .get(..end)
                .and_then(|name| name.rfind(is_xml_space))
                .map_or(end, |space| space + 1);
            if start < end && start > index(self.pos) {
                refusal.at = start..end;
            }
        }
        refusal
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
    ///
    /// An element that has no end tag of its own is ended by that of one
    /// around it, or by the end of the document. What it holds may then be
    /// what stands after it, so a reader that goes on takes that for lost.
    fn skip(&mut self, name: &str) -> Read<()> {
        let mut open = vec![CompactString::from(name)];
        let mut held: Vec<(Tag, Option<String>)> = Vec::new();
        self.skipping = true;
        loop {
            match self.next()? {
                Ev::Elem(e) => {
                    let parent = open.last().map_or(name, |parent| parent.as_str());
                    self.refuse_unread_extension(&e, parent)?;
                    if self.losing() {
                        self.lose(e.tag, e.value("id"));
                    } else if self.recovery.is_some() && is_known_scxml(&e) {
                        held.push((e.tag, e.value("id").map(String::from)));
                    }
                    if !e.empty {
                        open.push(CompactString::from(e.qname()));
                    }
                }
                Ev::End => {
                    open.pop();
                    if open.is_empty() {
                        self.skipping = false;
                        if self.recovery.as_ref().is_some_and(|r| r.ends > 0) {
                            self.lose_all(&held);
                        }
                        return Ok(());
                    }
                }
                Ev::Eof => {
                    self.refuse(self.err("unexpected EOF in a skipped element"))?;
                    self.skipping = false;
                    self.lose_all(&held);
                    return Ok(());
                }
                Ev::DocType => self.refuse(self.misplaced_doctype())?,
                _ => {}
            }
        }
    }

    /// Skip the content of an element whose content the parser does not read.
    fn finish(&mut self, e: &Elem<'_>) -> Read<()> {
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
    fn unread(&mut self, e: &Elem<'_>, parent: &str) -> Read<()> {
        if is_known_scxml(e) {
            return self.leave_out(e, self.unexpected_element(e, parent));
        }
        self.refuse_unread_extension(e, parent)?;
        let kept = self.warnings.len().saturating_sub(e.warned);
        self.warnings.truncate(kept);
        self.warnings.push(Warning::SkippedElement {
            element: e.qname().to_string(),
            state: self.state_id(),
        });
        if let Some(spans) = &mut self.spans
            && let Some(index) = e.index
        {
            spans.skipped(index, kept);
        }
        self.finish(e)
    }

    /// Skip the content of an element that SCXML gives no children (`<raise>`,
    /// `<log>`, `<cancel>`, `<elseif>`, `<else>`), refusing a child that is
    /// an SCXML element the parser knows, which would otherwise be dropped.
    /// Other children are skipped with their content, as elsewhere.
    fn finish_childless(&mut self, e: &Elem<'_>) -> Read<()> {
        if e.empty {
            return Ok(());
        }
        loop {
            match self.next()? {
                Ev::Elem(child) => {
                    if self.stray(child, e.qname())? {
                        return Ok(());
                    }
                }
                Ev::End => return Ok(()),
                Ev::Eof => return self.refuse_eof(e.qname()),
                Ev::DocType => self.refuse(self.misplaced_doctype())?,
                _ => {}
            }
        }
    }

    // ── Counts and depth ───────────────────────────────────────────────

    fn enter_state(&mut self, e: &Elem<'_>, depth: usize) -> Read<()> {
        if depth > self.bounds.max_depth {
            let error = ScxmlError::DepthLimitExceeded {
                state: e.value("id").map(String::from).unwrap_or_default(),
                limit: self.bounds.max_depth,
            };
            return Err(refusal(error, e.at.clone()));
        }
        self.states += 1;
        over_count(Limit::States, self.states, self.bounds.max_states, &e.at)
    }

    fn count_transition(&mut self, e: &Elem<'_>) -> Read<()> {
        self.transitions += 1;
        over_count(
            Limit::Transitions,
            self.transitions,
            self.bounds.max_transitions,
            &e.at,
        )
    }

    fn count_action(&mut self, e: &Elem<'_>) -> Read<()> {
        self.actions += 1;
        over_count(Limit::Actions, self.actions, self.bounds.max_actions, &e.at)
    }

    /// Whether the limits have room for `e` as one more action, at action
    /// depth `depth`.
    fn has_room(&self, e: &Elem<'_>, depth: usize) -> Read<()> {
        if depth > self.bounds.max_action_depth {
            let error = ScxmlError::LimitExceeded {
                what: Limit::ActionNesting,
                limit: self.bounds.max_action_depth,
                actual: depth,
            };
            return Err(refusal(error, e.at.clone()));
        }
        let (count, limit) = (self.actions + 1, self.bounds.max_actions);
        over_count(Limit::Actions, count, limit, &e.at)
    }

    /// Count the `count` ids the attribute `local` of `e` lists, the targets
    /// of one transition or the ids of one initial list: the list against its
    /// own bound, then every target and initial id read so far against
    /// theirs.
    fn count_targets(&mut self, count: usize, e: &Elem<'_>, local: &str) -> Read<()> {
        let over = |what, limit, actual| {
            let error = ScxmlError::LimitExceeded {
                what,
                limit,
                actual,
            };
            refusal(error, self.value_at(&e.at, local))
        };
        if let Some(limit) = self.bounds.max_targets_per_transition
            && count > limit
        {
            return Err(over(Limit::TransitionTargets, limit, count));
        }
        let targets = self.targets.saturating_add(count);
        if let Some(limit) = self.bounds.max_targets
            && targets > limit
        {
            return Err(over(Limit::Targets, limit, targets));
        }
        self.targets = targets;
        Ok(())
    }

    // ── Document ───────────────────────────────────────────────────────

    fn document(&mut self) -> Read<Statechart> {
        loop {
            match self.next()? {
                Ev::Elem(e) => {
                    let chart = self.document_element(e)?;
                    self.after_document_element()?;
                    return Ok(chart);
                }
                Ev::Eof => return Err(self.err("no <scxml> root element found")),
                Ev::Text(text) if !is_xml_whitespace(&text) => {
                    let message = "text before the document element";
                    self.refuse(self.err_in(self.text_at(), message))?;
                }
                Ev::Ref(_) | Ev::CData(_) => {
                    self.refuse(self.err("text before the document element"))?;
                }
                _ => {}
            }
        }
    }

    fn after_document_element(&mut self) -> Read<()> {
        loop {
            match self.next()? {
                Ev::Eof => return Ok(()),
                Ev::Other => {}
                Ev::Text(text) if is_xml_whitespace(&text) => {}
                Ev::Elem(e) => {
                    let refusal = self.err(format!(
                        "element <{}> after the end of the document element",
                        bounded(e.qname())
                    ));
                    self.leave_out(&e, refusal)?;
                }
                Ev::DocType => self.refuse(self.misplaced_doctype())?,
                Ev::End | Ev::Text(_) | Ev::CData(_) | Ev::Ref(_) => {
                    let message = "text after the end of the document element";
                    self.refuse(self.err_in(self.text_at(), message))?;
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
    ) -> Read<Option<Vec<CompactString>>> {
        let Some(value) = e.value("initial") else {
            return Ok(None);
        };
        let ids: Vec<CompactString> = xml_tokens(value).map(CompactString::from).collect();
        self.count_targets(ids.len(), e, "initial")?;
        if ids.is_empty() {
            self.refuse(self.invalid(e, element, "initial", value))?;
            return Ok(None);
        }
        let context = match owner {
            None => Field::ChartInitial,
            Some(_) => Field::StateInitial,
        };
        let faults = not_ncnames_among(&ids, context, owner, None);
        self.refuse_words(&e.at, "initial", faults)?;
        Ok(Some(ids))
    }

    /// The required `id` attribute of a data element, read by
    /// [`Self::written_id`].
    fn id_attr(&self, e: &mut Elem<'_>, element: &'static str) -> Read<CompactString> {
        let value = e.take("id");
        if value.is_none() {
            self.refuse_missing(e, element, "id")?;
        }
        match value {
            Some(value) => self.written_id(e, value, element, Field::DataId),
            None => Ok(CompactString::default()),
        }
    }

    /// The optional `id` attribute (section 3.14) of a `<state>`,
    /// `<parallel>`, `<final>` or `<history>`, read by [`Self::written_id`].
    /// An element without one gets the empty id, which [`name_unnamed`]
    /// replaces once the document is read.
    fn state_id_attr(&mut self, e: &mut Elem<'_>, element: &'static str) -> Read<CompactString> {
        match e.take("id") {
            // An id without a name, which a reader that goes on refused, is
            // read as one that is not written.
            Some(value) if value.trim_matches(is_xml_space).is_empty() => {
                self.refuse(self.invalid(e, element, "id", &value))?;
                self.unnamed += 1;
                Ok(CompactString::default())
            }
            Some(value) => self.written_id(e, value, element, Field::StateId),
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
        e: &Elem<'_>,
        value: CompactString,
        element: &'static str,
        context: Field,
    ) -> Read<CompactString> {
        if let Some(fault) = self.id_fault(&e.at, &value, element, context) {
            self.refuse(fault)?;
        }
        let id = value.trim_matches(is_xml_space);
        if id.len() == value.len() {
            return Ok(value);
        }
        Ok(CompactString::from(id))
    }

    /// The refusal of [`Self::written_id`] for the `id` of the tag at `at`,
    /// whose value is `value`.
    fn id_fault(
        &self,
        at: &Range<usize>,
        value: &str,
        element: &'static str,
        context: Field,
    ) -> Option<Box<Refusal>> {
        let id = value.trim_matches(is_xml_space);
        if id.is_empty() || id.contains(is_xml_space) {
            let error = ScxmlError::InvalidAttribute {
                element,
                attribute: "id",
                value: value.to_string(),
            };
            return Some(refusal(error, self.value_at(at, "id")));
        }
        let c = first_non_ncname_char(id)?;
        let error = ScxmlError::UnsafeIdentifier {
            context,
            state: match context {
                Field::StateId => Some(id.to_string()),
                _ => self.state_id(),
            },
            transition: None,
            id: id.to_string(),
            fault: TextFault::Character(c),
        };
        Some(refusal(error, self.word_at(at, "id")))
    }

    fn document_element(&mut self, e: Elem<'a>) -> Read<Statechart> {
        if e.ns != Ns::Scxml || e.tag != Tag::Scxml {
            let error = ScxmlError::UnexpectedElement {
                element: element_name(&e),
                namespace: self.namespace_of(&e),
                parent: None,
                state: None,
            };
            return Err(refusal(error, e.at));
        }
        if let Some(spans) = &mut self.spans
            && let Some(index) = e.index
        {
            spans.chart(index);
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
                self.refuse(self.invalid(&e, "scxml", "binding", other))?;
                Binding::Early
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
    fn read_states(&mut self) -> Read<Vec<State>> {
        let mut frames = vec![Frame::Chart { states: Vec::new() }];
        loop {
            match self.next()? {
                Ev::Elem(child) => self.open(&mut frames, child)?,
                Ev::End => {
                    if let Some(states) = self.close(&mut frames)? {
                        return Ok(states);
                    }
                }
                Ev::Eof => {
                    self.refuse_eof(frames.last().map_or("scxml", Frame::name))?;
                    if let Some(states) = self.close(&mut frames)? {
                        return Ok(states);
                    }
                }
                Ev::DocType => self.refuse(self.misplaced_doctype())?,
                _ => {}
            }
        }
    }

    /// The error for a value that has no frame to go to, which the order in
    /// which frames are pushed rules out.
    fn lost(&self) -> Box<Refusal> {
        self.err("the reader holds no open element for this one")
    }

    /// A start tag read inside the frame on top of `frames`.
    fn open(&mut self, frames: &mut Vec<Frame>, child: Elem<'a>) -> Read<()> {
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
                        let id = id.trim_matches(is_xml_space).to_string();
                        self.refuse(refusal(ScxmlError::OrphanHistory(id), child.at.clone()))?;
                        self.enter_state(&child, 0)?;
                        match self.open_history(child)? {
                            Step::Done(history) => states.push(history),
                            Step::Open(frame) => frames.push(frame),
                        }
                        return Ok(());
                    }
                    // The chart's script, run when the document is loaded.
                    Tag::Script => {
                        if self.script.is_some() {
                            let refusal = self.unexpected_element(&child, "scxml");
                            return self.leave_out(&child, refusal);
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
                        match self.open_initial(&state.parts, &child, state.hint, &state.id) {
                            Ok(frame) => {
                                state.initial_at = child.at;
                                frames.push(frame);
                                self.in_initial = true;
                            }
                            Err(refusal) => self.leave_out(&child, refusal)?,
                        }
                        return Ok(());
                    }
                    Tag::Datamodel => {
                        let items = self.datamodel(&child)?;
                        join(&mut state.parts.datamodel, items);
                        return Ok(());
                    }
                    Tag::Invoke => {
                        self.count_action(&child)?;
                        match self.open_invoke(&child)? {
                            Step::Done(invoke) => state.parts.invokes.push(invoke),
                            Step::Open(frame) => frames.push(frame),
                        }
                        return Ok(());
                    }
                    Tag::DoneData => {
                        if state.parts.donedata.is_some() {
                            let refusal =
                                self.unexpected_element(&child, state_element(state.hint));
                            return self.leave_out(&child, refusal);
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
            Frame::History(_) | Frame::Initial(_) | Frame::Invoke(_) | Frame::Actions(_)
                if self.recovery.is_some() && ends_frame(top, &child) =>
            {
                // The strict reader looks at the limits on actions first.
                if let Frame::Actions(list) = top {
                    self.has_room(&child, list.depth)?;
                }
                self.refuse(self.unexpected_element(&child, top.holder()))?;
                if let Frame::Initial(initial) = top {
                    initial.targets.get_or_insert_default();
                }
                self.end_before(child);
                self.close(frames)?;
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
                    let refusal = self.unexpected_element(&child, "initial");
                    return self.leave_out(&child, refusal);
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
                        (Some(Step::Done(action)), span) => {
                            list.list.push(action);
                            list.spans.extend(span);
                        }
                        (None, _) => {}
                        (Some(Step::Open(mut frame)), span) => {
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
    fn close(&mut self, frames: &mut Vec<Frame>) -> Read<Option<Vec<State>>> {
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
                    at,
                } = *initial;
                let Some(targets) = targets else {
                    if !self.refused_after(at.end) {
                        self.refuse(Self::no_initial_transition(&id, at))?;
                    }
                    return Ok(None);
                };
                // A transition whose targets a reader that goes on could not
                // read: nothing holds its actions.
                if targets.is_empty() {
                    return Ok(None);
                }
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
    fn give_state(&self, frames: &mut [Frame], state: State) -> Read<()> {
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
    fn open_state(&mut self, mut e: Elem<'a>, hint: StateKind, depth: usize) -> Read<Step<State>> {
        let id = self.state_id_attr(&mut e, state_element(hint))?;
        if hint != StateKind::Compound && e.value("initial").is_some() {
            let error = ScxmlError::InitialNotAllowed(id.to_string());
            self.refuse(refusal(error, self.value_at(&e.at, "initial")))?;
        }
        let initial_attr = match hint {
            StateKind::Compound => self.initial_list(&e, state_element(hint), Some(&id))?,
            _ => None,
        };
        if e.broken && e.value("id").is_none() && id.is_empty() {
            self.lose(e.tag, None);
        }
        let index = self.state_span(&id, &e);
        self.state_ids.push(id.clone());
        let mut frame = StateFrame {
            id,
            hint,
            depth,
            qname: CompactString::from(e.qname()),
            initial_attr,
            extensions: e.extensions(),
            at: e.at.clone(),
            initial_at: e.at.clone(),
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
    fn finish_state(&mut self, frame: &mut StateFrame) -> Read<State> {
        self.state_ids.pop();
        let id = std::mem::take(&mut frame.id);
        let hint = frame.hint;
        let qname = std::mem::take(&mut frame.qname);
        let mut initial_attr = frame.initial_attr.take();
        let extensions = std::mem::take(&mut frame.extensions);
        let mut parts = std::mem::take(&mut frame.parts);
        self.finish_spans(frame.index, &mut parts, false);
        if initial_attr.is_some() && parts.initial_element.is_some() {
            let error = ScxmlError::UnexpectedAttribute {
                element: qname.to_string(),
                attribute: "initial".to_string(),
                state: Some(id.to_string()),
            };
            self.refuse(refusal(error, self.name_at(&frame.at, false, "initial")))?;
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
            let at = match parts.initial_element {
                Some(_) => frame.initial_at.clone(),
                None => self.value_at(&frame.at, "initial"),
            };
            // What was refused after the start tag may be its child.
            if !self.refused_after(frame.at.end) {
                self.refuse(refusal(ScxmlError::InitialNotAllowed(id.to_string()), at))?;
            }
            initial_attr = None;
            parts.initial_element = None;
            parts.initial_actions.clear();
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
    fn open_history(&mut self, mut e: Elem<'a>) -> Read<Step<State>> {
        let id = self.state_id_attr(&mut e, "history")?;
        let kind = match e.value("type") {
            None | Some("shallow") => HistoryKind::Shallow,
            Some("deep") => HistoryKind::Deep,
            Some(other) => {
                self.refuse(self.invalid(&e, "history", "type", other))?;
                HistoryKind::Shallow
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

    /// `UnexpectedAttribute` for an attribute of the transition of
    /// `<initial>`, whose name stands at `at`.
    fn initial_attribute(attribute: &str, id: &str, at: Range<usize>) -> Box<Refusal> {
        let error = ScxmlError::UnexpectedAttribute {
            element: "transition".to_string(),
            attribute: attribute.to_string(),
            state: Some(id.to_string()),
        };
        refusal(error, at)
    }

    /// An `<initial>` child of the state `id`, which reads its one
    /// transition in a frame of its own.
    fn open_initial(
        &self,
        parts: &StateParts,
        e: &Elem<'a>,
        hint: StateKind,
        id: &str,
    ) -> Read<Frame> {
        if hint != StateKind::Compound {
            let error = ScxmlError::InitialNotAllowed(id.to_string());
            return Err(refusal(error, e.at.clone()));
        }
        if parts.initial_element.is_some() {
            return Err(self.unexpected_element(e, state_element(hint)));
        }
        if e.empty {
            return Err(Self::no_initial_transition(id, e.at.clone()));
        }
        Ok(Frame::Initial(Box::new(InitialFrame {
            id: CompactString::from(id),
            targets: None,
            actions: Vec::new(),
            spans: Vec::new(),
            at: e.at.clone(),
        })))
    }

    /// `MissingElement` for an `<initial>` without a `<transition>`, whose
    /// start tag stands at `at`.
    fn no_initial_transition(id: &str, at: Range<usize>) -> Box<Refusal> {
        let error = ScxmlError::MissingElement {
            element: "transition",
            parent: "initial",
            state: Some(id.to_string()),
        };
        refusal(error, at)
    }

    /// The targets of the transition of `<initial>` in the state `id`, every
    /// one kept in order. The transition carries no event, cond, delay or
    /// quorum; its content is read as the state's initial content.
    fn initial_transition(&mut self, e: &Elem<'a>, id: &str) -> Read<Vec<CompactString>> {
        for attribute in ["event", "cond", "delay"] {
            if e.value(attribute).is_some() {
                let at = self.name_at(&e.at, false, attribute);
                self.refuse(Self::initial_attribute(attribute, id, at))?;
            }
        }
        if e.ext_attr("quorum").is_some() {
            let at = self.name_at(&e.at, true, "quorum");
            self.refuse(Self::initial_attribute("gnomes:quorum", id, at))?;
        }
        match e.value("type") {
            None | Some("external") | Some("internal") => {}
            Some(other) => {
                self.refuse(self.invalid(e, "transition", "type", other))?;
            }
        }
        let Some(written) = e.value("target") else {
            self.refuse_missing(e, "transition", "target")?;
            return Ok(Vec::new());
        };
        let targets: Vec<CompactString> = xml_tokens(written).map(CompactString::from).collect();
        self.count_targets(targets.len(), e, "target")?;
        if targets.is_empty() {
            self.refuse_missing(e, "transition", "target")?;
        }
        let faults = not_ncnames_among(&targets, Field::StateInitial, Some(id), None);
        self.refuse_words(&e.at, "target", faults)?;
        Ok(targets)
    }

    /// A `<transition>`, recorded in `parts` at once when the element is
    /// empty, else a frame for its actions.
    fn open_transition(&mut self, mut e: Elem<'a>, parts: &mut StateParts) -> Read<Option<Frame>> {
        let span = e.index;
        self.count_transition(&e)?;
        let quorum = match e.ext_attr("quorum") {
            None => None,
            Some(value) => {
                let quorum = parse_quorum(value);
                if quorum.is_none() {
                    let error = ScxmlError::InvalidAttribute {
                        element: "transition",
                        attribute: "gnomes:quorum",
                        value: value.to_string(),
                    };
                    self.refuse(refusal(error, self.fault_at(&e.at, true, "quorum")))?;
                }
                quorum
            }
        };
        let transition_type = match e.value("type") {
            None | Some("external") => TransitionType::External,
            Some("internal") => TransitionType::Internal,
            Some(other) => {
                self.refuse(self.invalid(&e, "transition", "type", other))?;
                TransitionType::External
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
        self.count_targets(transition.targets.len(), &e, "target")?;
        let faults = not_ncnames_among(
            &transition.targets,
            Field::TransitionTarget,
            self.state_ids.last().map(CompactString::as_str),
            Some(parts.transitions.len()),
        );
        self.refuse_words(&e.at, "target", faults)?;
        parts.transition_spans.extend(span);
        if let Some(spans) = &mut self.spans
            && let Some(span) = span
        {
            spans.transition(span, parts.transitions.len(), e.empty);
        }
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
    fn datamodel(&mut self, e: &Elem<'a>) -> Read<Vec<DataItem>> {
        let mut items = Vec::new();
        if e.empty {
            return Ok(items);
        }
        loop {
            match self.next()? {
                Ev::Elem(mut child) if child.tag == Tag::Data => {
                    let id = self.id_attr(&mut child, "data")?;
                    if !id.is_empty() && !self.data_ids.insert(id.clone()) {
                        let error = ScxmlError::DuplicateId {
                            kind: IdKind::Data,
                            state: self.state_id(),
                            transition: None,
                            id: id.to_string(),
                        };
                        self.refuse(refusal(error, self.word_at(&child.at, "id")))?;
                    }
                    let value = match (child.take("expr"), child.take("src")) {
                        (Some(expr), Some(_)) => {
                            self.refuse(self.unexpected_attribute(&child, "data", "src"))?;
                            Some(DataValue::Expr(expr))
                        }
                        (Some(expr), None) => Some(DataValue::Expr(expr)),
                        (None, Some(src)) => Some(DataValue::Src(src)),
                        (None, None) => None,
                    };
                    let content = self.raw_content(&child)?;
                    let value = match (value, content) {
                        (Some(value), Some(_)) => {
                            let name = match value {
                                DataValue::Expr(_) => "expr",
                                _ => "src",
                            };
                            self.refuse(self.unexpected_attribute(&child, "data", name))?;
                            Some(value)
                        }
                        (None, Some(content)) => Some(DataValue::Content(content)),
                        (value, None) => value,
                    };
                    // One without an id, which only a reader that goes on
                    // gets to, is no item.
                    if !id.is_empty() {
                        items.push(DataItem { id, value });
                    }
                }
                Ev::Elem(child) => {
                    if self.stray(child, "datamodel")? {
                        return Ok(items);
                    }
                }
                Ev::End => return Ok(items),
                Ev::Eof => {
                    self.refuse_eof("datamodel")?;
                    return Ok(items);
                }
                Ev::DocType => self.refuse(self.misplaced_doctype())?,
                _ => {}
            }
        }
    }

    /// `UnexpectedAttribute` for the unprefixed `attribute` of `e`, named
    /// `element` in the refusal, in the innermost open state.
    fn unexpected_attribute(&self, e: &Elem<'_>, element: &str, attribute: &str) -> Box<Refusal> {
        let error = ScxmlError::UnexpectedAttribute {
            element: element.to_string(),
            attribute: attribute.to_string(),
            state: self.state_id(),
        };
        refusal(error, self.name_at(&e.at, false, attribute))
    }

    /// The content of `e` as written: the source text between its start tag
    /// and its end tag, references not replaced and markup kept. `None` when
    /// the element is empty or holds only XML white space.
    fn raw_content(&mut self, e: &Elem<'a>) -> Read<Option<CompactString>> {
        if e.empty {
            return Ok(None);
        }
        let start = self.position();
        let mut open = 0usize;
        let mut held: Vec<(Tag, Option<String>)> = Vec::new();
        self.raw = true;
        loop {
            match self.next()? {
                Ev::Elem(child) => {
                    if self.recovery.is_some() && is_known_scxml(&child) {
                        held.push((child.tag, child.value("id").map(String::from)));
                    }
                    if !child.empty {
                        open += 1;
                    }
                }
                Ev::End if open == 0 => {
                    // Its end tag is missing: what it holds may stand after it.
                    if self.recovery.as_ref().is_some_and(|r| r.ends > 0) {
                        self.lose_all(&held);
                    }
                    break;
                }
                Ev::End => open -= 1,
                Ev::Eof => {
                    self.refuse_eof(e.qname())?;
                    self.lose_all(&held);
                    break;
                }
                Ev::DocType => self.refuse(self.misplaced_doctype())?,
                _ => {}
            }
        }
        self.raw = false;
        let Some(text) = self.text.get(start..index(self.pos)) else {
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
    /// `<foreach>` that holds actions; `None` for one left out.
    fn open_action(
        &mut self,
        mut e: Elem<'a>,
        depth: usize,
        parent: &str,
    ) -> Read<(Option<Step<Action>>, Option<usize>)> {
        let span = e.index;
        self.has_room(&e, depth)?;
        self.actions += 1;
        let kind = match e.tag {
            Tag::Raise => {
                let event = e.take("event");
                let event = self.required(event, &e, "raise", "event", "")?;
                self.finish_childless(&e)?;
                ActionKind::Raise { event }
            }
            Tag::Send => self.send(&e)?,
            Tag::Assign => {
                let location = e.take("location");
                let location = self.required(location, &e, "assign", "location", "")?;
                let expr = e.take("expr");
                let value = match (expr, self.raw_content(&e)?) {
                    (Some(expr), Some(_)) => {
                        self.refuse(self.unexpected_attribute(&e, e.qname(), "expr"))?;
                        Content::Expr(expr)
                    }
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
                let sendid = self.id_value(&e, "sendid", "sendidexpr", Field::CancelSendId)?;
                let sendid = match sendid {
                    Some(sendid) => sendid,
                    None => ValueOrExpr::Value(self.required(None, &e, "cancel", "sendid", "")?),
                };
                self.finish_childless(&e)?;
                ActionKind::Cancel { sendid }
            }
            // The `<if>` and each `<elseif>` must carry `cond`, and nothing
            // follows an `<else>` but its actions.
            Tag::If => {
                let cond = e.take("cond");
                let cond = self.required(cond, &e, "if", "cond", "true")?;
                if !e.empty {
                    let owner = ListOwner::If {
                        cond,
                        actions: Vec::new(),
                        else_ifs: Vec::new(),
                        branch: Branch::Then,
                    };
                    let frame = self.open_list(&e, depth + 1, owner);
                    return Ok((Some(Step::Open(frame)), span));
                }
                ActionKind::If {
                    cond,
                    actions: Vec::new(),
                    else_ifs: Vec::new(),
                    else_actions: None,
                }
            }
            Tag::Foreach => {
                let array = e.take("array");
                let array = self.required(array, &e, "foreach", "array", "")?;
                let item = e.take("item");
                let item = self.required(item, &e, "foreach", "item", "")?;
                let index = e.take("index");
                if !e.empty {
                    let owner = ListOwner::Foreach { array, item, index };
                    let frame = self.open_list(&e, depth + 1, owner);
                    return Ok((Some(Step::Open(frame)), span));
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
                let error = ScxmlError::UnexpectedElement {
                    element: "invoke".to_string(),
                    namespace: self.namespace_of(&e),
                    parent: Some(parent.to_string()),
                    state: self.state_ids.last().map(|id| id.to_string()),
                };
                let refusal = refusal(error, e.at.clone());
                self.leave_out(&e, refusal)?;
                return Ok((None, None));
            }
            Tag::ExtAction => self.extension_action(&e)?,
            // An SCXML element that is not executable content (a state, a
            // transition, <onentry>, <data>, an <elseif> outside an <if>)
            // would otherwise be read as a custom action of its name.
            _ if is_known_scxml(&e) => {
                let refusal = self.unexpected_element(&e, parent);
                self.leave_out(&e, refusal)?;
                return Ok((None, None));
            }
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
        Ok((Some(Step::Done(Action { kind })), span))
    }

    /// An `<elseif>` or an `<else>` in the `<if>` of `frame`: the actions
    /// read so far go to the branch they belong to, and the ones that follow
    /// fill the new branch.
    fn branch(&mut self, frame: &mut ActionsFrame, child: &Elem<'a>) -> Read<()> {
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
            let error = ScxmlError::UnexpectedElement {
                element: element.to_string(),
                namespace: self.namespace_of(child),
                parent: Some("if".to_string()),
                state: self.state_ids.last().map(|id| id.to_string()),
            };
            self.refuse(refusal(error, child.at.clone()))?;
            return self.finish_childless(child);
        }
        let next = if child.tag == Tag::ElseIf {
            let cond = child.attr("cond");
            Branch::ElseIf(self.required(cond, child, "elseif", "cond", "true")?)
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
    fn finish_list(&mut self, frames: &mut [Frame], frame: &mut ActionsFrame) -> Read<()> {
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
                if let Some(spans) = &mut self.spans {
                    spans.leave_transition();
                }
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

    /// Record the next state in pre-order, `id` at the start tag `e`, in
    /// the span table: its position there, `None` when there is no table.
    fn state_span(&mut self, id: &str, e: &Elem<'_>) -> Option<usize> {
        let element = e.index?;
        self.spans.as_mut().map(|spans| spans.state(id, element))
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
    fn pair(&self, e: &Elem<'_>, value: &str, expr: &str) -> Read<Option<ValueOrExpr>> {
        match (e.attr_index(value), e.attr_index(expr)) {
            (Some(first), Some(second)) => {
                let later = if first < second { expr } else { value };
                self.refuse(self.unexpected_attribute(e, e.qname(), later))?;
                Ok(e.attr(value).map(ValueOrExpr::Value))
            }
            (Some(_), None) => Ok(e.attr(value).map(ValueOrExpr::Value)),
            (None, Some(_)) => Ok(e.attr(expr).map(ValueOrExpr::Expr)),
            (None, None) => Ok(None),
        }
    }

    /// The pair `value` and `expr` of `e`, the first of which holds an id:
    /// the `id` of a `<send>` or an `<invoke>`, or the `sendid` of a
    /// `<cancel>`, in the field `context`. It is an XML ID or
    /// IDREF, read without the XML white space around it. One that is then
    /// empty stays the empty value, which is how the model holds a
    /// `<cancel>` without either attribute. Any other that is not an NCName
    /// is [`ScxmlError::UnsafeIdentifier`], naming the state that holds it.
    fn id_value(
        &self,
        e: &Elem<'_>,
        value: &str,
        expr: &str,
        context: Field,
    ) -> Read<Option<ValueOrExpr>> {
        let name = value;
        let pair = self.pair(e, value, expr)?;
        let Some(ValueOrExpr::Value(value)) = pair else {
            return Ok(pair);
        };
        let id = value.trim_matches(is_xml_space);
        if let Some(c) = first_non_ncname_char(id) {
            let error = ScxmlError::UnsafeIdentifier {
                context,
                state: self.state_id(),
                transition: None,
                id: id.to_string(),
                fault: TextFault::Character(c),
            };
            self.refuse(refusal(error, self.trimmed_at(&e.at, name)))?;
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
    fn send(&mut self, e: &Elem<'a>) -> Read<ActionKind> {
        let event = self.pair(e, "event", "eventexpr")?;
        let target = self.pair(e, "target", "targetexpr")?;
        let send_type = self.pair(e, "type", "typeexpr")?;
        let id = self.id_value(e, "id", "idlocation", Field::SendId)?;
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
            (None, None) => {
                self.refuse_missing(e, "send", "event")?;
                SendMessage::Content(Content::Inline(CompactString::default()))
            }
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
    ) -> Read<(Vec<Param>, Option<Content>)> {
        let mut params = Vec::new();
        let mut content = None;
        if e.empty {
            return Ok((params, content));
        }
        loop {
            match self.next()? {
                Ev::Elem(child) if child.tag == Tag::Param => {
                    if content.is_some() {
                        let refusal = self.unexpected_element(&child, parent);
                        self.leave_out(&child, refusal)?;
                    } else {
                        params.extend(self.param(&child)?);
                    }
                }
                Ev::Elem(child) if child.tag == Tag::Content => {
                    if !content_allowed || content.is_some() || !params.is_empty() {
                        let refusal = self.unexpected_element(&child, parent);
                        self.leave_out(&child, refusal)?;
                    } else {
                        content = Some(self.content(&child)?);
                    }
                }
                Ev::Elem(child) => {
                    if self.stray(child, parent)? {
                        return Ok((params, content));
                    }
                }
                Ev::End => return Ok((params, content)),
                Ev::Eof => {
                    self.refuse_eof(e.qname())?;
                    return Ok((params, content));
                }
                Ev::DocType => self.refuse(self.misplaced_doctype())?,
                _ => {}
            }
        }
    }

    /// A `<param>`: its `name` and one of `expr` and `location`; `None` for
    /// one left out.
    fn param(&mut self, e: &Elem<'a>) -> Read<Option<Param>> {
        let name = e.name_attr();
        if name.is_none() {
            self.refuse_missing(e, "param", "name")?;
        }
        let value = match self.pair(e, "expr", "location")? {
            Some(ValueOrExpr::Value(expr)) => Some(ParamValue::Expr(expr)),
            Some(ValueOrExpr::Expr(location)) => Some(ParamValue::Location(location)),
            None => {
                self.refuse_missing(e, "param", "expr")?;
                None
            }
        };
        self.finish_childless(e)?;
        Ok(name.zip(value).map(|(name, value)| Param { name, value }))
    }

    /// A `<content>`: its `expr`, or its content as written.
    fn content(&mut self, e: &Elem<'a>) -> Read<Content> {
        let expr = e.attr("expr");
        match (expr, self.raw_content(e)?) {
            (Some(expr), Some(_)) => {
                self.refuse(self.unexpected_attribute(e, e.qname(), "expr"))?;
                Ok(Content::Expr(expr))
            }
            (Some(expr), None) => Ok(Content::Expr(expr)),
            (None, inline) => Ok(Content::Inline(inline.unwrap_or_default())),
        }
    }

    /// A `<donedata>`: a `<content>` or one or more `<param>`.
    fn donedata(&mut self, e: &Elem<'a>) -> Read<DoneData> {
        match self.message_children(e, "donedata", true)? {
            (_, Some(content)) => Ok(DoneData::Content(content)),
            (params, None) if !params.is_empty() => Ok(DoneData::Params(params)),
            (_, None) if self.refused_after(e.at.end) => Ok(DoneData::default()),
            (_, None) => {
                let error = ScxmlError::MissingElement {
                    element: "param",
                    parent: "donedata",
                    state: self.state_id(),
                };
                self.refuse(refusal(error, e.at.clone()))?;
                Ok(DoneData::default())
            }
        }
    }

    /// A state's `<invoke>`: `type`, `src`, `id` and `autoforward` from its
    /// attributes, finished at once when the element is empty, else a frame
    /// for its `<content>`, `<param>` and `<finalize>`.
    fn open_invoke(&mut self, e: &Elem<'a>) -> Read<Step<Invoke>> {
        let invoke_type = self.pair(e, "type", "typeexpr")?;
        let source = self.pair(e, "src", "srcexpr")?.map(InvokeSource::Src);
        let id = self.id_value(e, "id", "idlocation", Field::InvokeId)?;
        let autoforward = match e.value("autoforward") {
            None | Some("false") => false,
            Some("true") => true,
            Some(other) => {
                self.refuse(self.invalid(e, "invoke", "autoforward", other))?;
                false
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
    fn invoke_child(&mut self, frame: &mut InvokeFrame, e: &Elem<'a>) -> Read<Option<Frame>> {
        match e.tag {
            Tag::Param => {
                let InvokeData::Params(params) = &mut frame.invoke.data else {
                    self.leave_out(e, self.unexpected_element(e, &frame.qname))?;
                    return Ok(None);
                };
                params.extend(self.param(e)?);
            }
            Tag::Content => {
                if frame.invoke.source.is_some() {
                    self.leave_out(e, self.unexpected_element(e, &frame.qname))?;
                    return Ok(None);
                }
                frame.invoke.source = Some(InvokeSource::Content(self.content(e)?));
            }
            Tag::Finalize => {
                if frame.finalized {
                    self.leave_out(e, self.unexpected_element(e, &frame.qname))?;
                    return Ok(None);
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
    fn script(&mut self, e: &Elem<'a>) -> Read<CompactString> {
        // A script loaded from elsewhere has no place in the model.
        if e.value("src").is_some() {
            self.refuse(self.unexpected_attribute(e, "script", "src"))?;
        }
        // The start tag of a non-empty script pushed its own value.
        let preserve = !e.empty && self.space.last() == Some(&true);
        let mut content = String::new();
        if !e.empty {
            loop {
                match self.next()? {
                    Ev::Text(text) | Ev::CData(text) => content.push_str(&text),
                    Ev::Ref(reference) => self.push_reference(&mut content, &reference)?,
                    Ev::Elem(child) => {
                        self.refuse(self.unexpected_element(&child, "script"))?;
                        if is_known_scxml(&child) {
                            self.end_before(child);
                            break;
                        }
                        self.finish(&child)?;
                    }
                    Ev::End => break,
                    Ev::Eof => {
                        self.refuse_eof("script")?;
                        break;
                    }
                    Ev::DocType => self.refuse(self.misplaced_doctype())?,
                    Ev::Other => {}
                }
            }
        }
        if preserve {
            return Ok(CompactString::from(content));
        }
        Ok(CompactString::from(content.trim_matches(is_xml_space)))
    }

    fn push_reference(&self, content: &mut String, reference: &BytesRef<'_>) -> Read<()> {
        match self.reference_text(reference)? {
            Replacement::Char(ch) => content.push(ch),
            Replacement::Entity(text) => content.push_str(text),
        }
        Ok(())
    }

    /// What a reference in content stands for, by the rule of
    /// [`resolve_reference`], refused at the reference's position.
    fn reference_text(&self, reference: &BytesRef<'_>) -> Read<Replacement> {
        resolve_reference(reference.as_ref()).map_err(|message| self.err(message))
    }

    /// `<gnomes:action name="..">` with `<gnomes:param name=".." value=".."/>` children.
    fn extension_action(&mut self, e: &Elem<'a>) -> Read<ActionKind> {
        let name = e.name_attr();
        let name = self.required(name, e, "gnomes:action", "name", "gnomes:action")?;
        let mut params = Vec::new();
        if !e.empty {
            loop {
                match self.next()? {
                    Ev::Elem(child) if child.tag == Tag::ExtParam => {
                        let name = child.name_attr();
                        let name = self.required(name, &child, "gnomes:param", "name", "param")?;
                        let value = child.attr("value");
                        let value = self.required(value, &child, "gnomes:param", "value", "")?;
                        self.no_element_content(&child, "gnomes:param")?;
                        params.push((name, value));
                    }
                    Ev::Elem(child) => {
                        self.refuse(self.unexpected_element(&child, "gnomes:action"))?;
                        if is_known_scxml(&child) {
                            self.end_before(child);
                            break;
                        }
                        self.finish(&child)?;
                    }
                    Ev::End => break,
                    Ev::Eof => {
                        self.refuse_eof(e.qname())?;
                        break;
                    }
                    Ev::DocType => self.refuse(self.misplaced_doctype())?,
                    _ => {}
                }
            }
        }
        Ok(ActionKind::Custom { name, params })
    }

    /// The content of an element that may hold text but no elements, named
    /// `name` in the refusal of a child.
    fn no_element_content(&mut self, e: &Elem<'a>, name: &str) -> Read<()> {
        if e.empty {
            return Ok(());
        }
        loop {
            match self.next()? {
                Ev::Elem(child) => {
                    self.refuse(self.unexpected_element(&child, name))?;
                    if is_known_scxml(&child) || child.ns == Ns::Ext {
                        self.end_before(child);
                        return Ok(());
                    }
                    self.finish(&child)?;
                }
                Ev::End => return Ok(()),
                Ev::Eof => return self.refuse_eof(e.qname()),
                Ev::DocType => self.refuse(self.misplaced_doctype())?,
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

    /// The reader that goes on after a refusal counts lines from the last
    /// refusal, and stops building refusals nobody sees: the bytes it counts
    /// stay within a small multiple of the document however many faults the
    /// document holds.
    #[test]
    fn many_refusals_do_not_each_read_the_document_again() {
        use crate::parse::span::CURSOR_BYTES;

        let head = "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\"><state id=\"a\">";
        for (prefix, unit) in [
            ("<x ", "b c "),
            ("<x>", "b c "),
            ("", "<raise "),
            ("", "z<a \"\n"),
            ("", "<a b='\n"),
            ("", "</x>"),
            ("", "&nope;"),
            ("<p:x ", "b c "),
            ("", "<!--\n"),
            // Of two refusals of a tag, the later one stands before the other.
            ("", "<state id=\"2\" x=\"1\"/>"),
            ("", "<state id=\"b\" n=\"&n;\" x/>"),
            ("<state ", "xmlns:p=\"\" p:q=\"1\" x "),
        ] {
            let xml = format!("{head}{prefix}{}", unit.repeat(60_000 / unit.len()));
            CURSOR_BYTES.with(|count| count.set(0));
            let found = read_on(&xml, &XmlOptions::default());
            let passed = CURSOR_BYTES.with(std::cell::Cell::get);
            assert!(!found.refusals.is_empty());
            assert!(found.refusals.len() <= MAX_REFUSALS);
            let most = 8 * xml.len() as u64;
            assert!(passed <= most, "{prefix}{unit}: {passed} over {most}");
        }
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

    #[test]
    fn a_long_value_is_split_into_words_in_linear_steps() {
        use crate::parse::span::{WORD_BYTES, raw_words};

        for unit in ["a", "a ", "&", "&a", "&#32;", "a&amp;"] {
            let value = unit.repeat(20_000 / unit.len());
            WORD_BYTES.with(|count| count.set(0));
            let words = raw_words(&value).count();
            let passed = WORD_BYTES.with(std::cell::Cell::get);
            assert!(
                passed <= 2 * value.len() as u64,
                "{unit}: {passed} steps for {} bytes and {words} words",
                value.len()
            );
        }
    }

    #[test]
    fn the_id_of_a_state_is_read_once_for_its_skipped_attributes() {
        use super::{OWN_IDS_READ, parse_xml_with};

        let attributes: String = (0..500).map(|i| format!(" p:a{i}=\"\"")).collect();
        let xml = format!(
            "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" xmlns:p=\"urn:p\"><state{attributes} id=\"a\"/></scxml>"
        );
        OWN_IDS_READ.with(|count| count.set(0));
        let parsed = parse_xml_with(&xml, &XmlOptions::default()).expect("the chart reads");
        assert_eq!(parsed.warnings.len(), 500);
        assert_eq!(OWN_IDS_READ.with(std::cell::Cell::get), 1);
    }

    #[cfg(feature = "validate")]
    #[test]
    fn a_tag_is_not_read_again_for_each_of_its_faults() {
        use super::{OWN_IDS_READ, TAGS_READ_AGAIN};
        use crate::validate::diagnose;

        let attributes: String = (0..500).map(|i| format!(" a{i}=\"\"")).collect();
        let xml = format!(
            "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\"><final{attributes} id=\"a\"/></scxml>"
        );
        OWN_IDS_READ.with(|count| count.set(0));
        TAGS_READ_AGAIN.with(|count| count.set(0));
        let found = diagnose(&xml, &XmlOptions::default());
        assert_eq!(found.errors.len(), 500);
        assert_eq!(&xml[found.errors[499].span.range()], "a499");
        assert_eq!(OWN_IDS_READ.with(std::cell::Cell::get), 1);
        assert_eq!(TAGS_READ_AGAIN.with(std::cell::Cell::get), 0);
        // Nor for each refused id of a list.
        let ids: String = (0..500).map(|i| format!("ä -{i} ")).collect();
        for list in [
            format!("initial=\"{ids}\"><final id=\"a\"/>"),
            format!("><state id=\"a\"><transition target=\"{ids}\"/></state>"),
            format!(
                "><state id=\"a\"><initial><transition target=\"{ids}\"/></initial><final id=\"b\"/></state>"
            ),
        ] {
            let xml = format!("<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" {list}</scxml>");
            TAGS_READ_AGAIN.with(|count| count.set(0));
            let found = diagnose(&xml, &XmlOptions::default());
            let of_the_ids = |e: &&crate::Located<crate::ScxmlError>| {
                matches!(e.item, crate::ScxmlError::UnsafeIdentifier { .. })
            };
            let places: Vec<_> = found.errors.iter().filter(of_the_ids).collect();
            assert_eq!(places.len(), 500);
            assert_eq!(&xml[places[499].span.range()], "-499");
            assert_eq!(TAGS_READ_AGAIN.with(std::cell::Cell::get), 1);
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
