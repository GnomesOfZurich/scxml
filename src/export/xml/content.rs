//! The check of inline content, which the XML writer writes as the model
//! holds it: the source text between the tags of its element, references
//! not replaced and markup kept, which is how `parse_xml` reads it.
//!
//! The text is read by the crate's XML tokenizer, configured as the reader
//! configures it, with the namespace scope the written document puts around
//! it. A text passes when it is well-formed element content in that place
//! (XML 1.0, section 3.1, production [43] content, and Namespaces in XML
//! 1.0), which the reader then keeps as written, and refuses every other
//! text. The tokenizer leaves four rules of well-formedness to its caller,
//! which the reader checks as well, and they are checked here: `]]>` in
//! character data, a comment that ends with `-`, a processing instruction
//! whose target is no name or is `xml`, and the syntax of a tag between its
//! attributes (white space before each attribute, and no `<` in a value).

use std::borrow::Cow;

use quick_xml::Reader;
use quick_xml::XmlVersion;
use quick_xml::escape::resolve_xml_entity;
use quick_xml::events::attributes::Attribute;
use quick_xml::events::{BytesStart, Event};
use quick_xml::name::{Namespace, NamespaceResolver, PrefixDeclaration, QName, ResolveResult};

use super::{EXT_NS, EXT_PREFIX, SCXML_NS};
use crate::model::is_xml_space;
use crate::parse::xml_syntax::{
    is_ncname, is_qualified_name, is_xml_char, resolve_reference, tag_fault,
};

/// What the reader reads from an element whose content is XML white space
/// alone, or empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Blank {
    /// The empty text, as `<content>` reads: only the empty text reads back.
    Empty,
    /// No content, as `<data>` and `<assign>` read: no such text reads back.
    Nothing,
}

/// Whether `text`, written between the tags of an element at nesting level
/// `level` (the root element is at level 1) of a document whose root
/// declares the SCXML namespace as its default and, when `extension` is
/// set, the extension's prefix, reads back as itself: well-formed element
/// content in that place, and not XML white space alone where the reader
/// keeps none.
pub(super) fn reads_back(text: &str, blank: Blank, extension: bool, level: usize) -> bool {
    if text.chars().all(is_xml_space) {
        return blank == Blank::Empty && text.is_empty();
    }
    scan(text, extension, level).is_some()
}

/// Whether `text` names the extension's prefix outside a declaration of
/// that prefix of its own, so that the document must declare it at its
/// root for the text to read back. A text the tokenizer refuses names
/// nothing; the check of [`reads_back`] refuses it.
pub(super) fn names_extension(text: &str) -> bool {
    let mut reader = Reader::from_str(text);
    // The nesting level of each open element of `text` that declares the
    // prefix, innermost last.
    let mut declared: Vec<usize> = Vec::new();
    let mut open = 0usize;
    loop {
        let (start, empty) = match reader.read_event() {
            Ok(Event::Start(start)) => (start, false),
            Ok(Event::Empty(start)) => (start, true),
            Ok(Event::End(_)) => {
                if declared.last() == Some(&open) {
                    declared.pop();
                }
                open = open.saturating_sub(1);
                continue;
            }
            Ok(Event::Eof) | Err(_) => return false,
            Ok(_) => continue,
        };
        open += 1;
        let mut uses = has_extension_prefix(start.name());
        for attr in start.attributes().with_checks(false) {
            let Ok(attr) = attr else { break };
            match attr.key.as_namespace_binding() {
                Some(PrefixDeclaration::Named(prefix)) if prefix == EXT_PREFIX => {
                    if declared.last() != Some(&open) {
                        declared.push(open);
                    }
                }
                Some(_) => {}
                None => uses |= has_extension_prefix(attr.key),
            }
        }
        if uses && declared.is_empty() {
            return true;
        }
        if empty {
            if declared.last() == Some(&open) {
                declared.pop();
            }
            open -= 1;
        }
    }
}

/// Whether a qualified name has the extension's prefix.
fn has_extension_prefix(name: QName<'_>) -> bool {
    name.prefix()
        .is_some_and(|prefix| prefix.into_inner() == EXT_PREFIX)
}

/// `Some` when `text` is well-formed element content at nesting level
/// `level` under the root's scope.
fn scan(text: &str, extension: bool, level: usize) -> Option<()> {
    // XML 1.0, section 2.2, production [2] Char: the reader refuses a
    // document with another character, raw or as a reference.
    if !text.chars().all(is_xml_char) {
        return None;
    }
    let mut scope = NamespaceResolver::default();
    scope.set_level(1);
    scope
        .add(PrefixDeclaration::Default, Namespace(SCXML_NS))
        .ok()?;
    if extension {
        scope
            .add(PrefixDeclaration::Named(EXT_PREFIX), Namespace(EXT_NS))
            .ok()?;
    }
    scope.set_level(u16::try_from(level).ok()?);
    let mut reader = Reader::from_str(text);
    // A comment holds no `--`, which the tokenizer checks when asked.
    reader.config_mut().check_comments = true;
    let mut open = 0usize;
    loop {
        match reader.read_event().ok()? {
            Event::Start(start) => {
                element(&mut scope, &start)?;
                open += 1;
            }
            Event::Empty(start) => {
                element(&mut scope, &start)?;
                scope.pop();
            }
            // An end tag the content did not open would close the element
            // that holds the text.
            Event::End(_) => {
                open = open.checked_sub(1)?;
                scope.pop();
            }
            // Production [14] CharData: no `]]>`.
            Event::Text(data) if data.contains("]]>") => return None,
            Event::Text(_) | Event::CData(_) => {}
            Event::GeneralRef(name) => reference(&name)?,
            // Production [15] Comment: no `-` before the closing `-->`.
            Event::Comment(comment) if comment.ends_with('-') => return None,
            Event::Comment(_) => {}
            // Production [16] PI and [17] PITarget, and Namespaces in XML
            // 1.0, section 7: the target is a name without a colon and not
            // `xml` in any case.
            Event::PI(pi) => {
                let target = pi.target();
                if !is_ncname(target) || target.eq_ignore_ascii_case("xml") {
                    return None;
                }
            }
            // A declaration stands only at the start of a document.
            Event::Decl(_) | Event::DocType(_) => return None,
            Event::Eof => return (open == 0).then_some(()),
        }
    }
}

/// The checks of a start tag or an empty-element tag, which opens a scope
/// one level deeper: its syntax, its names, its namespace declarations and
/// the prefixes of its names, as the reader binds and resolves them, and
/// the uniqueness of its attributes by namespace and local name.
fn element(scope: &mut NamespaceResolver, start: &BytesStart<'_>) -> Option<()> {
    if tag_fault(start).is_some() {
        return None;
    }
    let level = scope.level().checked_add(1)?;
    scope.set_level(level);
    let mut keys: Vec<QName<'_>> = Vec::new();
    for attr in start.attributes() {
        let attr = attr.ok()?;
        if !is_qualified_name(attr.key.into_inner()) {
            return None;
        }
        let read = value(&attr)?;
        match attr.key.as_namespace_binding() {
            // Namespaces in XML 1.0, section 3: a prefix is never bound to
            // the empty name.
            Some(PrefixDeclaration::Named(_)) if read.is_empty() => return None,
            Some(prefix) => scope.add(prefix, Namespace(&read)).ok()?,
            None => keys.push(attr.key),
        }
    }
    let name = start.name();
    if !is_qualified_name(name.into_inner()) {
        return None;
    }
    if let ResolveResult::Unknown(_) = scope.resolve_element(name).0 {
        return None;
    }
    // Namespaces in XML 1.0, section 6.3: no two attributes have the same
    // namespace name and local name.
    let mut expanded: Vec<(&str, &str)> = Vec::new();
    for key in keys {
        match scope.resolve_attribute(key) {
            (ResolveResult::Unknown(_), _) => return None,
            (ResolveResult::Bound(namespace), local) if key.prefix().is_some() => {
                let pair = (namespace.into_inner(), local.into_inner());
                if expanded.contains(&pair) {
                    return None;
                }
                expanded.push(pair);
            }
            _ => {}
        }
    }
    Some(())
}

/// An attribute value as the reader reads it: each reference checked by
/// [`reference`], then white space normalised and references replaced
/// (XML 1.0, section 3.3.3).
fn value<'v>(attr: &Attribute<'v>) -> Option<Cow<'v, str>> {
    let raw: &str = &attr.value;
    for (amp, _) in raw.match_indices('&') {
        let length = raw[amp + 1..].find(';')?;
        reference(&raw[amp + 1..amp + 1 + length])?;
    }
    attr.normalized_value_with(XmlVersion::Implicit1_0, 1, resolve_xml_entity)
        .ok()
}

/// A reference `&name;` the reader resolves, by its rule: a character
/// reference to a character of `Char` (XML 1.0, section 4.1, well-formedness
/// constraint Legal Character), or one of the five entities XML predefines
/// (section 4.6); a document without a declaration of any other is not
/// well-formed (section 4.1, Entity Declared).
fn reference(name: &str) -> Option<()> {
    resolve_reference(name).ok().map(|_| ())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::{DataValue, Statechart};

    /// The data value the reader reads from `text` as the content of a data
    /// item of the chart's data model, or `None` when it refuses the
    /// document or reads more or other than that one item.
    fn read_back(text: &str, extension: bool) -> Option<Option<DataValue>> {
        let declare = if extension {
            format!(" xmlns:{EXT_PREFIX}=\"{EXT_NS}\"")
        } else {
            String::new()
        };
        let doc = format!(
            "<scxml xmlns=\"{SCXML_NS}\"{declare} version=\"1.0\"><datamodel><data id=\"d\">{text}</data></datamodel></scxml>"
        );
        let chart: Statechart = crate::parse_xml(&doc).ok()?;
        match chart.datamodel.items.as_slice() {
            [item] if item.id == "d" => Some(item.value.clone()),
            _ => None,
        }
    }

    /// Element content that reads back as itself, and that the scan must
    /// accept in the chart's data model, the third level.
    const WELL_FORMED: &[&str] = &[
        "plain text",
        "{\"a\": [1, 2]}",
        "a > b and 'quoted' \"text\"",
        "]] and ] and ]>",
        "&amp; &lt; &gt; &apos; &quot; &#65; &#x4E2D; &#x1F600;",
        "<e/>",
        "<e></e>",
        "<e a=\"1\" b='&amp;'/>",
        "<e a = \"1\"\tb=\"2\" />",
        "<e>\n  <f>text</f>\n</e >",
        "<p:e xmlns:p=\"urn:p\"><p:f p:a=\"1\"/></p:e>",
        "<e xmlns=\"urn:d\"><f/></e>",
        "<e xmlns=\"\"/>",
        "<state id=\"x\"/><transition target=\"y\"/>",
        "<![CDATA[a < b && c ]] > ]]>",
        "<!-- a comment - with dashes -->",
        "<!---->",
        "<?pi data?>",
        "<?pi?>",
        "<?xml-stylesheet href=\"s.css\"?>",
        "<e xml:lang=\"en\" xml:space=\"preserve\"/>",
        "<e xmlns:xml=\"http://www.w3.org/XML/1998/namespace\"/>",
        "text\r\nwith a carriage return",
        "\u{85}\u{A0}\u{FEFF}\u{10FFFF}",
        " leading and trailing ",
    ];

    /// Texts that are not well-formed element content in the chart's data
    /// model, none of which the reader reads back as itself in the document
    /// they stand in. The last rows are the faults the tokenizer it is built
    /// on leaves to its caller, which the reader refuses.
    const NOT_WELL_FORMED: &[&str] = &[
        "</data><data id=\"y\">",
        "</data>",
        "<e>",
        "</e>",
        "<e></f>",
        "a < b",
        "a & b",
        "&foo;",
        "&#1;",
        "&#xFFFE;",
        "&#xD800;",
        "<e a=\"&foo;\"/>",
        "<e a=\"&#0;\"/>",
        "<e a=\"x & y\"/>",
        "<e a=\"1\" a=\"2\"/>",
        "<p:e/>",
        "<e p:a=\"1\"/>",
        "<gnomes:e/>",
        "<e xmlns:xmlns=\"urn:x\"/>",
        "<e xmlns:xml=\"urn:x\"/>",
        "<e xmlns:p=\"http://www.w3.org/XML/1998/namespace\"/>",
        "<1e/>",
        "<e:f:g/>",
        "<e 1a=\"x\"/>",
        "<!DOCTYPE x>",
        "<![CDATA[x",
        "<!-- x",
        "<e a=1/>",
        "<e a/>",
        "x\u{1}y",
        "]]>",
        "a ]]> b",
        "<!-- a -- b -->",
        "<!-- a --->",
        "<?xml version=\"1.0\"?>",
        "<?XML x?>",
        "<?p:i x?>",
        "<e a=\"1\"b=\"2\"/>",
        "<e a=\"<\"/>",
        "<e p:a=\"1\" q:a=\"2\" xmlns:p=\"urn:x\" xmlns:q=\"urn:x\"/>",
        "<e xmlns:p=\"\"/>",
    ];

    #[test]
    fn the_reader_reads_back_every_text_the_scan_accepts() {
        for text in WELL_FORMED {
            assert!(reads_back(text, Blank::Nothing, false, 3), "{text:?}");
            assert_eq!(
                read_back(text, false),
                Some(Some(DataValue::Content((*text).into()))),
                "{text:?}"
            );
        }
    }

    #[test]
    fn the_scan_refuses_text_that_is_not_well_formed_element_content() {
        for text in NOT_WELL_FORMED {
            assert!(!reads_back(text, Blank::Nothing, false, 3), "{text:?}");
            assert_eq!(read_back(text, false), None, "{text:?}");
        }
    }

    #[test]
    fn white_space_alone_reads_back_only_as_the_empty_text_of_content() {
        for text in ["", " ", "\t\r\n"] {
            assert!(!reads_back(text, Blank::Nothing, false, 3), "{text:?}");
            assert_eq!(read_back(text, false), Some(None), "{text:?}");
        }
        assert!(reads_back("", Blank::Empty, false, 3));
        assert!(!reads_back(" ", Blank::Empty, false, 3));
    }

    #[test]
    fn the_extension_prefix_is_bound_only_when_the_root_declares_it() {
        let text = "<gnomes:e gnomes:a=\"1\"/>";
        assert!(!reads_back(text, Blank::Nothing, false, 3));
        assert!(reads_back(text, Blank::Nothing, true, 3));
        assert_eq!(
            read_back(text, true),
            Some(Some(DataValue::Content(text.into())))
        );
        assert!(names_extension(text));
        assert!(names_extension("<e gnomes:a=\"1\"/>"));
        // A declaration of the prefix in the text binds it there and in
        // what that element holds, not after it.
        let own = "<gnomes:e xmlns:gnomes=\"urn:x\"><gnomes:f/></gnomes:e>";
        assert!(!names_extension(own));
        assert!(reads_back(own, Blank::Nothing, false, 3));
        assert!(names_extension(&format!("{own}<gnomes:g/>")));
        assert!(!names_extension(
            "<e xmlns:gnomes=\"urn:x\" gnomes:a=\"1\"/>"
        ));
        assert!(!names_extension("gnomes:e and <e/>"));
    }

    #[test]
    fn nesting_is_counted_from_the_level_of_the_element_that_holds_the_text() {
        // The reader's scope counts levels in a u16: the data item stands at
        // level 3, so its content may open 65,532 levels of elements.
        let nested = |n: usize| format!("{}{}", "<e>".repeat(n), "</e>".repeat(n));
        let deepest = usize::from(u16::MAX) - 3;
        let text = nested(deepest);
        assert!(reads_back(&text, Blank::Nothing, false, 3));
        assert_eq!(
            read_back(&text, false),
            Some(Some(DataValue::Content(text.as_str().into())))
        );
        let text = nested(deepest + 1);
        assert!(!reads_back(&text, Blank::Nothing, false, 3));
        assert_eq!(read_back(&text, false), None);
        assert!(reads_back(&nested(deepest - 1), Blank::Nothing, false, 4));
        assert!(!reads_back(&nested(deepest), Blank::Nothing, false, 4));
    }

    #[test]
    fn the_scope_admits_the_bindings_the_reader_admits() {
        // The reader's scope holds at most 128 bindings beside the two the
        // XML namespaces bring: the root's default is one of them.
        let declarations = |n: usize| -> String {
            (0..n)
                .map(|i| format!("<p{i}:e xmlns:p{i}=\"urn:{i}\">"))
                .collect::<String>()
                + &(0..n)
                    .rev()
                    .map(|i| format!("</p{i}:e>"))
                    .collect::<String>()
        };
        let text = declarations(127);
        assert!(reads_back(&text, Blank::Nothing, false, 3));
        assert_eq!(
            read_back(&text, false),
            Some(Some(DataValue::Content(text.as_str().into())))
        );
        assert!(!reads_back(&text, Blank::Nothing, true, 3));
        let text = declarations(128);
        assert!(!reads_back(&text, Blank::Nothing, false, 3));
        assert_eq!(read_back(&text, false), None);
    }
}
