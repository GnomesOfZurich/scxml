//! The rules of XML 1.0 and of Namespaces in XML 1.0 that the reader and the
//! XML writer both apply, written once: the characters a document holds,
//! the names of its elements, attributes and processing instructions, the
//! references it may write, and the syntax of a tag between its attributes,
//! which the tokenizer leaves to its caller. The rule of names also serves
//! `validate`, which refuses extension data the XML form cannot carry, so
//! that part is built with validation and the rest with the XML reader.

#[cfg(feature = "xml")]
use quick_xml::escape::resolve_xml_entity;
#[cfg(feature = "xml")]
use quick_xml::events::BytesRef;

use crate::error::TextFault;
#[cfg(feature = "xml")]
use crate::error::bounded;
#[cfg(feature = "xml")]
use crate::model::is_xml_space;
use crate::model::statechart::Extension;

/// A character of the XML 1.0 `Char` production (section 2.2).
#[cfg(feature = "xml")]
pub(crate) fn is_xml_char(c: char) -> bool {
    matches!(c,
        '\t' | '\n' | '\r' | '\u{20}'..='\u{D7FF}' | '\u{E000}'..='\u{FFFD}' | '\u{10000}'..)
}

/// A character that may start an XML name (production [4]).
fn is_name_start_char(c: char) -> bool {
    matches!(c,
        'A'..='Z' | '_' | 'a'..='z'
        | '\u{C0}'..='\u{D6}' | '\u{D8}'..='\u{F6}' | '\u{F8}'..='\u{2FF}'
        | '\u{370}'..='\u{37D}' | '\u{37F}'..='\u{1FFF}' | '\u{200C}'..='\u{200D}'
        | '\u{2070}'..='\u{218F}' | '\u{2C00}'..='\u{2FEF}' | '\u{3001}'..='\u{D7FF}'
        | '\u{F900}'..='\u{FDCF}' | '\u{FDF0}'..='\u{FFFD}' | '\u{10000}'..='\u{EFFFF}')
}

/// A character of an XML name (production [4a]).
fn is_name_char(c: char) -> bool {
    is_name_start_char(c)
        || matches!(c,
            '-' | '.' | '0'..='9' | '\u{B7}' | '\u{300}'..='\u{36F}' | '\u{203F}'..='\u{2040}')
}

/// An XML name without a colon (Namespaces in XML 1.0, production [4]).
#[cfg(feature = "xml")]
pub(crate) fn is_ncname(name: &str) -> bool {
    !name.is_empty() && first_non_ncname_char(name).is_none()
}

/// The first character of `name` that keeps it from being an XML name
/// without a colon: a first character that cannot start a name, or a later
/// one that a name cannot hold, a colon included. `None` for such a name
/// and for the empty text, which [`is_ncname`] refuses all the same.
pub(crate) fn first_non_ncname_char(name: &str) -> Option<char> {
    let mut chars = name.chars();
    match chars.next() {
        Some(first) if !is_name_start_char(first) => Some(first),
        Some(_) => chars.find(|&c| !is_name_char(c)),
        None => None,
    }
}

/// An XML name with at most one colon between two parts that are names
/// without one (Namespaces in XML 1.0, production [7]).
#[cfg(feature = "xml")]
pub(crate) fn is_qualified_name(name: &str) -> bool {
    let mut parts = name.split(':');
    match (parts.next(), parts.next(), parts.next()) {
        (Some(local), None, _) => is_ncname(local),
        (Some(prefix), Some(local), None) => is_ncname(prefix) && is_ncname(local),
        _ => false,
    }
}

/// What is wrong with the syntax of a tag between its attributes.
#[cfg(feature = "xml")]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum TagFault {
    /// An attribute follows the name or the attribute before it without
    /// white space between them.
    NoSpace,
    /// The value of an attribute holds a `<`.
    LessThan,
    /// Another fault, which the tokenizer reports when it reads the
    /// attributes: an attribute without `=` or without a quoted value, or a
    /// tag without a name.
    Other,
}

/// The first fault of the syntax of a tag between its `<` and its `>` or
/// `/>` (productions [40] STag and [44] EmptyElemTag), with its byte offset
/// in `body`: a name, then each attribute after white space as a name, `=`
/// between optional white space, and a value in quotes that holds no `<`
/// (production [10] AttValue), then optional white space. The tokenizer
/// reads a tag whose attributes follow one another without white space,
/// and a value that holds a `<`, so these two are checked here. The names
/// are checked by the caller.
#[cfg(feature = "xml")]
pub(crate) fn tag_fault(body: &str) -> Option<(TagFault, usize)> {
    let name = body.find(is_xml_space).unwrap_or(body.len());
    if name == 0 {
        return Some((TagFault::Other, 0));
    }
    let mut rest = &body[name..];
    loop {
        let attribute = rest.trim_start_matches(is_xml_space);
        let at = body.len() - attribute.len();
        if attribute.is_empty() {
            return None;
        }
        if attribute.len() == rest.len() {
            return Some((TagFault::NoSpace, at));
        }
        let Some(eq) = attribute.find('=') else {
            return Some((TagFault::Other, at));
        };
        let key = attribute[..eq].trim_end_matches(is_xml_space);
        if key.is_empty() || key.contains(is_xml_space) {
            return Some((TagFault::Other, at));
        }
        let quoted = attribute[eq + 1..].trim_start_matches(is_xml_space);
        let Some(quote) = quoted.chars().next().filter(|q| matches!(q, '"' | '\'')) else {
            return Some((TagFault::Other, at));
        };
        let inner = &quoted[1..];
        let Some(close) = inner.find(quote) else {
            return Some((TagFault::Other, at));
        };
        if let Some(less) = inner[..close].find('<') {
            return Some((TagFault::LessThan, body.len() - inner.len() + less));
        }
        rest = &inner[close + 1..];
    }
}

/// What a reference that resolves stands for.
#[cfg(feature = "xml")]
pub(crate) enum Replacement {
    Char(char),
    Entity(&'static str),
}

/// What the reference `&name;` stands for: a character reference to a
/// character of the `Char` production (XML 1.0 section 4.1, WFC Legal
/// Character), or one of the five entities XML predefines (section 4.6).
/// Any other reference is refused with a message that names it. A document
/// can declare more entities in a DOCTYPE, which the reader does not read, so
/// a reference to one is refused rather than dropped (and section 4.1, WFC
/// Entity Declared, makes a document without that declaration not
/// well-formed). The five are named here rather than taken from quick-xml's
/// default resolver, which follows that crate's `escape-html` feature. This
/// one rule serves content and attribute values alike, and the writer's
/// check of inline content.
#[cfg(feature = "xml")]
pub(crate) fn resolve_reference(name: &str) -> std::result::Result<Replacement, String> {
    match BytesRef::new(name).resolve_char_ref() {
        Ok(Some(ch)) if is_xml_char(ch) => Ok(Replacement::Char(ch)),
        Ok(Some(ch)) => Err(format!(
            "a character reference to {}, which XML 1.0 does not allow",
            char_name(ch)
        )),
        Err(_) => Err(format!(
            "the character reference '&{};' names no character XML 1.0 allows",
            bounded(name)
        )),
        Ok(None) => match resolve_xml_entity(name) {
            Some(text) => Ok(Replacement::Entity(text)),
            None => Err(format!(
                "unknown entity '&{};': the reader replaces only the five entities XML predefines",
                bounded(name)
            )),
        },
    }
}

/// A character named by its code point, as `U+0001`.
#[cfg(feature = "xml")]
pub(crate) fn char_name(c: char) -> String {
    format!("U+{:04X}", u32::from(c))
}

/// What keeps a list of extension attributes from being written on one
/// element of an XML document as it is.
pub(crate) enum ExtensionFault {
    /// A name that is not an XML name without a colon, with what is wrong
    /// with it: empty, or the first character that breaks the rule.
    Name(TextFault),
    /// The name `quorum`, which the reader reads as a transition's quorum
    /// and does not keep elsewhere, or a name the element carries twice,
    /// which is not well-formed.
    Unexpected,
}

/// The first extension attribute of `list` that one element cannot carry
/// as written, with its fault; `None` when every one can. The check of the
/// values, free text, is the caller's.
pub(crate) fn extension_fault(list: &[Extension]) -> Option<(&Extension, ExtensionFault)> {
    let mut names: std::collections::HashSet<&str> = std::collections::HashSet::new();
    for extension in list {
        let name = extension.name.as_str();
        let fault = if name.is_empty() {
            Some(TextFault::Empty)
        } else {
            first_non_ncname_char(name).map(TextFault::Character)
        };
        if let Some(fault) = fault {
            return Some((extension, ExtensionFault::Name(fault)));
        }
        if name == "quorum" || !names.insert(name) {
            return Some((extension, ExtensionFault::Unexpected));
        }
    }
    None
}
