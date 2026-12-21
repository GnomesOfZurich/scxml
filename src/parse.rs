//! Parsers for statechart definition formats (SCXML XML, JSON)
//! and input sanitization for untrusted sources.

/// JSON parser (serde-based).
#[cfg(feature = "json")]
pub mod json;
/// Input sanitization and limits for untrusted statecharts from any source.
#[cfg(any(feature = "xml", feature = "json", feature = "xstate"))]
pub mod sanitize;
/// Where the parts of a chart read from XML stand in the source.
#[cfg(feature = "xml")]
mod span;
/// W3C SCXML XML parser (quick-xml-based).
#[cfg(feature = "xml")]
pub mod xml;
/// The rules of XML 1.0 and of Namespaces in XML 1.0 that the reader and the
/// XML writer share, and the rule of names that validation applies to
/// extension data and to ids.
#[cfg(feature = "validate")]
pub(crate) mod xml_syntax;
