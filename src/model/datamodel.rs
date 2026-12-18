use compact_str::CompactString;
use serde::{Deserialize, Serialize};

/// Data model declarations: variable definitions, not runtime values.
///
/// Maps to `<datamodel>` / `<data>` in W3C SCXML. We store declarations only;
/// no ECMAScript evaluation or runtime data binding.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct DataModel {
    /// Declared data items.
    pub items: Vec<DataItem>,
}

/// A single data declaration.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct DataItem {
    /// Variable identifier (`<data id="...">`).
    pub id: CompactString,

    /// The initial value: the `expr` attribute, the `src` attribute or the
    /// element's inline content, of which a document writes at most one;
    /// `None` when it writes none.
    #[serde(default)]
    pub value: Option<DataValue>,
}

/// Where a data item's initial value comes from: exactly one of `expr`,
/// `src` and the inline content of `<data>`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum DataValue {
    /// The `expr` attribute: an expression the caller evaluates (stored as
    /// written, not evaluated).
    Expr(CompactString),
    /// The `src` attribute: a URI of external data.
    Src(CompactString),
    /// The inline content of the `<data>` element, as written.
    Content(CompactString),
}

impl DataModel {
    /// Create an empty data model.
    pub fn new() -> Self {
        Self { items: Vec::new() }
    }

    /// Add a data item declaration.
    pub fn with_item(mut self, item: DataItem) -> Self {
        self.items.push(item);
        self
    }
}

impl DataItem {
    /// Create a data item with just an id.
    pub fn new(id: impl Into<CompactString>) -> Self {
        Self {
            id: id.into(),
            value: None,
        }
    }

    /// Create a data item with an initial value expression.
    pub fn with_expr(id: impl Into<CompactString>, expr: impl Into<CompactString>) -> Self {
        Self {
            id: id.into(),
            value: Some(DataValue::Expr(expr.into())),
        }
    }
}
