//! The values of the send, invoke and cancel elements: attribute pairs,
//! params, content, and a state's invocations.

use compact_str::CompactString;
use serde::{Deserialize, Serialize};

use super::action::Action;

/// A value written as itself, or as an expression the caller evaluates: one
/// of an SCXML attribute pair (`event`/`eventexpr`, `target`/`targetexpr`,
/// `type`/`typeexpr`, `delay`/`delayexpr`, `src`/`srcexpr`,
/// `sendid`/`sendidexpr`, and `id`/`idlocation`), of which a document writes
/// one.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum ValueOrExpr {
    /// The attribute as written (`event`, `target`, `type`, `delay`, `src`,
    /// `sendid`, `id`).
    Value(CompactString),
    /// The expression attribute; for an id, the `idlocation` that receives
    /// the generated id.
    Expr(CompactString),
}

impl ValueOrExpr {
    /// The text written as itself (the `event`, `target`, `type`, `delay`,
    /// `src`, `sendid` or `id` attribute), or `None` for an expression.
    ///
    /// ```
    /// use scxml::model::ValueOrExpr;
    ///
    /// let target = ValueOrExpr::Value("#_parent".into());
    /// assert_eq!(target.value(), Some("#_parent"));
    /// assert_eq!(ValueOrExpr::Expr("dest".into()).value(), None);
    /// ```
    pub fn value(&self) -> Option<&str> {
        match self {
            Self::Value(value) => Some(value.as_str()),
            Self::Expr(_) => None,
        }
    }

    /// The expression attribute the caller evaluates (`eventexpr`,
    /// `targetexpr`, `typeexpr`, `delayexpr`, `srcexpr` or `sendidexpr`), or
    /// for an id the `idlocation`, the location the caller writes the
    /// generated id to; `None` for a text written as itself.
    ///
    /// ```
    /// use scxml::model::ValueOrExpr;
    ///
    /// let target = ValueOrExpr::Expr("dest".into());
    /// assert_eq!(target.expr(), Some("dest"));
    /// assert_eq!(ValueOrExpr::Value("#_parent".into()).expr(), None);
    /// ```
    pub fn expr(&self) -> Option<&str> {
        match self {
            Self::Value(_) => None,
            Self::Expr(expr) => Some(expr.as_str()),
        }
    }
}

/// A `<param>` of a send, an invoke or done data.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(deny_unknown_fields)]
pub struct Param {
    /// The `name` of the param: the key it is sent under.
    pub name: CompactString,
    /// Where its value comes from.
    pub value: ParamValue,
}

/// The value of a `<param>`: exactly one of `expr` and `location`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum ParamValue {
    /// The `expr` attribute: an expression the caller evaluates.
    Expr(CompactString),
    /// The `location` attribute: a location in the data model.
    Location(CompactString),
}

/// An expression or inline text, never both: the `expr` attribute or the
/// children of a `<content>`, and the `expr` or the children of an
/// `<assign>`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum Content {
    /// The `expr` attribute: an expression the caller evaluates.
    Expr(CompactString),
    /// The children of the element, as written.
    Inline(CompactString),
}

/// Where an invocation's definition comes from: a `src` pair or a
/// `<content>` child, never both.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum InvokeSource {
    /// The `src` or `srcexpr` attribute.
    Src(ValueOrExpr),
    /// A `<content>` child.
    Content(Content),
}

/// The data an invocation passes: a `namelist` or `<param>` children, never
/// both. The default, no params, passes none.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum InvokeData {
    /// The `namelist` attribute, split on XML white space.
    Namelist(Vec<CompactString>),
    /// The `<param>` children.
    Params(Vec<Param>),
}

impl Default for InvokeData {
    /// No params: the invocation passes no data.
    fn default() -> Self {
        Self::Params(Vec::new())
    }
}

/// The `<donedata>` of a final state: `<content>` or `<param>` children,
/// never both. The default, no params, means the state has no `<donedata>`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[serde(rename_all = "snake_case")]
pub enum DoneData {
    /// The `<param>` children; none means no `<donedata>`.
    Params(Vec<Param>),
    /// A `<content>` child.
    Content(Content),
}

impl Default for DoneData {
    /// No params: the state has no `<donedata>`.
    fn default() -> Self {
        Self::Params(Vec::new())
    }
}

/// An `<invoke>` of a state: a description of an invocation the caller may
/// start while the state is active. The crate never starts one.
#[derive(Debug, Clone, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[cfg_attr(
    feature = "rkyv",
    derive(rkyv::Archive, rkyv::Serialize, rkyv::Deserialize)
)]
#[cfg_attr(
    feature = "rkyv",
    rkyv(
        serialize_bounds(__S: rkyv::ser::Writer + rkyv::ser::Allocator, <__S as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source),
        deserialize_bounds(__D::Error: rkyv::rancor::Source),
        bytecheck(bounds(
            __C: rkyv::validation::ArchiveContext,
            <__C as rkyv::rancor::Fallible>::Error: rkyv::rancor::Source,
        )),
    )
)]
#[serde(deny_unknown_fields)]
pub struct Invoke {
    /// The `id` pair: the invocation's id, or the location that receives
    /// the generated one.
    pub id: Option<ValueOrExpr>,
    /// The `type` pair.
    pub invoke_type: Option<ValueOrExpr>,
    /// The `src` pair or the `<content>` child.
    pub source: Option<InvokeSource>,
    /// The `autoforward` attribute: whether the caller forwards external
    /// events to the invocation.
    #[serde(default)]
    pub autoforward: bool,
    /// The `namelist` or the `<param>` children.
    #[serde(default)]
    pub data: InvokeData,
    /// The `<finalize>` content; an empty `<finalize>` reads as none.
    #[serde(default)]
    #[cfg_attr(feature = "rkyv", rkyv(omit_bounds))]
    pub finalize: Vec<Action>,
}

impl Invoke {
    /// Every field empty: the same as `Invoke::default()`.
    pub fn new() -> Self {
        Self::default()
    }
}

#[cfg(test)]
mod tests {
    use super::ValueOrExpr;

    #[test]
    fn value_and_expr_read_only_their_own_arm() {
        let value = ValueOrExpr::Value("done".into());
        assert_eq!(value.value(), Some("done"));
        assert_eq!(value.expr(), None);
        let expr = ValueOrExpr::Expr("'step.' + n".into());
        assert_eq!(expr.value(), None);
        assert_eq!(expr.expr(), Some("'step.' + n"));
    }
}
