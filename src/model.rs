//! Core model types for W3C SCXML statecharts.

/// Action descriptors (raise, send, assign, log, cancel, if, foreach, script, custom).
pub(crate) mod action;
/// Data model declarations.
pub mod datamodel;
mod invoke;
/// State types and iterators.
pub mod state;
/// Statechart root type.
pub mod statechart;
/// Transition types.
pub mod transition;
mod walk;

pub use action::{Action, ActionKind, ElseIf, SendMessage};
#[cfg(feature = "rkyv")]
pub use action::{ArchivedAction, ArchivedActionKind, ArchivedElseIf, ArchivedSendMessage};
pub use datamodel::{DataItem, DataModel, DataValue};
#[cfg(feature = "rkyv")]
pub use invoke::{
    ArchivedContent, ArchivedDoneData, ArchivedInvoke, ArchivedInvokeData, ArchivedInvokeSource,
    ArchivedParam, ArchivedParamValue, ArchivedValueOrExpr,
};
pub use invoke::{
    Content, DoneData, Invoke, InvokeData, InvokeSource, Param, ParamValue, ValueOrExpr,
};
pub use state::{HistoryKind, State, StateKind};
pub use statechart::{Binding, Statechart};
pub use transition::{Transition, TransitionType};
pub use walk::{Visit, Walk};

/// Whether `c` is one of the four characters XML counts as white space:
/// space, tab, line feed and carriage return.
pub(crate) fn is_xml_space(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\r' | '\n')
}

/// The tokens of an XML list attribute (ids, event descriptors): the text
/// split on space, tab, line feed and carriage return, with empty tokens
/// skipped. Other Unicode white space is part of a token.
pub(crate) fn xml_tokens(text: &str) -> impl Iterator<Item = &str> {
    text.split(is_xml_space).filter(|token| !token.is_empty())
}

#[cfg(test)]
mod tests {
    use super::xml_tokens;

    #[test]
    fn xml_tokens_split_on_the_four_xml_characters_only() {
        let tokens: Vec<&str> = xml_tokens(" a\tb\nc\rd  e ").collect();
        assert_eq!(tokens, ["a", "b", "c", "d", "e"]);
        // No-break space, next line and line separator are not XML white
        // space, so a token holding one is kept whole.
        for c in ['\u{a0}', '\u{85}', '\u{2028}'] {
            let text = format!("a{c}b");
            assert_eq!(xml_tokens(&text).collect::<Vec<_>>(), [text.as_str()]);
        }
        assert_eq!(xml_tokens("").count(), 0);
        assert_eq!(xml_tokens(" \t\r\n").count(), 0);
    }
}
