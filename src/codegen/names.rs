//! Deterministic Rust identifiers for state ids, event names and guards: one
//! rule for every namespace, which refuses where it cannot name and never
//! renames.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use compact_str::CompactString;

use super::{CodegenError, Namespace};

/// Identifiers no chart text may give and no override may name: `Self` is a
/// keyword, and `ALL` is the associated constant of every generated enum.
const RESERVED: [&str; 2] = ["Self", "ALL"];

/// `snake_case`, `kebab-case`, dotted and spaced text as `PascalCase`; anything
/// that is not an ASCII letter or digit separates words. A word with no
/// lowercase letter is lowercased after its first letter, so that `IDLE` gives
/// `Idle` and `ORDER_PLACED` gives `OrderPlaced`; a word that holds a lowercase
/// letter keeps its capitals. A leading digit is preceded by `N`.
///
/// `None` when the text holds a character beyond ASCII, whose case the
/// standard library's Unicode tables would decide, when it holds no ASCII
/// letter or digit, or when it gives a reserved identifier (`SELF`, `A_L_L`).
pub(super) fn pascal(text: &str) -> Option<String> {
    if !text.is_ascii() {
        return None;
    }
    let mut out = String::new();
    for part in text
        .split(|c: char| !c.is_ascii_alphanumeric())
        .filter(|p| !p.is_empty())
    {
        let mut chars = part.chars();
        if let Some(first) = chars.next() {
            out.push(first.to_ascii_uppercase());
            if part.bytes().any(|b| b.is_ascii_lowercase()) {
                out.push_str(chars.as_str());
            } else {
                out.push_str(&chars.as_str().to_ascii_lowercase());
            }
        }
    }
    if out.is_empty() {
        return None;
    }
    if out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert(0, 'N');
    }
    (!RESERVED.contains(&out.as_str())).then_some(out)
}

/// Whether `ident` may name a variant of the generated module: an ASCII
/// capital letter, then ASCII letters and digits, and not reserved. That is
/// the form `pascal` gives, so a module with overrides is as lint-clean as
/// one without.
pub(super) fn is_identifier(ident: &str) -> bool {
    let mut bytes = ident.bytes();
    bytes.next().is_some_and(|b| b.is_ascii_uppercase())
        && bytes.all(|b| b.is_ascii_alphanumeric())
        && !RESERVED.contains(&ident)
}

/// The identifier of `text` in `namespace`: the override when one is given,
/// else the text's `PascalCase` form.
pub(super) fn ident(
    namespace: Namespace,
    text: &str,
    over: Option<&str>,
) -> Result<String, CodegenError> {
    match over {
        Some(o) if is_identifier(o) => Ok(o.to_string()),
        Some(o) => Err(CodegenError::InvalidOverride {
            namespace,
            ident: o.into(),
        }),
        None => pascal(text).ok_or_else(|| CodegenError::NoIdentifier {
            namespace,
            text: text.into(),
        }),
    }
}

/// `PascalCase` as `SCREAMING_SNAKE_CASE`.
pub(super) fn screaming(pascal: &str) -> String {
    let mut out = String::new();
    let mut prev: Option<char> = None;
    for c in pascal.chars() {
        let boundary = c.is_ascii_uppercase()
            && prev.is_some_and(|p| p.is_ascii_lowercase() || p.is_ascii_digit());
        if boundary {
            out.push('_');
        }
        out.push(c.to_ascii_uppercase());
        prev = Some(c);
    }
    out
}

/// Hands out the identifiers of one namespace, and refuses a second text
/// that gives an identifier already handed out, naming both texts.
pub(super) struct Namer {
    namespace: Namespace,
    /// Each identifier handed out, with the text it was handed out for.
    taken: BTreeMap<String, CompactString>,
}

impl Namer {
    pub(super) fn new(namespace: Namespace) -> Self {
        Self {
            namespace,
            taken: BTreeMap::new(),
        }
    }

    /// The namespace whose identifiers this hands out.
    pub(super) fn namespace(&self) -> Namespace {
        self.namespace
    }

    /// The identifier of `text`, by [`ident`], refused when another text
    /// holds it.
    pub(super) fn name(&mut self, text: &str, over: Option<&str>) -> Result<String, CodegenError> {
        let ident = ident(self.namespace, text, over)?;
        self.claim(text, ident)
    }

    /// `ident` for `text`, refused when another text holds it.
    pub(super) fn claim(&mut self, text: &str, ident: String) -> Result<String, CodegenError> {
        if let Some(first) = self.taken.get(&ident) {
            return Err(CodegenError::NameCollision {
                namespace: self.namespace,
                ident: ident.as_str().into(),
                first: first.clone(),
                second: text.into(),
            });
        }
        self.taken.insert(ident.clone(), text.into());
        Ok(ident)
    }
}

/// Chart text as the generated module writes it, between the quotes of a
/// string literal and in a comment alike: printable ASCII as itself, except
/// the backslash and the quote, each escaped by a backslash, and the
/// backtick, which is written like every character beyond printable ASCII:
/// as a Rust `\u{..}` escape in lowercase hexadecimal. It reads no table of the
/// standard library, so the bytes are the same on every toolchain, and the
/// result holds no line break, no backtick, which would end a code span of a
/// doc comment, and no character beyond ASCII, such as one that changes the
/// direction of the text around it.
pub(super) fn escaped(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            ' '..='_' | 'a'..='~' => out.push(c),
            _ => {
                let _ = write!(out, "\\u{{{:x}}}", u32::from(c));
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The refusal of `second` after `first` in one namespace.
    fn collision(namespace: Namespace, ident: &str, first: &str, second: &str) -> CodegenError {
        CodegenError::NameCollision {
            namespace,
            ident: ident.into(),
            first: first.into(),
            second: second.into(),
        }
    }

    #[test]
    fn names() {
        let pascal = |text: &str| pascal(text).unwrap_or_default();
        assert_eq!(pascal("all_reviewers.complete"), "AllReviewersComplete");
        assert_eq!(pascal("9lives"), "N9lives");
        assert_eq!(screaming("AllReviewers2Go"), "ALL_REVIEWERS2_GO");
        // Nothing to name, a reserved identifier, a character beyond ASCII.
        for text in ["--", "", "SELF", "A_L_L", "self", "\u{e9}t\u{e9}"] {
            assert_eq!(super::pascal(text), None, "{text:?}");
        }
        assert_eq!(pascal("ALL"), "All");

        // A second text that gives a name already handed out is refused,
        // naming both, in either order: no suffix renames it.
        let mut n = Namer::new(Namespace::State);
        assert_eq!(n.name("a", None), Ok("A".to_string()));
        assert_eq!(
            n.name("A", None),
            Err(collision(Namespace::State, "A", "a", "A"))
        );
        for (first, second, ident) in [
            ("IDLE", "Idle", "Idle"),
            ("Idle", "IDLE", "Idle"),
            ("ORDER_PLACED", "OrderPlaced", "OrderPlaced"),
            ("OrderPlaced", "ORDER_PLACED", "OrderPlaced"),
        ] {
            let mut n = Namer::new(Namespace::State);
            assert_eq!(n.name(first, None), Ok(ident.to_string()));
            assert_eq!(
                n.name(second, None),
                Err(collision(Namespace::State, ident, first, second))
            );
            // An override for one of the two keeps both.
            let mut n = Namer::new(Namespace::State);
            assert_eq!(n.name(first, None), Ok(ident.to_string()));
            assert_eq!(n.name(second, Some("Other")), Ok("Other".to_string()));
        }
        // The entry and exit constants of `ORDER_PLACED` and `OrderPlaced`.
        for namespace in [Namespace::EntryConstant, Namespace::ExitConstant] {
            let mut n = Namer::new(namespace);
            let constant = |text: &str| format!("ENTRY_{}", screaming(&pascal(text)));
            assert_eq!(
                n.claim("ORDER_PLACED", constant("ORDER_PLACED")),
                Ok("ENTRY_ORDER_PLACED".to_string())
            );
            assert_eq!(
                n.claim("OrderPlaced", constant("OrderPlaced")),
                Err(collision(
                    namespace,
                    "ENTRY_ORDER_PLACED",
                    "ORDER_PLACED",
                    "OrderPlaced"
                ))
            );
        }
        // An override that is not an identifier, and the refusal of a text.
        assert_eq!(
            Namer::new(Namespace::Guard).name("ready", Some("ready")),
            Err(CodegenError::InvalidOverride {
                namespace: Namespace::Guard,
                ident: "ready".into()
            })
        );
        assert_eq!(
            Namer::new(Namespace::Event).name("--", None),
            Err(CodegenError::NoIdentifier {
                namespace: Namespace::Event,
                text: "--".into()
            })
        );
    }

    #[test]
    fn an_override_is_an_identifier_of_the_form_pascal_gives() {
        for ok in ["A", "Ready", "NotReady2", "XMLParser", "All"] {
            assert!(is_identifier(ok), "{ok}");
        }
        for refused in [
            "",
            "a",
            "9a",
            "Has_Underscore",
            "Self",
            "ALL",
            "r#Type",
            "\u{c9}t\u{e9}",
        ] {
            assert!(!is_identifier(refused), "{refused}");
        }
    }

    #[test]
    fn the_escape_writes_a_newly_assigned_code_point_escaped() {
        // U+0558, assigned in Unicode 16, which the standard library's
        // `escape_debug` of an older or newer release writes differently.
        assert_eq!(escaped("\u{558}"), "\\u{558}");
        assert_eq!(
            escaped("a`b*/\"\\\r\n\u{2028}\u{202e}\u{e9}"),
            r#"a\u{60}b*/\"\\\u{d}\u{a}\u{2028}\u{202e}\u{e9}"#
        );
        assert_eq!(escaped("plain text, 1 to 9!"), "plain text, 1 to 9!");
    }

    #[test]
    fn pascal_lowercases_the_tail_of_a_word_without_a_lowercase_letter() {
        let pascal = |text: &str| pascal(text).unwrap_or_default();
        assert_eq!(pascal("IDLE"), "Idle");
        assert_eq!(pascal("ORDER_PLACED"), "OrderPlaced");
        assert_eq!(pascal("order.PLACED"), "OrderPlaced");
        assert_eq!(pascal("HTTP2"), "Http2");
        // A word that holds a lowercase letter keeps its capitals.
        assert_eq!(pascal("XMLParser"), "XMLParser");
        assert_eq!(pascal("orderPlaced"), "OrderPlaced");
        assert_eq!(pascal("S1"), "S1");
        assert_eq!(pascal("A"), "A");
        assert_eq!(screaming(&pascal("ORDER_PLACED")), "ORDER_PLACED");
    }

    /// A small deterministic generator (xorshift64*).
    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: usize) -> usize {
            self.0 ^= self.0 >> 12;
            self.0 ^= self.0 << 25;
            self.0 ^= self.0 >> 27;
            let v = self.0.wrapping_mul(0x2545_F491_4F6C_DD1D);
            usize::try_from(v >> 33).unwrap_or(0) % n
        }
    }

    #[test]
    fn distinct_texts_give_distinct_identifiers_or_a_refusal() {
        // Texts drawn over letters of both cases, digits, separators and a
        // character beyond ASCII, so that many pairs fold into one name.
        let alphabet = [
            'a', 'A', 'b', 'B', 'l', 'L', '1', '_', '.', '-', ' ', '\u{e9}',
        ];
        let mut rng = Rng(0x5eed_0001);
        let (mut named, mut collided, mut unnamed) = (0, 0, 0);
        for _ in 0..200 {
            let mut namer = Namer::new(Namespace::Event);
            // Each identifier handed out in this namespace, with its text.
            let mut given: BTreeMap<String, String> = BTreeMap::new();
            let mut seen = std::collections::BTreeSet::new();
            for _ in 0..50 {
                let len = rng.below(6);
                let text: String = (0..len)
                    .map(|_| alphabet[rng.below(alphabet.len())])
                    .collect();
                if !seen.insert(text.clone()) {
                    continue;
                }
                match namer.name(&text, None) {
                    Ok(ident) => {
                        // Its own form, not a renaming, and no other
                        // text's.
                        assert_eq!(Some(ident.clone()), super::pascal(&text), "{text:?}");
                        assert!(is_identifier(&ident), "{ident}");
                        assert_eq!(given.insert(ident, text.clone()), None, "{text:?}");
                        named += 1;
                    }
                    Err(CodegenError::NameCollision {
                        ident,
                        first,
                        second,
                        ..
                    }) => {
                        assert_eq!(second, text.as_str());
                        assert_eq!(
                            given.get(ident.as_str()).map(String::as_str),
                            Some(first.as_str())
                        );
                        assert_eq!(super::pascal(&text).as_deref(), Some(ident.as_str()));
                        collided += 1;
                    }
                    Err(CodegenError::NoIdentifier { text: refused, .. }) => {
                        assert_eq!(refused, text.as_str());
                        assert_eq!(super::pascal(&text), None);
                        unnamed += 1;
                    }
                    Err(other) => panic!("{text:?}: {other}"),
                }
            }
        }
        // Every kind of answer was given.
        assert!(
            named > 100 && collided > 100 && unnamed > 100,
            "{named} {collided} {unnamed}"
        );
    }
}
