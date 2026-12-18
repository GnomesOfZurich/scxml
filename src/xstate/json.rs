//! The importer's JSON tree, and the reader that builds it from a text.
//!
//! The reader keeps the nesting of arrays and objects in a stack of its own,
//! so a text costs no call depth for its nesting. It reads the structure
//! itself and hands each string to `serde_json::from_str::<String>` and each
//! number to `serde_json::Number::from_str`, so serde_json's grammar of
//! scalars stays the one grammar. It refuses a key repeated in one object.

use std::collections::HashSet;
use std::str::FromStr;

use serde::de::Error as _;

use crate::error::bounded;

/// A JSON value whose objects keep their keys in the order read.
#[derive(Debug, PartialEq)]
pub(crate) enum Json {
    Null,
    Bool(bool),
    Number(serde_json::Number),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

/// The entries of an object, in the order read.
pub(crate) type Object = [(String, Json)];

/// Dropping a tree takes it apart with a stack of its own, so its depth
/// costs no call depth.
impl Drop for Json {
    fn drop(&mut self) {
        let mut stack: Vec<Json> = Vec::new();
        take_children(self, &mut stack);
        while let Some(mut value) = stack.pop() {
            take_children(&mut value, &mut stack);
        }
    }
}

fn take_children(value: &mut Json, stack: &mut Vec<Json>) {
    match value {
        Json::Array(items) => stack.append(items),
        Json::Object(entries) => stack.extend(std::mem::take(entries).into_iter().map(|(_, v)| v)),
        _ => {}
    }
}

/// The number serde_json hands over as a map, when it is built with
/// `arbitrary_precision` (`on`): one entry under [`NUMBER_TOKEN`] holding the
/// number's text.
pub(crate) fn number_from_map(entries: &[(String, Json)], on: bool) -> Option<Json> {
    match entries {
        [(key, Json::String(text))] if on && key == NUMBER_TOKEN => {
            text.parse::<serde_json::Number>().ok().map(Json::Number)
        }
        _ => None,
    }
}

/// The key under which serde_json hands over a number it keeps as text.
pub(crate) const NUMBER_TOKEN: &str = "$serde_json::private::Number";

/// Whether serde_json is built with `arbitrary_precision`: only then does it
/// keep the digits of a number too large for a u64 when it writes it again.
pub(crate) fn arbitrary_precision() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        const DIGITS: &str = "100000000000000000000000000000";
        serde_json::from_str::<serde_json::Value>(DIGITS)
            .map(|value| value.to_string())
            .is_ok_and(|text| text == DIGITS)
    })
}

impl Json {
    /// The tree of `value`, which is taken apart on the way with a stack of
    /// its own, so neither the reading nor the drop of `value` recurses, and
    /// the deepest nesting of its arrays and objects (1 for a top-level
    /// array or object, 0 for a scalar).
    pub(crate) fn from_value(value: serde_json::Value) -> (Json, usize) {
        enum Open {
            Array(Vec<Json>, std::vec::IntoIter<serde_json::Value>),
            Object(Vec<(String, Json)>, serde_json::map::IntoIter),
        }
        struct Frame {
            key: Option<String>,
            open: Open,
        }
        type Scalar = (Option<String>, Json);
        fn open(
            key: Option<String>,
            value: serde_json::Value,
        ) -> std::result::Result<Frame, Scalar> {
            use serde_json::Value as V;
            match value {
                V::Null => Err((key, Json::Null)),
                V::Bool(b) => Err((key, Json::Bool(b))),
                V::Number(n) => Err((key, Json::Number(n))),
                V::String(s) => Err((key, Json::String(s))),
                V::Array(items) => Ok(Frame {
                    key,
                    open: Open::Array(Vec::with_capacity(items.len()), items.into_iter()),
                }),
                V::Object(map) => Ok(Frame {
                    key,
                    open: Open::Object(Vec::with_capacity(map.len()), map.into_iter()),
                }),
            }
        }
        fn attach(frame: &mut Frame, key: Option<String>, value: Json) {
            match &mut frame.open {
                Open::Array(out, _) => out.push(value),
                Open::Object(out, _) => out.push((key.unwrap_or_default(), value)),
            }
        }

        let mut stack = match open(None, value) {
            Ok(frame) => vec![frame],
            Err((_, scalar)) => return (scalar, 0),
        };
        let mut deepest = 1;
        while let Some(top) = stack.last_mut() {
            let next = match &mut top.open {
                Open::Array(_, items) => items.next().map(|v| (None, v)),
                Open::Object(_, entries) => entries.next().map(|(k, v)| (Some(k), v)),
            };
            if let Some((key, value)) = next {
                match open(key, value) {
                    Ok(frame) => {
                        stack.push(frame);
                        deepest = deepest.max(stack.len());
                    }
                    Err((key, scalar)) => attach(top, key, scalar),
                }
                continue;
            }
            let Some(frame) = stack.pop() else {
                break;
            };
            let value = match frame.open {
                Open::Array(out, _) => Json::Array(out),
                Open::Object(out, _) => Json::Object(out),
            };
            match stack.last_mut() {
                Some(parent) => attach(parent, frame.key, value),
                None => return (value, deepest),
            }
        }
        (Json::Null, deepest)
    }

    /// Whether the value holds nothing: null, an empty array or an empty
    /// object.
    pub(crate) fn is_empty(&self) -> bool {
        match self {
            Json::Null => true,
            Json::Array(items) => items.is_empty(),
            Json::Object(entries) => entries.is_empty(),
            _ => false,
        }
    }

    /// The compact JSON text of the value, with the keys of each object in
    /// their order. The walk keeps its own stack.
    pub(crate) fn text(&self) -> String {
        enum Item<'a> {
            Value(&'a Json),
            Key(&'a str),
            Text(&'static str),
        }
        let mut out = String::new();
        let mut stack = vec![Item::Value(self)];
        while let Some(item) = stack.pop() {
            match item {
                Item::Text(text) => out.push_str(text),
                Item::Key(key) => {
                    write_string(&mut out, key);
                    out.push(':');
                }
                Item::Value(Json::Null) => out.push_str("null"),
                Item::Value(Json::Bool(b)) => out.push_str(if *b { "true" } else { "false" }),
                Item::Value(Json::Number(n)) => out.push_str(&n.to_string()),
                Item::Value(Json::String(s)) => write_string(&mut out, s),
                Item::Value(Json::Array(items)) => {
                    out.push('[');
                    stack.push(Item::Text("]"));
                    for (i, item) in items.iter().enumerate().rev() {
                        stack.push(Item::Value(item));
                        if i > 0 {
                            stack.push(Item::Text(","));
                        }
                    }
                }
                Item::Value(Json::Object(entries)) => {
                    out.push('{');
                    stack.push(Item::Text("}"));
                    for (i, (key, value)) in entries.iter().enumerate().rev() {
                        stack.push(Item::Value(value));
                        stack.push(Item::Key(key));
                        if i > 0 {
                            stack.push(Item::Text(","));
                        }
                    }
                }
            }
        }
        out
    }

    /// The value as a `serde_json::Value`, built from the tree, so an object
    /// keeps every key as read. When a crate of the build turns on
    /// serde_json's `raw_value` feature, serde_json's own reading of a text
    /// replaces an object whose one key is `$serde_json::private::RawValue`
    /// with the value of the JSON text its string holds, and refuses the
    /// object when that string is no JSON text. The walk keeps its own stack.
    pub(crate) fn to_value(&self) -> serde_json::Value {
        use serde_json::{Map, Value};
        /// An array or an object being built, the children still to take,
        /// and for an object the key of the child taken last.
        enum Open<'a> {
            Array(Vec<Value>, std::slice::Iter<'a, Json>),
            Object(
                Map<String, Value>,
                std::slice::Iter<'a, (String, Json)>,
                &'a str,
            ),
        }
        let mut stack: Vec<Open<'_>> = Vec::new();
        let mut next = self;
        loop {
            let mut done = match next {
                Json::Null => Some(Value::Null),
                Json::Bool(b) => Some(Value::Bool(*b)),
                Json::Number(n) => Some(Value::Number(n.clone())),
                Json::String(s) => Some(Value::String(s.clone())),
                Json::Array(items) => {
                    stack.push(Open::Array(Vec::with_capacity(items.len()), items.iter()));
                    None
                }
                Json::Object(entries) => {
                    stack.push(Open::Object(Map::new(), entries.iter(), ""));
                    None
                }
            };
            loop {
                let Some(top) = stack.last_mut() else {
                    return done.unwrap_or(Value::Null);
                };
                if let Some(value) = done.take() {
                    match &mut *top {
                        Open::Array(out, _) => out.push(value),
                        Open::Object(out, _, key) => {
                            out.insert((*key).to_string(), value);
                        }
                    }
                }
                let child = match &mut *top {
                    Open::Array(_, items) => items.next(),
                    Open::Object(_, entries, key) => entries.next().map(|(k, v)| {
                        *key = k.as_str();
                        v
                    }),
                };
                if let Some(child) = child {
                    next = child;
                    break;
                }
                done = stack.pop().map(|open| match open {
                    Open::Array(out, _) => Value::Array(out),
                    Open::Object(out, _, _) => Value::Object(out),
                });
            }
        }
    }
}

fn write_string(out: &mut String, text: &str) {
    out.push_str(&serde_json::Value::String(text.to_string()).to_string());
}

/// The deepest nesting of arrays and objects in `text`, read as JSON, past
/// `bound`: the first level over it, or `None` when the text stays within
/// it. The scan counts brackets outside strings with a counter; it does not
/// check the JSON, which the reader does next.
pub(crate) fn nesting_past(text: &str, bound: usize) -> Option<usize> {
    let mut depth = 0usize;
    let mut in_string = false;
    let mut escaped = false;
    for b in text.bytes() {
        if in_string {
            if escaped {
                escaped = false;
            } else if b == b'\\' {
                escaped = true;
            } else if b == b'"' {
                in_string = false;
            }
            continue;
        }
        match b {
            b'"' => in_string = true,
            b'{' | b'[' => {
                depth += 1;
                if depth > bound {
                    return Some(depth);
                }
            }
            b'}' | b']' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    None
}

/// An array or an object the reader is inside.
enum Open {
    Array(Vec<Json>),
    /// The entries so far, the keys seen, and the key whose value comes next.
    Object(Vec<(String, Json)>, HashSet<String>, Option<String>),
}

/// What the reader expects next inside the innermost open value.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Want {
    /// A value, or the end of an empty array.
    FirstItem,
    /// A value after a comma.
    Item,
    /// A comma or the end of the array.
    AfterItem,
    /// A key, or the end of an empty object.
    FirstKey,
    /// A key after a comma.
    Key,
    /// The colon after a key.
    Colon,
    /// The value of a key.
    Value,
    /// A comma or the end of the object.
    AfterValue,
}

/// Read `text` as one JSON value.
///
/// Accepts exactly the texts `serde_json::from_str::<serde_json::Value>`
/// accepts, but for a key repeated in one object, which it refuses, and
/// for an object whose one key is `$serde_json::private::RawValue`, which
/// it reads as an object like any other where serde_json, when a crate of
/// the build turns on its `raw_value` feature, reads the string as a JSON
/// text of its own or refuses it. It gives the keys of each object in their
/// order. Every refusal is a
/// `serde_json` error built with its message and the line and column of the
/// byte where the text stops being JSON.
pub(crate) fn read(text: &str) -> Result<Json, serde_json::Error> {
    let bytes = text.as_bytes();
    let mut at = 0usize;
    let mut stack: Vec<Open> = Vec::new();
    let mut want = Want::Value;
    let fail = |why: &str, at: usize| -> serde_json::Error {
        let (line, column) = position(text, at);
        serde_json::Error::custom(format!("{why} at line {line} column {column}"))
    };
    loop {
        while at < bytes.len() && matches!(bytes[at], b' ' | b'\t' | b'\n' | b'\r') {
            at += 1;
        }
        // The value read at this step, when one ends here.
        let value: Json = match (want, bytes.get(at).copied()) {
            (_, None) => return Err(fail("EOF while parsing", at)),
            (Want::FirstItem, Some(b']')) | (Want::AfterItem, Some(b']')) => {
                at += 1;
                match stack.pop() {
                    Some(Open::Array(items)) => Json::Array(items),
                    _ => return Err(fail("a misplaced ]", at - 1)),
                }
            }
            (Want::FirstKey, Some(b'}')) | (Want::AfterValue, Some(b'}')) => {
                at += 1;
                match stack.pop() {
                    Some(Open::Object(entries, _, _)) => {
                        number_from_map(&entries, arbitrary_precision())
                            .unwrap_or(Json::Object(entries))
                    }
                    _ => return Err(fail("a misplaced }", at - 1)),
                }
            }
            (Want::AfterItem, Some(b',')) => {
                at += 1;
                want = Want::Item;
                continue;
            }
            (Want::AfterValue, Some(b',')) => {
                at += 1;
                want = Want::Key;
                continue;
            }
            (Want::AfterItem, Some(_)) => return Err(fail("expected , or ]", at)),
            (Want::AfterValue, Some(_)) => return Err(fail("expected , or }", at)),
            (Want::Colon, Some(b':')) => {
                at += 1;
                want = Want::Value;
                continue;
            }
            (Want::Colon, Some(_)) => return Err(fail("expected :", at)),
            (Want::Item, Some(b']')) | (Want::Key, Some(b'}')) => {
                return Err(fail("trailing comma", at));
            }
            (Want::FirstKey | Want::Key, Some(b'"')) => {
                let (key, end) = string(text, at).map_err(|_| fail("an invalid string", at))?;
                let Some(Open::Object(_, seen, next)) = stack.last_mut() else {
                    return Err(fail("a key outside an object", at));
                };
                if !seen.insert(key.clone()) {
                    return Err(fail(
                        &format!(
                            "a key repeated in one JSON object: the key \"{}\" is repeated",
                            bounded(&key)
                        ),
                        at,
                    ));
                }
                *next = Some(key);
                at = end;
                want = Want::Colon;
                continue;
            }
            (Want::FirstKey | Want::Key, Some(_)) => {
                return Err(fail("a key must be a string", at));
            }
            (Want::Value | Want::FirstItem | Want::Item, Some(b)) => match b {
                b'{' => {
                    at += 1;
                    stack.push(Open::Object(Vec::new(), HashSet::new(), None));
                    want = Want::FirstKey;
                    continue;
                }
                b'[' => {
                    at += 1;
                    stack.push(Open::Array(Vec::new()));
                    want = Want::FirstItem;
                    continue;
                }
                b'"' => {
                    let (value, end) =
                        string(text, at).map_err(|_| fail("an invalid string", at))?;
                    at = end;
                    Json::String(value)
                }
                b't' if bytes[at..].starts_with(b"true") => {
                    at += 4;
                    Json::Bool(true)
                }
                b'f' if bytes[at..].starts_with(b"false") => {
                    at += 5;
                    Json::Bool(false)
                }
                b'n' if bytes[at..].starts_with(b"null") => {
                    at += 4;
                    Json::Null
                }
                b'-' | b'0'..=b'9' => {
                    let end = bytes[at..]
                        .iter()
                        .position(|b| !matches!(b, b'0'..=b'9' | b'-' | b'+' | b'.' | b'e' | b'E'))
                        .map_or(bytes.len(), |n| at + n);
                    let number = serde_json::Number::from_str(&text[at..end])
                        .map_err(|_| fail("an invalid number", at))?;
                    at = end;
                    Json::Number(number)
                }
                _ => return Err(fail("expected a value", at)),
            },
        };
        // A value ended: hand it to the open array or object, or end the
        // text.
        match stack.last_mut() {
            None => {
                while at < bytes.len() && matches!(bytes[at], b' ' | b'\t' | b'\n' | b'\r') {
                    at += 1;
                }
                if at < bytes.len() {
                    return Err(fail("trailing characters", at));
                }
                return Ok(value);
            }
            Some(Open::Array(items)) => {
                items.push(value);
                want = Want::AfterItem;
            }
            Some(Open::Object(entries, _, next)) => {
                let key = next.take().unwrap_or_default();
                entries.push((key, value));
                want = Want::AfterValue;
            }
        }
    }
}

/// The string that starts at the `"` at byte `at`, and the byte after its
/// closing quote. serde_json reads the string's text, its escapes included.
fn string(text: &str, at: usize) -> Result<(String, usize), serde_json::Error> {
    let bytes = text.as_bytes();
    let mut end = at + 1;
    while end < bytes.len() {
        match bytes[end] {
            b'\\' => end += 2,
            b'"' => {
                let value = serde_json::from_str::<String>(&text[at..=end])?;
                return Ok((value, end + 1));
            }
            _ => end += 1,
        }
    }
    Err(serde_json::Error::custom("EOF while parsing a string"))
}

/// The line and the column, from 1, of byte `at` of `text`.
fn position(text: &str, at: usize) -> (usize, usize) {
    let before = &text.as_bytes()[..at.min(text.len())];
    let line = before.iter().filter(|b| **b == b'\n').count() + 1;
    let start = before
        .iter()
        .rposition(|b| *b == b'\n')
        .map_or(0, |n| n + 1);
    let column = text
        .get(start..at.min(text.len()))
        .map_or(at - start, |s| s.chars().count())
        + 1;
    (line, column)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;
    use serde::de::{Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};

    /// The reference reader: serde_json through a visitor that keeps the
    /// keys in order and refuses a repeated key.
    struct Reference(Json);

    impl<'de> Deserialize<'de> for Reference {
        fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
            deserializer
                .deserialize_any(ReferenceVisitor)
                .map(Reference)
        }
    }

    struct ReferenceVisitor;

    impl<'de> Visitor<'de> for ReferenceVisitor {
        type Value = Json;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a JSON value")
        }
        fn visit_bool<E>(self, v: bool) -> Result<Json, E> {
            Ok(Json::Bool(v))
        }
        fn visit_i64<E>(self, v: i64) -> Result<Json, E> {
            Ok(Json::Number(v.into()))
        }
        fn visit_u64<E>(self, v: u64) -> Result<Json, E> {
            Ok(Json::Number(v.into()))
        }
        fn visit_f64<E>(self, v: f64) -> Result<Json, E> {
            Ok(serde_json::Number::from_f64(v).map_or(Json::Null, Json::Number))
        }
        fn visit_str<E>(self, v: &str) -> Result<Json, E> {
            Ok(Json::String(v.to_string()))
        }
        fn visit_string<E>(self, v: String) -> Result<Json, E> {
            Ok(Json::String(v))
        }
        fn visit_unit<E>(self) -> Result<Json, E> {
            Ok(Json::Null)
        }
        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Json, A::Error> {
            let mut items = Vec::new();
            while let Some(Reference(item)) = seq.next_element::<Reference>()? {
                items.push(item);
            }
            Ok(Json::Array(items))
        }
        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Json, A::Error> {
            let mut entries: Vec<(String, Json)> = Vec::new();
            let mut seen: HashSet<String> = HashSet::new();
            while let Some(key) = map.next_key::<String>()? {
                if !seen.insert(key.clone()) {
                    return Err(serde::de::Error::custom("a repeated key"));
                }
                let Reference(value) = map.next_value::<Reference>()?;
                entries.push((key, value));
            }
            Ok(number_from_map(&entries, arbitrary_precision()).unwrap_or(Json::Object(entries)))
        }
    }

    /// JSON texts, valid ones and ones broken in the ways a text breaks.
    fn texts() -> impl Strategy<Value = String> {
        let scalar = prop_oneof![
            Just("null".to_string()),
            Just("true".to_string()),
            Just("false".to_string()),
            Just("tru".to_string()),
            Just("nul".to_string()),
            any::<i64>().prop_map(|n| n.to_string()),
            any::<u64>().prop_map(|n| n.to_string()),
            any::<f64>().prop_map(|n| n.to_string()),
            Just("18446744073709551616".to_string()),
            Just("1e400".to_string()),
            Just("-0".to_string()),
            Just("01".to_string()),
            Just("1.".to_string()),
            Just(".5".to_string()),
            Just("1e".to_string()),
            Just("-".to_string()),
            Just("+1".to_string()),
            Just("1.5e-3".to_string()),
            "[a-z\\\\\"/ \u{e9}\u{1f600}]{0,6}"
                .prop_map(|s| serde_json::Value::String(s).to_string()),
            Just(r#""é\n\t\"""#.to_string()),
            Just(r#""😀""#.to_string()),
            Just(r#""\ud83d""#.to_string()),
            Just(r#""\x""#.to_string()),
            Just("\"a\u{1}b\"".to_string()),
            Just("\"open".to_string()),
        ];
        scalar.prop_recursive(6, 64, 5, |inner| {
            prop_oneof![
                prop::collection::vec(inner.clone(), 0..5)
                    .prop_map(|items| format!("[{}]", items.join(","))),
                prop::collection::vec(("[a-c]{1,2}", inner.clone()), 0..5).prop_map(|entries| {
                    let body: Vec<String> = entries
                        .into_iter()
                        .map(|(k, v)| format!("\"{k}\" : {v}"))
                        .collect();
                    format!("{{ {} }}", body.join(" , "))
                }),
                inner.clone().prop_map(|v| format!("[{v},]")),
                inner.clone().prop_map(|v| format!("{{\"k\":{v},}}")),
                inner.clone().prop_map(|v| format!("{{\"k\" {v}}}")),
                inner.clone().prop_map(|v| format!("[{v} {v}]")),
                inner.clone().prop_map(|v| format!(" \n{v}\t\r ")),
                inner.clone().prop_map(|v| format!("{v} x")),
                inner.clone().prop_map(|v| format!("{{1:{v}}}")),
                inner.prop_map(|v| v.chars().take(v.chars().count() / 2).collect::<String>()),
            ]
        })
    }

    proptest! {
        #![proptest_config(ProptestConfig { cases: 2_000, ..ProptestConfig::default() })]

        #[test]
        fn the_reader_agrees_with_serde_json(text in texts()) {
            let ours = read(&text);
            let reference = serde_json::from_str::<Reference>(&text).map(|Reference(tree)| tree);
            match (&ours, &reference) {
                (Ok(a), Ok(b)) => prop_assert_eq!(a, b),
                (Err(_), Err(_)) => {}
                _ => prop_assert!(false, "{:?} against {:?} for {}", ours, reference, text),
            }
            // serde_json's own value takes a repeated key as the last one;
            // otherwise it accepts what both readers of the bridge accept.
            let value = serde_json::from_str::<serde_json::Value>(&text);
            if reference.is_ok() {
                prop_assert!(value.is_ok(), "{}", text);
            }
            if ours.is_err() && value.is_ok() {
                prop_assert!(reference.is_err(), "{}", text);
            }
        }
    }

    #[test]
    fn a_repeated_key_and_broken_texts_are_refused_with_their_place() {
        let err = read("{\n  \"a\": 1,\n  \"a\": 2\n}")
            .unwrap_err()
            .to_string();
        assert!(err.contains("repeated"), "{err}");
        assert!(err.contains("line 3 column 3"), "{err}");
        for text in [
            "",
            " ",
            "{",
            "[1,]",
            "{\"a\":1,}",
            "[1 2]",
            "nul",
            "1 x",
            "{1:2}",
            "\"a",
        ] {
            assert!(read(text).is_err(), "{text}");
        }
        assert_eq!(
            read(" [true, null] ").unwrap(),
            Json::Array(vec![Json::Bool(true), Json::Null])
        );
    }

    #[test]
    fn the_reader_reads_a_deep_text_on_a_small_stack() {
        let text = format!("{}{}", "[".repeat(100_000), "]".repeat(100_000));
        let read = std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(move || read(&text).map(|tree| tree.text().len()))
            .expect("a thread")
            .join()
            .expect("the reader returns on a small stack");
        assert_eq!(read.unwrap(), 200_000);
    }
}
