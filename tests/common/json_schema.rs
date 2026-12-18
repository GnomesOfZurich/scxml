//! A validator for the subset of JSON Schema that
//! `schema/resolved-chart.layout-1.schema.json` uses, shared by the test files that
//! check the IR's JSON against it.

use std::cell::Cell;
use std::cmp::Ordering;

use serde_json::{Number, Value};

thread_local! {
    /// The calls of [`check`] on this thread: one per node of the document
    /// checked against one part of the schema.
    static VISITS: Cell<u64> = const { Cell::new(0) };
}

/// The keywords the validator knows. A schema that uses another one is a
/// fault of the validator, which panics rather than pass over the keyword.
const KEYWORDS: &[&str] = &[
    "$schema",
    "$id",
    "title",
    "description",
    "$defs",
    "$ref",
    "type",
    "enum",
    "const",
    "oneOf",
    "properties",
    "required",
    "additionalProperties",
    "items",
    "prefixItems",
    "minItems",
    "maxItems",
    "minimum",
    "maximum",
    "pattern",
];

/// The schema a local `$ref` such as `#/$defs/index` names.
pub fn resolve_ref<'a>(root: &'a Value, r: &str) -> &'a Value {
    let mut cur = root;
    for part in r.strip_prefix("#/").expect("local ref").split('/') {
        cur = &cur[part];
    }
    assert!(!cur.is_null(), "dangling ref {r}");
    cur
}

/// Whether `v` is of the JSON Schema type `t`.
pub fn type_ok(t: &str, v: &Value) -> bool {
    match t {
        "string" => v.is_string(),
        "null" => v.is_null(),
        "array" => v.is_array(),
        "object" => v.is_object(),
        "boolean" => v.is_boolean(),
        "integer" => v.is_u64() || v.is_i64(),
        other => panic!("validator does not know type {other}"),
    }
}

/// Whether the string `s` matches `pattern`. Only the patterns the schema
/// uses are known.
fn pattern_ok(pattern: &str, s: &str) -> bool {
    match pattern {
        "^[0-9a-f]{64}$" => {
            s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
        }
        other => panic!("validator does not know pattern {other}"),
    }
}

/// An integer as written, unsigned or signed, in a type that holds both.
fn integer(n: &Number) -> Option<i128> {
    n.as_u64()
        .map(i128::from)
        .or_else(|| n.as_i64().map(i128::from))
}

/// How the number `v` compares with the number `bound`: exactly when both are
/// integers, whether written unsigned or signed, and as floats otherwise.
/// `None` when either is not a number.
fn compare(v: &Value, bound: &Value) -> Option<Ordering> {
    let (Value::Number(v), Value::Number(bound)) = (v, bound) else {
        return None;
    };
    match (integer(v), integer(bound)) {
        (Some(v), Some(bound)) => Some(v.cmp(&bound)),
        _ => v.as_f64()?.partial_cmp(&bound.as_f64()?),
    }
}

/// Check `v` against `schema`, a part of the schema `root`, and push one
/// line per fault onto `errs`, each starting with `at`, the JSON path of `v`.
/// The keywords are those of [`KEYWORDS`]; `minimum` and `maximum` compare
/// the number as written. `additionalProperties` refuses each property
/// `properties` does not list when it is `false`, and checks each against it
/// when it is a schema.
pub fn check(root: &Value, schema: &Value, v: &Value, at: &str, errs: &mut Vec<String>) {
    VISITS.with(|n| n.set(n.get() + 1));
    if let Some(keys) = schema.as_object() {
        for key in keys.keys() {
            assert!(
                KEYWORDS.contains(&key.as_str()),
                "validator does not know keyword {key}"
            );
        }
    }
    if let Some(r) = schema.get("$ref").and_then(Value::as_str) {
        return check(root, resolve_ref(root, r), v, at, errs);
    }
    if let Some(t) = schema.get("type") {
        let ok = match t {
            Value::String(s) => type_ok(s, v),
            Value::Array(ts) => ts
                .iter()
                .any(|t| type_ok(t.as_str().expect("type name"), v)),
            _ => panic!("bad type keyword"),
        };
        if !ok {
            errs.push(format!("{at}: type {t} does not accept {v}"));
            return;
        }
    }
    if schema
        .get("enum")
        .and_then(Value::as_array)
        .is_some_and(|e| !e.contains(v))
    {
        errs.push(format!("{at}: {v} not in enum"));
    }
    if schema.get("const").is_some_and(|c| c != v) {
        errs.push(format!("{at}: {v} is not the required constant"));
    }
    let below = schema
        .get("minimum")
        .filter(|min| compare(v, min) == Some(Ordering::Less));
    if let Some(min) = below {
        errs.push(format!("{at}: {v} below minimum {min}"));
    }
    let above = schema
        .get("maximum")
        .filter(|max| compare(v, max) == Some(Ordering::Greater));
    if let Some(max) = above {
        errs.push(format!("{at}: {v} above maximum {max}"));
    }
    let unmatched = schema
        .get("pattern")
        .and_then(Value::as_str)
        .filter(|pattern| v.as_str().is_some_and(|s| !pattern_ok(pattern, s)));
    if let Some(pattern) = unmatched {
        errs.push(format!("{at}: {v} does not match {pattern}"));
    }
    if let Some(branches) = schema.get("oneOf").and_then(Value::as_array) {
        // A branch that fails the shallow test fails in full too, so only
        // the branches that pass it are checked in full: the work stays
        // linear in the nesting, and the verdict is the same.
        let passing = branches
            .iter()
            .filter(|b| shallow(root, b, v))
            .filter(|b| {
                let mut sub = Vec::new();
                check(root, b, v, at, &mut sub);
                sub.is_empty()
            })
            .count();
        if passing != 1 {
            errs.push(format!("{at}: {passing} oneOf branches accept {v}"));
        }
    }
    if let Some(obj) = v.as_object() {
        let props = schema.get("properties").and_then(Value::as_object);
        for req in schema
            .get("required")
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
        {
            let k = req.as_str().expect("required name");
            if !obj.contains_key(k) {
                errs.push(format!("{at}: missing required `{k}`"));
            }
        }
        for (k, child) in obj {
            match (
                props.and_then(|p| p.get(k)),
                schema.get("additionalProperties"),
            ) {
                (Some(s), _) => check(root, s, child, &format!("{at}/{k}"), errs),
                (None, Some(Value::Bool(false))) => {
                    errs.push(format!("{at}: unexpected property `{k}`"));
                }
                (None, Some(extra @ Value::Object(_))) => {
                    check(root, extra, child, &format!("{at}/{k}"), errs);
                }
                (None, _) => {}
            }
        }
    }
    if let Some(arr) = v.as_array() {
        let too_few = schema
            .get("minItems")
            .and_then(Value::as_u64)
            .filter(|n| (arr.len() as u64) < *n);
        if let Some(n) = too_few {
            errs.push(format!("{at}: fewer than {n} items"));
        }
        let too_many = schema
            .get("maxItems")
            .and_then(Value::as_u64)
            .filter(|n| (arr.len() as u64) > *n);
        if let Some(n) = too_many {
            errs.push(format!("{at}: more than {n} items"));
        }
        let prefix = schema.get("prefixItems").and_then(Value::as_array);
        for (i, item) in arr.iter().enumerate() {
            let s = prefix
                .and_then(|p| p.get(i))
                .or_else(|| schema.get("items"));
            if let Some(s) = s {
                check(root, s, item, &format!("{at}/{i}"), errs);
            }
        }
    }
}

/// Whether `v` passes the tests of `schema` that look at `v` alone, not at
/// its members' members: its `type`, its `const`, its `required` keys, and
/// the `const` of each of its properties it holds. Each of these is a test
/// [`check`] applies too, so a value that fails one here fails in full.
fn shallow(root: &Value, schema: &Value, v: &Value) -> bool {
    if let Some(r) = schema.get("$ref").and_then(Value::as_str) {
        return shallow(root, resolve_ref(root, r), v);
    }
    let typed = match schema.get("type") {
        None => true,
        Some(Value::String(t)) => type_ok(t, v),
        Some(Value::Array(ts)) => ts.iter().any(|t| t.as_str().is_some_and(|t| type_ok(t, v))),
        Some(_) => true,
    };
    if !typed || schema.get("const").is_some_and(|c| c != v) {
        return false;
    }
    let Some(obj) = v.as_object() else {
        return true;
    };
    let required = schema
        .get("required")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .all(|k| obj.contains_key(k));
    let constants = schema
        .get("properties")
        .and_then(Value::as_object)
        .into_iter()
        .flatten()
        .all(|(k, s)| match (s.get("const"), obj.get(k)) {
            (Some(c), Some(member)) => c == member,
            _ => true,
        });
    required && constants
}

/// Every fault of the document `doc` against the whole schema `root`.
pub fn errors(root: &Value, doc: &Value) -> Vec<String> {
    let mut errs = Vec::new();
    check(root, root, doc, "", &mut errs);
    errs
}

/// [`errors`], with the calls of [`check`] it made.
pub fn counted(root: &Value, doc: &Value) -> (Vec<String>, u64) {
    VISITS.with(|n| n.set(0));
    let errs = errors(root, doc);
    (errs, VISITS.with(Cell::get))
}
