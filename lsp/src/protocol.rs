//! The parts of the protocol's messages the server reads and writes.

use crate::text::{Position, Text};
use serde_json::{Value, json};
use std::ops::Range;

/// The error codes of JSON-RPC and of the protocol.
pub const PARSE_ERROR: i64 = -32700;
pub const INVALID_REQUEST: i64 = -32600;
pub const METHOD_NOT_FOUND: i64 = -32601;
pub const INVALID_PARAMS: i64 = -32602;
pub const SERVER_NOT_INITIALIZED: i64 = -32002;
/// A request that is well formed and cannot be done, for a reason the
/// author can read.
pub const REQUEST_FAILED: i64 = -32803;

/// The kinds of a completion's entry the server uses.
pub const PROPERTY: u8 = 10;
pub const KEYWORD: u8 = 14;
pub const REFERENCE: u8 = 18;
pub const EVENT: u8 = 23;

/// The severity of a diagnostic.
pub const ERROR: u8 = 1;
pub const WARNING: u8 = 2;
pub const INFORMATION: u8 = 3;

/// Why a request has no result.
#[derive(Debug, PartialEq, Eq)]
pub struct Failure {
    pub code: i64,
    pub message: String,
}

impl Failure {
    pub fn new(code: i64, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    /// A request refused with a reason for the author.
    pub fn refused(message: impl Into<String>) -> Self {
        Self::new(REQUEST_FAILED, message)
    }
}

/// The string at the JSON Pointer `pointer` of `params`.
pub fn text_at<'a>(params: &'a Value, pointer: &str) -> Result<&'a str, Failure> {
    let found = params.pointer(pointer).and_then(Value::as_str);
    found.ok_or_else(|| Failure::new(INVALID_PARAMS, format!("no string at {pointer}")))
}

/// The position a request is about.
pub fn position_of(params: &Value) -> Result<Position, Failure> {
    let number = |name: &str| {
        let pointer = format!("/position/{name}");
        let found = params.pointer(&pointer).and_then(Value::as_u64);
        found
            .map(|number| usize::try_from(number).unwrap_or(usize::MAX))
            .ok_or_else(|| Failure::new(INVALID_PARAMS, format!("no number at {pointer}")))
    };
    Ok(Position {
        line: number("line")?,
        character: number("character")?,
    })
}

/// The range of the protocol for a range of bytes.
pub fn range(text: &Text, bytes: Range<usize>) -> Value {
    let place = |offset| {
        let Position { line, character } = text.position(offset);
        json!({"line": line, "character": character})
    };
    json!({"start": place(bytes.start), "end": place(bytes.end)})
}
