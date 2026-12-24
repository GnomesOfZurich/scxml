//! The framing of the protocol: header fields, an empty line, and a body of
//! as many bytes as `Content-Length` says.

use serde_json::Value;
use std::io::{self, BufRead, Error, ErrorKind, Read, Write};

/// The longest body read: a text of the size the library reads by default
/// (1 MB) fits many times over, whatever its escapes.
pub const MAX_BODY: u64 = 128 << 20;

/// The most bytes of header fields before a body.
const MAX_HEADER: u64 = 8 << 10;

/// What the client sent.
#[derive(Debug, PartialEq, Eq)]
pub enum Incoming {
    Body(Vec<u8>),
    /// A body over [`MAX_BODY`], of this length, read past and dropped.
    TooLong(u64),
    /// The end of the input.
    End,
}

/// Reads one message. A header without a length is an error, since it does
/// not say where the next message starts.
pub fn read(input: &mut impl BufRead) -> io::Result<Incoming> {
    let mut header = input.take(MAX_HEADER);
    let mut length = None;
    let mut started = false;
    loop {
        let mut line = Vec::new();
        header.read_until(b'\n', &mut line)?;
        if !line.ends_with(b"\n") {
            if header.limit() == 0 {
                return Err(malformed("header fields over 8 KiB"));
            }
            // The input ends here: cleanly, unless inside a header.
            return if started || !line.is_empty() {
                Err(ErrorKind::UnexpectedEof.into())
            } else {
                Ok(Incoming::End)
            };
        }
        started = true;
        let line = String::from_utf8_lossy(&line);
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some((name, value)) = line.split_once(':')
            && name.trim().eq_ignore_ascii_case("content-length")
        {
            let value: u64 = value
                .trim()
                .parse()
                .map_err(|_| malformed("a Content-Length that is no number"))?;
            length = Some(value);
        }
    }
    let length = length.ok_or_else(|| malformed("a header without a Content-Length"))?;
    let mut body = input.take(length);
    if length > MAX_BODY {
        return if io::copy(&mut body, &mut io::sink())? == length {
            Ok(Incoming::TooLong(length))
        } else {
            Err(ErrorKind::UnexpectedEof.into())
        };
    }
    // The room is taken as the bytes come, not on the word of the header.
    let mut bytes = Vec::new();
    if body.read_to_end(&mut bytes)? as u64 != length {
        return Err(ErrorKind::UnexpectedEof.into());
    }
    Ok(Incoming::Body(bytes))
}

fn malformed(what: &str) -> Error {
    Error::new(ErrorKind::InvalidData, format!("the client sent {what}"))
}

/// The JSON of a message. An editor that keeps its text in UTF-16 may send
/// half of a surrogate pair, `\ud83d` alone, which no Rust text holds; it is
/// read as U+FFFD, which counts one UTF-16 unit as the half does.
pub fn parse(body: &[u8]) -> serde_json::Result<Value> {
    serde_json::from_slice(body)
        .or_else(|error| serde_json::from_slice(&without_halves(body).ok_or(error)?))
}

/// `body` with `\ufffd` in place of each escape of half a surrogate pair;
/// `None` when it holds none.
fn without_halves(body: &[u8]) -> Option<Vec<u8>> {
    let unit = |at: usize| {
        let digits = body.get(at..)?.strip_prefix(b"\\u")?.get(..4)?;
        u16::from_str_radix(std::str::from_utf8(digits).ok()?, 16).ok()
    };
    let mut whole = body.to_vec();
    let (mut at, mut found) = (0, false);
    while let Some(byte) = body.get(at) {
        at += match (byte, unit(at)) {
            (_, Some(0xD800..=0xDBFF)) if matches!(unit(at + 6), Some(0xDC00..=0xDFFF)) => 12,
            (_, Some(0xD800..=0xDFFF)) => {
                if let Some(escape) = whole.get_mut(at..at + 6) {
                    escape.copy_from_slice(b"\\ufffd");
                }
                found = true;
                6
            }
            (b'\\', _) => 2,
            _ => 1,
        };
    }
    found.then_some(whole)
}

/// Writes one message.
pub fn write(output: &mut impl Write, message: &Value) -> io::Result<()> {
    let body = serde_json::to_vec(message)?;
    write!(output, "Content-Length: {}\r\n\r\n", body.len())?;
    output.write_all(&body)?;
    output.flush()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn messages_are_read_one_after_another() {
        let mut input: &[u8] =
            b"Content-Length: 2\r\n\r\n{}Content-Type: x\r\nCONTENT-LENGTH : 3\r\n\r\nabc";
        assert_eq!(read(&mut input).unwrap(), Incoming::Body(b"{}".to_vec()));
        assert_eq!(read(&mut input).unwrap(), Incoming::Body(b"abc".to_vec()));
        assert_eq!(read(&mut input).unwrap(), Incoming::End);
    }

    #[test]
    fn a_header_that_gives_no_length_is_an_error() {
        let long = format!("X: {}\r\n\r\n", "x".repeat(9 << 10));
        for (input, kind) in [
            ("X: y\r\n\r\n", ErrorKind::InvalidData),
            ("Content-Length: -1\r\n\r\n", ErrorKind::InvalidData),
            ("Content-Length: x\r\n\r\n", ErrorKind::InvalidData),
            (long.as_str(), ErrorKind::InvalidData),
            ("Content-Length: 2\r\n", ErrorKind::UnexpectedEof),
            ("Content-Length: 2\r\n\r\n{", ErrorKind::UnexpectedEof),
            (
                "Content-Length: 99999999999999\r\n\r\n{",
                ErrorKind::UnexpectedEof,
            ),
        ] {
            let error = read(&mut input.as_bytes()).unwrap_err();
            assert_eq!(error.kind(), kind, "{:.40}", input);
        }
    }

    #[test]
    fn a_message_is_written_with_its_length_in_bytes() {
        let mut output = Vec::new();
        write(&mut output, &Value::from("é")).unwrap();
        assert_eq!(output, "Content-Length: 4\r\n\r\n\"é\"".as_bytes());
    }
}
