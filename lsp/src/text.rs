//! The text of a document and its positions, which the protocol counts in
//! lines and UTF-16 code units and the library in bytes.

use std::ops::Range;

/// The bytes between two counts of the UTF-16 units before them.
const STEP: usize = 256;

/// A place as the protocol names it, both counted from 0.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Position {
    pub line: usize,
    pub character: usize,
}

/// A text with the tables that find a position in it without counting from
/// its start.
pub struct Text {
    text: String,
    /// The byte offset of the start of each line. A line ends with a line
    /// feed, a carriage return, or both together.
    lines: Vec<usize>,
    /// The UTF-16 units before each [`STEP`]-th byte.
    units: Vec<usize>,
}

/// The UTF-16 units a byte stands for: those of its character at the first
/// byte of one, none at the others.
fn units_of(byte: u8) -> usize {
    match byte {
        0x80..=0xBF => 0,
        0xF0..=0xFF => 2,
        _ => 1,
    }
}

impl Text {
    pub fn new(text: String) -> Self {
        let bytes = text.as_bytes();
        let mut lines = vec![0];
        let mut units = Vec::with_capacity(bytes.len() / STEP + 1);
        let mut count = 0;
        for (at, byte) in bytes.iter().enumerate() {
            if at % STEP == 0 {
                units.push(count);
            }
            count += units_of(*byte);
            if *byte == b'\n' || (*byte == b'\r' && bytes.get(at + 1) != Some(&b'\n')) {
                lines.push(at + 1);
            }
        }
        if bytes.len().is_multiple_of(STEP) {
            units.push(count);
        }
        Self { text, lines, units }
    }

    pub fn as_str(&self) -> &str {
        &self.text
    }

    pub fn slice(&self, range: Range<usize>) -> &str {
        self.text.get(range).unwrap_or_default()
    }

    /// The UTF-16 units before byte `offset`.
    fn units_before(&self, offset: usize) -> usize {
        let step = offset / STEP;
        let counted = self.units.get(step).copied().unwrap_or_default();
        let rest = self.text.as_bytes().get(step * STEP..offset);
        counted
            + rest
                .unwrap_or_default()
                .iter()
                .copied()
                .map(units_of)
                .sum::<usize>()
    }

    /// The position of byte `offset`, the start of a character.
    pub fn position(&self, offset: usize) -> Position {
        let offset = offset.min(self.text.len());
        let line = self.lines.partition_point(|start| *start <= offset) - 1;
        let start = self.lines.get(line).copied().unwrap_or_default();
        Position {
            line,
            character: self.units_before(offset) - self.units_before(start),
        }
    }

    /// The byte offset of a position. As the protocol asks, one past the end
    /// of its line is that end. One inside a character is its start, and one
    /// past the last line the end of the text.
    pub fn offset(&self, at: Position) -> usize {
        let Some(start) = self.lines.get(at.line).copied() else {
            return self.text.len();
        };
        let next = self.lines.get(at.line + 1).copied();
        let line = self.slice(start..next.unwrap_or(self.text.len()));
        let end = start + line.trim_end_matches(['\r', '\n']).len();
        let wanted = self.units_before(start).saturating_add(at.character);
        if wanted >= self.units_before(end) {
            return end;
        }
        // The last count that is not past the unit, then byte by byte.
        let step = self.units.partition_point(|count| *count <= wanted) - 1;
        let mut offset = step * STEP;
        let mut count = self.units.get(step).copied().unwrap_or_default();
        for byte in self.text.as_bytes().get(offset..end).unwrap_or_default() {
            count += units_of(*byte);
            if count > wanted {
                break;
            }
            offset += 1;
        }
        // Past the first byte of the character before are its others.
        while !self.text.is_char_boundary(offset) {
            offset += 1;
        }
        offset.max(start)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every boundary of texts that mix the widths and the line ends, some
    /// longer than a step, against a count from the start.
    #[test]
    fn positions_agree_with_a_count_from_the_start() {
        let wide = "aé漢😀𐐀\u{301}\r\nb\rc\n\n\r\r\n".repeat(40);
        let long = format!("{}\n{}", "😀é".repeat(300), "x".repeat(1_000));
        for text in ["", "a", "\n", "\r", "\r\n", &wide, &long, &"x".repeat(512)] {
            let counted = Text::new(text.to_string());
            let (mut line, mut character) = (0, 0);
            let mut before = None;
            for (offset, c) in text.char_indices().chain([(text.len(), '\0')]) {
                let ended = match before {
                    Some('\n') => true,
                    Some('\r') => c != '\n',
                    _ => false,
                };
                if ended {
                    (line, character) = (line + 1, 0);
                }
                let position = Position { line, character };
                assert_eq!(counted.position(offset), position, "{offset}");
                // Inside a line ending is no position of its own.
                let ending = c == '\n' && before == Some('\r');
                let back = counted.offset(position);
                assert_eq!(back, if ending { offset - 1 } else { offset });
                if c.len_utf16() == 2 {
                    let inside = Position {
                        line,
                        character: character + 1,
                    };
                    assert_eq!(counted.offset(inside), offset);
                }
                character += c.len_utf16();
                before = Some(c);
            }
        }
    }

    #[test]
    fn a_position_past_an_end_is_that_end() {
        let text = Text::new("ab\r\ncd".to_string());
        let at = |line, character| text.offset(Position { line, character });
        assert_eq!(at(0, 9), 2);
        assert_eq!(at(1, usize::MAX), 6);
        assert_eq!(at(2, 0), 6);
        assert_eq!(at(usize::MAX, usize::MAX), 6);
        assert_eq!(
            text.position(99),
            Position {
                line: 1,
                character: 2
            }
        );
    }
}
