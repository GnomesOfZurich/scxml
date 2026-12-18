//! The one rule by which a golden file is compared and blessed.
//!
//! A golden file holds what a test generates, and a test passes when the two
//! are equal. While the release has not frozen a golden, it carries a marker,
//! and a bless (`SCXML_BLESS=1`) may write what the test generates over it. A
//! text golden carries the marker as its first line; a golden whose format
//! holds no comment, such as JSON, carries it as a file of the same name with
//! `.unfrozen` appended, beside it. Once the marker is removed the golden is
//! frozen, and a bless refuses to change it.
//!
//! The generated text never holds the marker: [`compare`] removes it from the
//! golden before comparing, and writes it when it blesses. The caller says
//! whether to bless, from `std::env::var_os("SCXML_BLESS").is_some()`; this
//! module reads no environment.

use std::path::{Path, PathBuf};

/// The first line of an unfrozen text golden, and the text of the file
/// beside an unfrozen golden of another format.
pub const MARKER: &str =
    "# unfrozen: SCXML_BLESS=1 regenerates this file until the release freezes it";

/// Where a golden carries its marker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Marker {
    /// As its first line: a text golden.
    FirstLine,
    /// As the file `<golden>.unfrozen` beside it: a golden whose format holds
    /// no comment.
    Beside,
}

/// The file beside `path` that marks it unfrozen.
pub fn beside(path: &Path) -> PathBuf {
    let mut name = path.as_os_str().to_owned();
    name.push(".unfrozen");
    PathBuf::from(name)
}

/// Compare the golden at `path` with `current`, the text the test generates.
///
/// Without `bless`, `Ok` exactly when the golden, its marker removed, equals
/// `current`. With `bless`: a missing golden is created unfrozen; an unfrozen
/// golden that differs is overwritten, its marker kept; a frozen golden that
/// differs is an `Err` and is left unchanged; a golden that equals `current`
/// is left as it is.
pub fn compare(path: &Path, current: &str, marker: Marker, bless: bool) -> Result<(), String> {
    let shown = path.display();
    let written = match std::fs::read_to_string(path) {
        Ok(text) => Some(text),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(format!("{shown}: {e}")),
    };
    let Some(written) = written else {
        if !bless {
            return Err(format!(
                "{shown} is missing; SCXML_BLESS=1 creates it unfrozen"
            ));
        }
        return write(path, current, marker);
    };
    let (unfrozen, golden) = match marker {
        Marker::FirstLine => match written.split_once('\n') {
            Some((first, rest)) if first == MARKER => (true, rest),
            _ => (false, written.as_str()),
        },
        Marker::Beside => (beside(path).exists(), written.as_str()),
    };
    if golden == current {
        return Ok(());
    }
    match (bless, unfrozen) {
        (true, true) => write(path, current, marker),
        (true, false) => Err(format!(
            "{shown} is frozen: a bless does not change it, and what the test generates differs"
        )),
        (false, _) => Err(format!(
            "{shown} differs from what the test generates{}\n{}",
            if unfrozen {
                "; review the change, then bless it with SCXML_BLESS=1"
            } else {
                ""
            },
            first_difference(golden, current)
        )),
    }
}

/// Write `current` to `path` with its marker.
fn write(path: &Path, current: &str, marker: Marker) -> Result<(), String> {
    let shown = path.display();
    if let Some(folder) = path.parent() {
        std::fs::create_dir_all(folder).map_err(|e| format!("{}: {e}", folder.display()))?;
    }
    let text = match marker {
        Marker::FirstLine => format!("{MARKER}\n{current}"),
        Marker::Beside => {
            let mark = beside(path);
            std::fs::write(&mark, format!("{MARKER}\n"))
                .map_err(|e| format!("{}: {e}", mark.display()))?;
            current.to_owned()
        }
    };
    std::fs::write(path, text).map_err(|e| format!("{shown}: {e}"))
}

/// The first line on which `golden` and `current` differ, with both sides.
fn first_difference(golden: &str, current: &str) -> String {
    let mut left = golden.lines();
    let mut right = current.lines();
    let mut line = 1;
    loop {
        match (left.next(), right.next()) {
            (Some(a), Some(b)) if a == b => line += 1,
            (None, None) => return "the two differ only in their line ends".to_owned(),
            (a, b) => {
                return format!(
                    "first difference at line {line}:\n  golden:    {}\n  generated: {}",
                    a.unwrap_or("(end of file)"),
                    b.unwrap_or("(end of file)")
                );
            }
        }
    }
}
