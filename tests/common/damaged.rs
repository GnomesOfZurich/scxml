//! The charts of the repository with a few pieces lost, replaced or cut off.

use std::ops::Range;

use proptest::prelude::*;
use proptest::sample::{Index, select};

/// The charts of the repository at `root`.
fn charts(root: &str) -> Vec<String> {
    let mut paths: Vec<_> = ["examples", "tests/reachability/charts"]
        .iter()
        .flat_map(|folder| std::fs::read_dir(format!("{root}/{folder}")).expect("the charts"))
        .map(|entry| entry.expect("an entry").path())
        .filter(|path| path.extension().is_some_and(|e| e == "scxml"))
        .collect();
    paths.sort();
    let read = |path| std::fs::read_to_string(path).expect("a chart");
    paths.into_iter().map(read).collect()
}

/// What may stand in the place of a piece of a chart.
const ODD: &[&str] = &[
    "",
    "<",
    ">",
    "/>",
    "\"",
    "'",
    "&",
    "]]>",
    "<!--",
    "-->",
    "<![CDATA[",
    "<?x ",
    "\r",
    "\u{feff}",
    "é",
    "😀",
    "e\u{301}",
    "\0",
    "&#9;",
    "x:y",
    "xmlns=\"\"",
    "<initial>",
    "</state>",
    "<final id=\"",
];

/// A chart of the repository with pieces lost, replaced by odd text or by a
/// piece of another chart, and perhaps cut off or with an id made long.
pub fn arb_damaged(root: &str) -> impl Strategy<Value = String> + use<> {
    let charts = charts(root);
    let piece = (any::<Index>(), 0..200_usize);
    let other = (select(charts.clone()), piece.clone()).prop_map(|(text, (at, long))| {
        let range = piece_of(&text, &at, long);
        text[range].to_string()
    });
    let put = prop_oneof![select(ODD).prop_map(str::to_string), other];
    let edit = (piece, any::<bool>(), put);
    (
        select(charts),
        prop::collection::vec(edit, 1..4),
        prop::option::weighted(0.1, (120..260_usize, any::<Index>())),
        prop::option::weighted(0.3, any::<Index>()),
    )
        .prop_map(|(mut text, edits, long, end)| {
            for ((at, lost), loses, put) in edits {
                let range = piece_of(&text, &at, if loses { lost } else { 0 });
                text.replace_range(range, &put);
            }
            if let Some((more, at)) = long {
                let ids: Vec<usize> = text.match_indices(" id=\"").map(|(i, _)| i + 5).collect();
                if !ids.is_empty() {
                    text.insert_str(ids[at.index(ids.len())], &"é".repeat(more));
                }
            }
            if let Some(end) = end {
                // Half of the ends are right behind a quote.
                let end = piece_of(&text, &end, 0).start;
                let quote = text[end..].find('"').filter(|_| end.is_multiple_of(2));
                text.truncate(quote.map_or(end, |quote| end + quote + 1));
            }
            text
        })
}

/// The range of at most `long` bytes from `at`, on character borders.
fn piece_of(text: &str, at: &Index, long: usize) -> Range<usize> {
    let border = |mut at: usize| {
        while !text.is_char_boundary(at) {
            at -= 1;
        }
        at
    };
    let start = border(at.index(text.len() + 1));
    start..border((start + long).min(text.len())).max(start)
}
