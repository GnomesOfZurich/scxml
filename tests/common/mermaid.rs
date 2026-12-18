//! The check that a Mermaid drawing is one Mermaid can draw, shared by the
//! test files that draw charts.

/// Asserts that a diagram holds no block without a line in it and no region
/// divider at an end of a block: Mermaid cannot draw either.
pub fn assert_no_empty_mermaid_block(diagram: &str) {
    let lines: Vec<&str> = diagram.lines().map(str::trim).collect();
    for pair in lines.windows(2) {
        let (first, second) = (pair[0], pair[1]);
        assert!(
            !(first.ends_with(" {") && matches!(second, "}" | "--"))
                && !(first == "--" && matches!(second, "}" | "--")),
            "{first:?} is followed by {second:?}\n{diagram}"
        );
    }
}
