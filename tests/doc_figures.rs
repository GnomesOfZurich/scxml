//! The figures of `docs/performance.md` that do not depend on the machine:
//! the allocations of its second table, and what it says of the `rkyv`
//! buffer. The times on that page are measurements and are not held here.
//!
//! The counting allocator counts every thread, so this binary holds one test.

#![cfg(all(feature = "xml", feature = "export", feature = "rkyv"))]

#[path = "common/allocations.rs"]
pub mod allocations;

use allocations::{counted, flat};
use rkyv::util::AlignedVec;
use scxml::export::dot::to_dot;
use scxml::export::mermaid::to_mermaid;
use scxml::export::xml::to_xml;
use scxml::model::Statechart;
use scxml::{parse_xml, validate};

const PAGE: &str = include_str!("../docs/performance.md");

/// The first number of the second cell of the row of the page that starts
/// with `| <name> |`.
fn figure(name: &str) -> u64 {
    let start = format!("| {name} | ");
    let cell = PAGE
        .lines()
        .filter_map(|line| line.strip_prefix(&start))
        .find(|cell| !cell.contains('µ'))
        .unwrap_or_else(|| panic!("the page has no row of allocations for {name}"));
    let digits: String = cell
        .chars()
        .take_while(|c| c.is_ascii_digit() || *c == ',')
        .filter(char::is_ascii_digit)
        .collect();
    digits
        .parse()
        .unwrap_or_else(|_| panic!("the row for {name} starts with no number"))
}

#[test]
fn the_allocations_the_performance_page_gives_are_the_measured_ones() {
    let chart = flat(500);
    let text = to_xml(&chart).expect("the chain is written");
    let mut wrong = Vec::new();
    let mut hold = |name: &str, measured: u64| {
        if figure(name) != measured {
            wrong.push(format!("{name}: {} on the page, {measured}", figure(name)));
        }
    };

    let (count, read) = counted(|| parse_xml(&text));
    assert_eq!(read.as_ref(), Ok(&chart));
    hold("`parse_xml`", count);
    let (count, verdict) = counted(|| validate(&chart));
    assert_eq!(verdict, Ok(()));
    hold("`validate`", count);
    let (count, _) = counted(|| scxml::validate::warnings(&chart));
    hold("`validate::warnings`", count);
    let dot = |chart: &Statechart| counted(|| to_dot(chart)).0;
    hold("Export DOT", dot(&chart));
    let mermaid = |chart: &Statechart| counted(|| to_mermaid(chart)).0;
    hold("Export Mermaid", mermaid(&chart));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));

    // "the same at any chain length"
    for n in [10, 50, 5_000] {
        assert_eq!(dot(&flat(n)), dot(&chart), "DOT of {n} states");
    }

    // The size of the buffer, and "Access makes no allocation".
    let example =
        parse_xml(include_str!("../examples/document_lifecycle.scxml")).expect("the example reads");
    for (name, chart) in [("example", &example), ("chain", &chart)] {
        let bytes =
            rkyv::api::high::to_bytes_in::<_, rkyv::rancor::Error>(chart, AlignedVec::<16>::new())
                .expect("the chart is archived");
        if name == "example" {
            let size = format!(
                "{},{:03} bytes for",
                bytes.len() / 1_000,
                bytes.len() % 1_000
            );
            assert!(
                PAGE.contains(&size),
                "the page does not say {size} the example"
            );
        }
        let (count, archived) = counted(|| scxml::from_archived_bytes(&bytes).is_ok());
        assert!(archived, "{name}: the archive is refused");
        assert_eq!(count, 0, "{name}: reading the archive allocates");
    }
}
