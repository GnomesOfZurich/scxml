//! The allocations of the XML reader, counted by a counting allocator on
//! the inputs of the `parse_xml` benchmarks: the document lifecycle example
//! and linear chains of 10, 50 and 500 states.
//!
//! Each saving has a test of its own, which measures the difference between
//! two inputs that differ only in what the saving acts on, so that a saving
//! undone fails its own test. One test holds the chain of the benchmarks to
//! its bound as a whole. The refusals of a tag's attributes, which the
//! reader checks itself for a tag of up to sixteen attributes and leaves to
//! the tokenizer's checked reader past them, are pinned word for word.
//!
//! The allocator counts per thread, and each test reads on its own thread
//! alone, so the tests of this binary may run in parallel.

#![cfg(feature = "xml")]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use scxml::{XmlOptions, parse_xml, parse_xml_with};

/// The system allocator, counting every block the current thread asks for
/// and every block it grows.
struct Counting;

thread_local! {
    static ASKED: Cell<u64> = const { Cell::new(0) };
}

/// Count one block asked for on this thread. A thread being torn down has
/// no counter left, and nothing measured runs then.
fn note() {
    let _ = ASKED.try_with(|asked| asked.set(asked.get() + 1));
}

// SAFETY: every call is passed on to the system allocator unchanged; the
// counter is a thread-local cell, initialised without allocating.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        note();
        // SAFETY: the caller's contract for `alloc` is the system's.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract for `dealloc` is the system's.
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        note();
        // SAFETY: the caller's contract for `realloc` is the system's.
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// The document lifecycle example of the benchmarks: five states.
const DOCUMENT_XML: &str = include_str!("../examples/document_lifecycle.scxml");

/// A linear chain of `n` states, written as the benchmarks write it: each
/// state with a transition to the next, the last one final.
fn chain_xml(n: usize) -> String {
    let mut xml = String::from(
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\" initial=\"s0\">\n",
    );
    for i in 0..n - 1 {
        xml.push_str(&format!(
            "  <state id=\"s{i}\">\n    <transition event=\"next\" target=\"s{}\"/>\n  </state>\n",
            i + 1
        ));
    }
    xml.push_str(&format!("  <final id=\"s{}\"/>\n", n - 1));
    xml.push_str("</scxml>\n");
    xml
}

/// A linear chain of `n` states as [`chain_xml`] writes it, each state
/// with an action on entry, on exit and on its transition.
fn chain_with_actions_xml(n: usize) -> String {
    let mut xml = String::from(
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\" initial=\"s0\">\n",
    );
    for i in 0..n - 1 {
        xml.push_str(&format!(
            "  <state id=\"s{i}\">\n    <onentry><log label=\"in\"/></onentry>\n    \
             <onexit><log label=\"out\"/></onexit>\n    \
             <transition event=\"next\" target=\"s{}\"><log label=\"go\"/></transition>\n  </state>\n",
            i + 1
        ));
    }
    xml.push_str(&format!("  <final id=\"s{}\"/>\n", n - 1));
    xml.push_str("</scxml>\n");
    xml
}

/// A linear chain of `n` states as [`chain_xml`] writes it, each
/// transition with an event and a condition, with ids, events and
/// conditions too long for a string to hold without a block of its own
/// when `long`, short enough to be held inline otherwise.
fn valued_chain_xml(n: usize, long: bool) -> String {
    let id = |i: usize| {
        if long {
            format!("state_with_a_long_name_{i:05}")
        } else {
            format!("s{i}")
        }
    };
    let (event, cond) = if long {
        (
            "event.with.a.long.name.next",
            "condition_with_a_long_expression",
        )
    } else {
        ("e.next", "c")
    };
    let mut xml = format!(
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\" initial=\"{}\">\n",
        id(0)
    );
    for i in 0..n - 1 {
        xml.push_str(&format!(
            "  <state id=\"{}\">\n    <transition event=\"{event}\" cond=\"{cond}\" target=\"{}\"/>\n  </state>\n",
            id(i),
            id(i + 1)
        ));
    }
    xml.push_str(&format!("  <final id=\"{}\"/>\n", id(n - 1)));
    xml.push_str("</scxml>\n");
    xml
}

/// A linear chain of `n` states with long ids, events and conditions.
fn long_chain_xml(n: usize) -> String {
    valued_chain_xml(n, true)
}

/// A chain of `n` states with the same transitions and conditions as
/// [`long_chain_xml`], every value short.
fn short_chain_xml(n: usize) -> String {
    valued_chain_xml(n, false)
}

/// A chart of `n` sibling states, each written by `state` from its index.
fn siblings(n: usize, state: impl Fn(usize) -> String) -> String {
    let mut xml = String::from(
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\" initial=\"s0\">\n",
    );
    for i in 0..n {
        xml.push_str(&state(i));
    }
    xml.push_str("</scxml>\n");
    xml
}

/// `n` sibling states, each with `transitions` transitions without
/// actions.
fn transitions_xml(n: usize, transitions: usize) -> String {
    siblings(n, |i| {
        let mut state = format!("  <state id=\"s{i}\">\n");
        for _ in 0..transitions {
            state.push_str("    <transition event=\"e\" target=\"s0\"/>\n");
        }
        state.push_str("  </state>\n");
        state
    })
}

/// `n` sibling states, each with an `<onentry>`, an `<onexit>` and a
/// transition that hold `actions` between their tags.
fn lists_xml(n: usize, actions: &str) -> String {
    siblings(n, |i| {
        format!(
            "  <state id=\"s{i}\">\n    <onentry>{actions}</onentry>\n    \
             <onexit>{actions}</onexit>\n    \
             <transition event=\"e\" target=\"s0\">{actions}</transition>\n  </state>\n"
        )
    })
}

/// `n` sibling states written with a start and an end tag.
fn open_states_xml(n: usize) -> String {
    siblings(n, |i| format!("  <state id=\"s{i}\">\n  </state>\n"))
}

/// `n` states, each inside the one before.
fn nested_states_xml(n: usize) -> String {
    let mut xml = String::from(
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" version=\"1.0\" initial=\"s0\">\n",
    );
    for i in 0..n {
        xml.push_str(&format!("<state id=\"s{i}\">\n"));
    }
    for _ in 0..n {
        xml.push_str("</state>\n");
    }
    xml.push_str("</scxml>\n");
    xml
}

/// `n` sibling states, each with an `<onentry>` written with a start and
/// an end tag and nothing between them.
fn open_lists_xml(n: usize) -> String {
    siblings(n, |i| {
        format!("  <state id=\"s{i}\">\n    <onentry>\n    </onentry>\n  </state>\n")
    })
}

/// `n` sibling states, each with an empty `<onentry/>` tag.
fn empty_lists_xml(n: usize) -> String {
    siblings(n, |i| {
        format!("  <state id=\"s{i}\">\n    <onentry/>\n  </state>\n")
    })
}

/// The reader measured: `parse_xml`, which keeps the chart alone, or
/// `parse_xml_with`, which builds the span table too.
#[derive(Clone, Copy)]
enum Reader {
    Chart,
    WithSpans,
}

impl Reader {
    fn read(self, xml: &str) -> bool {
        match self {
            Self::Chart => parse_xml(xml).is_ok(),
            Self::WithSpans => parse_xml_with(xml, &XmlOptions::default()).is_ok(),
        }
    }
}

/// The allocations of one `parse_xml` of `xml`, the chart's own included,
/// after one read that warms whatever the thread sets up once.
fn parse_allocations(xml: &str) -> u64 {
    allocations(Reader::Chart, xml)
}

/// The allocations of one read of `xml` by `reader`, the chart's own
/// included, after one read that warms whatever the thread sets up once.
fn allocations(reader: Reader, xml: &str) -> u64 {
    assert!(reader.read(xml), "the input does not parse");
    let before = ASKED.with(Cell::get);
    let read = reader.read(xml);
    let after = ASKED.with(Cell::get);
    assert!(read, "the input does not parse");
    after - before
}

/// The blocks the chart read from `xml` holds, counted as the allocations
/// of a copy of it.
fn own_blocks(xml: &str) -> u64 {
    let chart = parse_xml(xml);
    assert!(chart.is_ok(), "the input does not parse");
    let before = ASKED.with(Cell::get);
    let copy = chart.clone();
    let after = ASKED.with(Cell::get);
    drop(copy);
    after - before
}

/// The allocations of one read of `xml` by `reader` that the chart does
/// not keep.
fn transient(reader: Reader, xml: &str) -> i64 {
    allocations(reader, xml) as i64 - own_blocks(xml) as i64
}

/// The growth, in tenths, of the allocations of `reader` the chart does
/// not keep, for each state the chart written by `chart` gains from
/// `from` states to `to`.
fn tenths_per_state(reader: Reader, chart: fn(usize) -> String, from: usize, to: usize) -> i64 {
    let (small, large) = (
        transient(reader, &chart(from)),
        transient(reader, &chart(to)),
    );
    (large - small) * 10 / (to - from) as i64
}

/// The inputs measured, by name.
fn inputs() -> Vec<(String, String)> {
    let mut inputs = vec![("document".to_string(), DOCUMENT_XML.to_string())];
    for n in [10, 50, 500] {
        inputs.push((format!("chain/{n}"), chain_xml(n)));
    }
    for n in [50, 500] {
        inputs.push((format!("chain with actions/{n}"), chain_with_actions_xml(n)));
        inputs.push((format!("chain with long values/{n}"), long_chain_xml(n)));
    }
    inputs
}

#[test]
fn the_reader_allocations_of_the_benchmark_inputs_are_recorded() {
    for (name, xml) in inputs() {
        println!(
            "parse_xml {name}: {} allocations, the chart's own blocks {}",
            parse_allocations(&xml),
            own_blocks(&xml)
        );
    }
}

/// A state of the chain of the benchmarks, a start tag with one attribute
/// and a transition with two, takes two allocations the chart does not
/// keep, the attribute lists of its two elements, and a tenth more for
/// the vectors that grow with the chart.
#[test]
fn a_state_of_the_chain_keeps_two_allocations_the_chart_does_not_keep() {
    let growth = tenths_per_state(Reader::Chart, chain_xml, 50, 500);
    assert!(
        growth <= 21,
        "a state of the chain takes {}.{} allocations the chart does not keep, more than 2.1",
        growth / 10,
        growth % 10
    );
}

/// Reading the attributes of a tag once with the check for a repeated
/// name, and binding its namespaces and finding its `xml:space` from that
/// reading, takes no allocation of its own: a transition without actions
/// added to each state adds one allocation the chart does not keep, its
/// attribute list, where reading its attributes three times added two
/// more.
#[test]
fn a_tag_s_attributes_are_read_once_without_an_allocation_of_their_own() {
    let (one, four) = (
        transient(Reader::Chart, &transitions_xml(200, 1)),
        transient(Reader::Chart, &transitions_xml(200, 4)),
    );
    let growth = (four - one) * 10 / 600;
    assert!(
        growth <= 11,
        "a transition without actions takes {}.{} allocations the chart does not keep, \
         more than 1.1",
        growth / 10,
        growth % 10
    );
}

/// The spans of the actions of a state's transitions are kept one after
/// another in one list, so the span table of a state whose transitions
/// hold no action takes no list of lists: with the table built, the first
/// transition of a state costs one allocation more than the second (the
/// list of the transitions' spans), where it cost two.
#[test]
fn a_transition_without_actions_adds_no_list_of_spans() {
    let at = |transitions| transient(Reader::WithSpans, &transitions_xml(200, transitions));
    let (none, one, two) = (at(0), at(1), at(2));
    let first_over_second = ((one - none) - (two - one)) * 10 / 200;
    assert!(
        first_over_second <= 11,
        "the first transition of a state takes {}.{} allocations more than the second, \
         more than 1.1",
        first_over_second / 10,
        first_over_second % 10
    );
}

/// The actions of a state's first `<onentry>` and first `<onexit>`, and
/// the spans of these and of its first transition's actions, go to the
/// state in the blocks they were read into: with the table built, a state
/// whose three lists hold an action takes three allocations more than a
/// state whose lists are empty (a list of spans each), where it took seven
/// or more.
#[test]
fn a_list_read_goes_to_its_state_in_its_own_block() {
    let (empty, full) = (
        transient(Reader::WithSpans, &lists_xml(200, "")),
        transient(Reader::WithSpans, &lists_xml(200, "<log/>")),
    );
    let growth = (full - empty) * 10 / 200;
    assert!(
        growth <= 31,
        "three lists of one action take {}.{} allocations more than three empty lists, \
         more than 3.1",
        growth / 10,
        growth % 10
    );
}

/// `parse_xml` keeps the chart alone, so it builds no span table: a state
/// of the chain takes at least one allocation fewer than `parse_xml_with`,
/// which builds it, where the two took the same.
#[test]
fn parse_xml_builds_no_span_table() {
    let with_spans = tenths_per_state(Reader::WithSpans, chain_xml, 50, 500);
    let chart = tenths_per_state(Reader::Chart, chain_xml, 50, 500);
    assert!(
        with_spans - chart >= 9,
        "parse_xml takes {chart} tenths of an allocation for each state of the chain and \
         parse_xml_with {with_spans}, less than 0.9 more"
    );
}

/// The frame of an open state and of an open list of actions is boxed,
/// and the reader fills again the box of the last frame of each kind it
/// finished. A list of actions written with a start and an end tag takes
/// no allocation more than an empty `<onentry/>` tag, where its frame took
/// one; and a sibling state takes one fewer than a state inside the one
/// before, which reaches a nesting no frame reached before, where the two
/// took the same.
#[test]
fn a_finished_frame_s_box_is_filled_again() {
    let (empty, open) = (
        transient(Reader::Chart, &empty_lists_xml(200)),
        transient(Reader::Chart, &open_lists_xml(200)),
    );
    let list = (open - empty) * 10 / 200;
    assert!(
        list <= 1,
        "a list written with two tags takes {}.{} allocations more than an empty tag, \
         more than 0.1",
        list / 10,
        list % 10
    );
    let nested = tenths_per_state(Reader::Chart, nested_states_xml, 10, 50);
    let sibling = tenths_per_state(Reader::Chart, open_states_xml, 10, 50);
    assert!(
        nested - sibling >= 10,
        "a nested state takes {nested} tenths of an allocation the chart does not keep and \
         a sibling state {sibling}, less than one more"
    );
}

/// A value the chart keeps as it stands (an id, an event, a condition)
/// goes to the chart in the block the reader read it into, and a value the
/// reader only reads (a target list) is read where it stands, so a value
/// too long to be held inline is no longer copied once more: a state of
/// the chain with long values takes three allocations the chart does not
/// keep more than with short ones, where it took eight. The chains are
/// read with the span table, whose copy of each id is there whether
/// `parse_xml` builds the table or not.
#[test]
fn a_long_value_is_not_copied_on_its_way_to_the_chart() {
    let long = tenths_per_state(Reader::WithSpans, long_chain_xml, 50, 500);
    let short = tenths_per_state(Reader::WithSpans, short_chain_xml, 50, 500);
    assert!(
        long - short <= 31,
        "a state with long values takes {long} tenths of an allocation the chart does not \
         keep and with short values {short}, more than 3.1 more"
    );
}

// ── Refusals of a tag's attributes ─────────────────────────────────────

/// A chart whose one transition carries `event` and `target`, then
/// `foreign` attributes in the namespace bound to the prefix `x` (see
/// [`foreign_attributes`]), then the text `last`.
fn transition_with(foreign: usize, last: &str) -> String {
    let extra = format!("{}{last}", foreign_attributes(foreign));
    format!(
        "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" xmlns:x=\"urn:x\" version=\"1.0\" initial=\"a\">\n  \
         <state id=\"a\">\n    <transition event=\"e\" target=\"b\"{extra}/>\n  </state>\n  \
         <final id=\"b\"/>\n</scxml>\n"
    )
}

/// The attributes `x:a1` to `x:a{count}`, each with the value `v`.
fn foreign_attributes(count: usize) -> String {
    (1..=count).map(|i| format!(" x:a{i}=\"v\"")).collect()
}

/// The text of the error `parse_xml` returns for `xml`.
fn refusal(xml: &str) -> String {
    match parse_xml(xml) {
        Ok(_) => panic!("the input parses"),
        Err(error) => error.to_string(),
    }
}

/// A tag of up to sixteen attributes is checked for a repeated name by the
/// reader itself; the refusal names the tag, the position of the repeat
/// and of the first, and the line and column.
#[test]
fn a_repeated_attribute_name_among_sixteen_is_refused_with_its_positions() {
    assert_eq!(
        refusal(&transition_with(0, " target=\"c\"")),
        "XML parse error: malformed attribute on <transition>: position 32: duplicated \
         attribute, previous declaration at position 21 at line 3, column 38"
    );
    assert_eq!(
        refusal(&transition_with(3, " x:a1=\"w\"")),
        "XML parse error: malformed attribute on <transition>: position 59: duplicated \
         attribute, previous declaration at position 32 at line 3, column 65"
    );
    assert_eq!(
        refusal(
            "<scxml xmlns=\"http://www.w3.org/2005/07/scxml\" initial=\"a\">\
             <state id=\"a\" id=\"b\"/></scxml>"
        ),
        "XML parse error: malformed attribute on <state>: position 13: duplicated \
         attribute, previous declaration at position 6 at line 1, column 74"
    );
}

/// A tag of more than sixteen attributes is read again by the tokenizer's
/// checked reader, which reads it whole when no name repeats.
#[test]
fn a_tag_of_more_than_sixteen_attributes_is_read_whole() {
    for count in [15, 38] {
        let xml = transition_with(count, "");
        assert!(
            parse_xml(&xml).is_ok(),
            "a transition of {} attributes",
            count + 2
        );
    }
}

/// A name repeated past the sixteenth attribute, of a name among the first
/// sixteen or of the first, is refused as the tokenizer's checked reader
/// refuses it, with both positions.
#[test]
fn a_repeated_attribute_name_past_the_sixteenth_is_refused_with_its_positions() {
    assert_eq!(
        refusal(&transition_with(14, " x:a1=\"w\"")),
        "XML parse error: malformed attribute on <transition>: position 163: duplicated \
         attribute, previous declaration at position 32 at line 3, column 169"
    );
    assert_eq!(
        refusal(&transition_with(15, " x:a1=\"w\"")),
        "XML parse error: malformed attribute on <transition>: position 173: duplicated \
         attribute, previous declaration at position 32 at line 3, column 179"
    );
    assert_eq!(
        refusal(&transition_with(27, " event=\"f\"")),
        "XML parse error: malformed attribute on <transition>: position 293: duplicated \
         attribute, previous declaration at position 11 at line 3, column 299"
    );
}

/// A syntax fault in an attribute, among the first sixteen or past them,
/// is refused at its position with the tokenizer's words.
#[test]
fn a_malformed_attribute_before_or_past_the_sixteenth_is_refused_at_its_position() {
    assert_eq!(
        refusal(&transition_with(0, " x:b=v")),
        "XML parse error: malformed attribute on <transition>: position 36: attribute value \
         must be enclosed in `\"` or `'` at line 3, column 42"
    );
    assert_eq!(
        refusal(&transition_with(15, " x:b=v")),
        "XML parse error: malformed attribute on <transition>: position 177: attribute value \
         must be enclosed in `\"` or `'` at line 3, column 183"
    );
    assert_eq!(
        refusal(&transition_with(15, " x:b")),
        "XML parse error: malformed attribute on <transition>: position 176: attribute key \
         must be directly followed by `=` or space at line 3, column 182"
    );
}
