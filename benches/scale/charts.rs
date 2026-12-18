//! The charts the step benchmarks measure, each built as SCXML text from a
//! fixed pattern, read with `parse_xml` and lowered with `resolve`, so that
//! the interpreter and the code generator read the same `ResolvedChart`.
//!
//! No chart holds random input, and every guard a chart names is asked of
//! evaluators that always answer true.

use std::fmt::Write as _;

use scxml::{ResolvedChart, parse_xml, resolve};

/// A chart of the benchmarks: a label naming its shape and size, the text
/// it was read from, and the chart lowered from it.
pub struct Chart {
    /// The shape and size, such as `chain_500`; unique among the charts.
    pub label: String,
    /// The SCXML text.
    pub xml: String,
    /// The text, parsed and resolved.
    pub ir: ResolvedChart,
}

impl Chart {
    /// The chart read from `xml`, under `label`.
    pub fn from_xml(label: impl Into<String>, xml: String) -> Self {
        let label = label.into();
        let parsed = parse_xml(&xml).unwrap_or_else(|e| panic!("{label} does not parse: {e}"));
        let ir = resolve(&parsed).unwrap_or_else(|e| panic!("{label} does not resolve: {e}"));
        Self { label, xml, ir }
    }

    /// The number of states of the lowered chart, history states included.
    pub fn states(&self) -> usize {
        self.ir.states.len()
    }
}

/// The opening tag of a document whose first state is `initial`.
fn open(initial: &str) -> String {
    format!(r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">"#)
}

/// A ring of `n` atomic states, `s{i}` moving to `s{(i + 1) % n}` on
/// `next`: `n` states.
pub fn chain(n: usize) -> Chart {
    let mut xml = open("s0");
    for i in 0..n {
        let next = (i + 1) % n;
        let _ = write!(
            xml,
            r#"<state id="s{i}"><transition event="next" target="s{next}"/></state>"#
        );
    }
    xml.push_str("</scxml>");
    Chart::from_xml(format!("chain_{n}"), xml)
}

/// The ring of [`chain`] with one event per state, `s{i}` moving on
/// `e{i}`, so that the chart's vocabulary has `n` names: `n` states.
pub fn chain_events(n: usize) -> Chart {
    let mut xml = open("s0");
    for i in 0..n {
        let next = (i + 1) % n;
        let _ = write!(
            xml,
            r#"<state id="s{i}"><transition event="e{i}" target="s{next}"/></state>"#
        );
    }
    xml.push_str("</scxml>");
    Chart::from_xml(format!("chain_events_{n}"), xml)
}

/// The ring of [`chain`] whose last row also waits `PT1S`, the row a caller
/// fires when its timer ends: `n` states.
pub fn delayed_chain(n: usize) -> Chart {
    let mut xml = open("s0");
    for i in 0..n {
        let next = (i + 1) % n;
        let delay = if i + 1 == n { r#" delay="PT1S""# } else { "" };
        let _ = write!(
            xml,
            r#"<state id="s{i}"><transition event="next" target="s{next}"{delay}/></state>"#
        );
    }
    xml.push_str("</scxml>");
    Chart::from_xml(format!("delayed_chain_{n}"), xml)
}

/// The regions of a parallel state `p`, `k` of them, each `r{i}` of two
/// states, `a{i}` moving to `b{i}` on `go`; `b{i}` final when `finals`.
fn regions(xml: &mut String, k: usize, finals: bool) {
    let last = if finals { "final" } else { "state" };
    for i in 0..k {
        let _ = write!(
            xml,
            r#"<state id="r{i}" initial="a{i}"><state id="a{i}"><transition event="go" target="b{i}"/></state><{last} id="b{i}"/></state>"#
        );
    }
}

/// A parallel state of `k` regions of two states each, every region moving
/// on `go`: `2k + 1` states.
pub fn wide(k: usize) -> Chart {
    let mut xml = open("p");
    xml.push_str(r#"<parallel id="p">"#);
    regions(&mut xml, k, false);
    xml.push_str("</parallel></scxml>");
    Chart::from_xml(format!("wide_{k}"), xml)
}

/// [`wide`] with each second state final, so that on `go` every region
/// reaches its final state in one microstep and the parallel state's done
/// event follows, which moves to `end`: `2k + 2` states.
pub fn wide_final(k: usize) -> Chart {
    let mut xml = open("p");
    xml.push_str(r#"<parallel id="p">"#);
    regions(&mut xml, k, true);
    xml.push_str(
        r#"<transition event="done.state.p" target="end"/></parallel><state id="end"/></scxml>"#,
    );
    Chart::from_xml(format!("wide_final_{k}"), xml)
}

/// `start` moving on `go` to the head of a chain of `l` states, `c{i}`
/// moving to `c{i + 1}` by an eventless row with the guard `g{i}`, so that
/// one step settles through `l - 1` eventless microsteps: `l + 1` states.
pub fn settle(l: usize) -> Chart {
    let mut xml = open("start");
    xml.push_str(r#"<state id="start"><transition event="go" target="c0"/></state>"#);
    for i in 0..l {
        if i + 1 < l {
            let next = i + 1;
            let _ = write!(
                xml,
                r#"<state id="c{i}"><transition cond="g{i}" target="c{next}"/></state>"#
            );
        } else {
            let _ = write!(xml, r#"<state id="c{i}"/>"#);
        }
    }
    xml.push_str("</scxml>");
    Chart::from_xml(format!("settle_{l}"), xml)
}

/// `start` moving on `go` to `quiet`, whose entry raises `r` internal
/// events that no row takes: 2 states.
pub fn quiet_raises(r: usize) -> Chart {
    let mut xml = open("start");
    xml.push_str(r#"<state id="start"><transition event="go" target="quiet"/></state>"#);
    xml.push_str(r#"<state id="quiet"><onentry>"#);
    for i in 0..r {
        let _ = write!(xml, r#"<raise event="quiet.e{i}"/>"#);
    }
    xml.push_str("</onentry></state></scxml>");
    Chart::from_xml(format!("quiet_raises_{r}"), xml)
}

/// The name of `len` bytes, at least 2, of the `i`th event that
/// [`long_raises`] raises: `e` and `i` padded with zeros.
pub fn long_raise(i: usize, len: usize) -> String {
    format!("e{i:0>width$}", width = len - 1)
}

/// [`quiet_raises`] with every raised name [`long_raise`]`(i, len)`, `len`
/// bytes long, so that names that fit in an inline string and names that
/// do not are raised and queued alike: 2 states.
pub fn long_raises(r: usize, len: usize) -> Chart {
    let mut xml = open("start");
    xml.push_str(r#"<state id="start"><transition event="go" target="quiet"/></state>"#);
    xml.push_str(r#"<state id="quiet"><onentry>"#);
    for i in 0..r {
        let _ = write!(xml, r#"<raise event="{}"/>"#, long_raise(i, len));
    }
    xml.push_str("</onentry></state></scxml>");
    Chart::from_xml(format!("long_raises_{r}x{len}"), xml)
}

/// The id of `len` bytes that [`long_ids`] gives its compound state.
pub fn long_id(len: usize) -> String {
    "c".repeat(len)
}

/// `start` moving on `go` into a compound state whose id is `len` bytes
/// long and whose first child is final, so that the step enters it,
/// completes it and takes its done event, `done.state.<id>`, 11 bytes
/// longer than the id, to `after`: 4 states.
pub fn long_ids(len: usize) -> Chart {
    let id = long_id(len);
    let mut xml = open("start");
    let _ = write!(
        xml,
        r#"<state id="start"><transition event="go" target="{id}"/></state><state id="{id}" initial="f"><final id="f"/><transition event="done.state.{id}" target="after"/></state><state id="after"/></scxml>"#
    );
    Chart::from_xml(format!("long_ids_{len}"), xml)
}

/// `d` nested compound states, `n0` outermost, the innermost holding
/// `leaf` at depth `d`, which moves on `out` to `side`, a sibling of `n0`:
/// `d + 2` states.
pub fn deep(d: usize) -> Chart {
    let mut xml = open("n0");
    for i in 0..d {
        let child = if i + 1 < d {
            format!("n{}", i + 1)
        } else {
            "leaf".to_string()
        };
        let _ = write!(xml, r#"<state id="n{i}" initial="{child}">"#);
    }
    xml.push_str(r#"<state id="leaf"><transition event="out" target="side"/></state>"#);
    for _ in 0..d {
        xml.push_str("</state>");
    }
    xml.push_str(r#"<state id="side"/></scxml>"#);
    Chart::from_xml(format!("deep_{d}"), xml)
}

/// `work`, a compound state holding a deep history state `h` and a
/// parallel state `p` of `k` regions of two states, left on `pause` for
/// `paused`, which re-enters it through `h` on `resume`: `2k + 5` states.
pub fn deep_history(k: usize) -> Chart {
    let mut xml = open("work");
    xml.push_str(r#"<state id="work" initial="p"><history id="h" type="deep"><transition target="p"/></history><parallel id="p">"#);
    regions(&mut xml, k, false);
    xml.push_str(r#"</parallel><transition event="pause" target="paused"/></state>"#);
    xml.push_str(r#"<state id="paused"><transition event="resume" target="h"/></state></scxml>"#);
    Chart::from_xml(format!("deep_history_{k}"), xml)
}

/// The event each row of [`many_rows`] takes: five dotted segments.
pub fn row_event(i: usize) -> String {
    format!("order.part.three.four.e{i}")
}

/// The descriptor each row of [`prefix_rows`] writes, one segment shorter
/// than the event it matches by prefix.
pub fn prefix_descriptor(i: usize) -> String {
    format!("order.part.three.e{i}")
}

/// The event that matches the last row of [`prefix_rows`] by prefix.
pub fn prefix_event(r: usize) -> String {
    format!("{}.four", prefix_descriptor(r - 1))
}

/// One leaf `m` with `r` rows to `done`, each on its own five-segment
/// dotted name: 2 states.
pub fn many_rows(r: usize) -> Chart {
    rows_chart(format!("many_rows_{r}"), (0..r).map(row_event))
}

/// [`many_rows`] with each descriptor one segment shorter, so that the
/// event of the last row matches it as a prefix: 2 states.
pub fn prefix_rows(r: usize) -> Chart {
    rows_chart(format!("prefix_rows_{r}"), (0..r).map(prefix_descriptor))
}

fn rows_chart(label: String, descriptors: impl Iterator<Item = String>) -> Chart {
    let mut xml = open("m");
    xml.push_str(r#"<state id="m">"#);
    for d in descriptors {
        let _ = write!(xml, r#"<transition event="{d}" target="done"/>"#);
    }
    xml.push_str(r#"</state><state id="done"/></scxml>"#);
    Chart::from_xml(label, xml)
}

/// `start` with one row on `go` whose target list names one state in each
/// of the `n` regions of the parallel state `p`, each region `r{i}` holding
/// `a{i}`: `2n + 2` states.
pub fn one_target_per_region(n: usize) -> Chart {
    let mut xml = open("start");
    let targets: Vec<String> = (0..n).map(|i| format!("a{i}")).collect();
    let _ = write!(
        xml,
        r#"<state id="start"><transition event="go" target="{}"/></state><parallel id="p">"#,
        targets.join(" ")
    );
    for i in 0..n {
        let _ = write!(
            xml,
            r#"<state id="r{i}" initial="a{i}"><state id="a{i}"/></state>"#
        );
    }
    xml.push_str("</parallel></scxml>");
    Chart::from_xml(format!("one_target_per_region_{n}"), xml)
}

/// A parallel state of `regions` regions of `depth` states each, every
/// state moving to the next of its region on `next`: `regions * (depth +
/// 1) + 1` states.
pub fn parallel(regions: usize, depth: usize) -> Chart {
    let mut xml = open("par");
    xml.push_str(r#"<parallel id="par">"#);
    for r in 0..regions {
        let _ = write!(xml, r#"<state id="region{r}" initial="r{r}_s0">"#);
        for d in 0..depth {
            let next = (d + 1) % depth;
            let _ = write!(
                xml,
                r#"<state id="r{r}_s{d}"><transition event="next" target="r{r}_s{next}"/></state>"#
            );
        }
        xml.push_str("</state>");
    }
    xml.push_str("</parallel></scxml>");
    Chart::from_xml(format!("parallel_{regions}x{depth}"), xml)
}

/// The example charts measured as they are, by name.
pub const EXAMPLES: [(&str, &str); 3] = [
    (
        "document_lifecycle",
        include_str!("../../examples/document_lifecycle.scxml"),
    ),
    (
        "history_modes",
        include_str!("../../examples/history_modes.scxml"),
    ),
    (
        "parallel_checks",
        include_str!("../../examples/parallel_checks.scxml"),
    ),
];

/// The example chart `name` of [`EXAMPLES`].
pub fn example(name: &str) -> Chart {
    let (_, xml) = EXAMPLES
        .iter()
        .find(|(n, _)| *n == name)
        .unwrap_or_else(|| panic!("no example {name}"));
    Chart::from_xml(name, (*xml).to_string())
}
