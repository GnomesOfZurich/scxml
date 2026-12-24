//! What the code generator's tests share: the charts under test, generation,
//! one working directory for each test and chart, a deadline on every child
//! process, the event scripts of the differential with the interpreter's side
//! of them, and a driver that links one generated module and replays a script
//! on it.
//!
//! Seven test files include this module by `#[path]`: `tests/codegen.rs`,
//! `tests/codegen_differential.rs`, `tests/generated_modules.rs`,
//! `tests/generated_properties.rs`, `tests/interpret_fire_available.rs`,
//! `tests/type_shapes.rs` and `tests/w3c_conformance.rs`. Each declares it
//! `pub`, so that an item one of them does not use is not dead code, and each
//! declares `tests/common/examples.rs` as its module `examples`, which this
//! one reads the examples through.

use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use scxml::codegen::{CodegenOptions, EngineMode, generate, generate_engine};
use scxml::{ResolvedChart, parse_xml, resolve};

// The guard answers both engines read, also written into every driver.
#[path = "script.rs"]
pub mod script;

pub const SYNTHETIC: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="synthetic" initial="boot">
  <state id="boot"><transition target="work"/></state>
  <state id="work" initial="split">
    <history id="h_deep" type="deep">
      <transition target="split"><raise event="defaulted"/></transition>
    </history>
    <history id="h_shallow" type="shallow"><transition target="split"/></history>
    <onentry><raise event="entered_work"/></onentry>
    <onexit><log label="leaving work" expr="x"/></onexit>
    <parallel id="split">
      <state id="left" initial="l1">
        <state id="l1"><transition event="l_go" target="l2" cond="may_go"/></state>
        <state id="l2"><transition event="l_done" target="l_end"/></state>
        <final id="l_end"/>
      </state>
      <state id="right" initial="r1">
        <state id="r1"><transition event="r_go" target="r_end"/></state>
        <final id="r_end"/>
      </state>
      <transition event="done.state.split" target="joined"/>
    </parallel>
    <state id="joined">
      <onentry><raise event="joined_up"/></onentry>
      <transition event="again" target="split" type="internal"/>
      <transition event="stay"/>
      <transition event="joined_up" target="paused" cond="eager"/>
      <transition event="*" cond="a very long guard text that goes on and on and on, well past a hundred columns of a rustfmt line"/>
    </state>
    <transition event="pause" target="paused"/>
    <transition event="tick" cond="noisy"><raise event="ticked"/></transition>
  </state>
  <state id="paused">
    <transition event="resume_deep" target="h_deep"/>
    <transition event="resume_shallow" target="h_shallow"/>
    <transition event="stop other.event" target="end"/>
  </state>
  <final id="end"/>
</scxml>"#;

/// History states without a default transition: entered with nothing
/// recorded, each takes its parent's default entry.
pub const BARE_HISTORY: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="bare_history" initial="x">
  <state id="x">
    <transition event="go" target="h"/>
    <transition event="deep" target="hd"/>
  </state>
  <state id="p" initial="b">
    <history id="h"/>
    <history id="hd" type="deep"/>
    <state id="a"><transition event="next" target="b"/></state>
    <state id="b" initial="b1">
      <state id="b1"><transition event="next" target="b2"/></state>
      <state id="b2"><transition event="next" target="a"/></state>
    </state>
    <transition event="out" target="x"/>
  </state>
</scxml>"#;

pub const LIVELOCK: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="livelock" initial="a">
  <state id="a"><transition target="b"/></state>
  <state id="b"><transition target="a"/></state>
</scxml>"#;

/// A chart of one transition, whose `ROWS` table holds a lone row.
pub const ONE_ROW: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="one_row" initial="a">
  <state id="a"><transition event="go" target="b"/></state>
  <state id="b"/>
</scxml>"#;

/// A chart of no transition, whose `ROWS` table is empty.
pub const NO_ROWS: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="no_rows" initial="only">
  <state id="only"/>
</scxml>"#;

/// The compound state `p`, whose initial names `h0`, the first of three
/// history children that write no transition, beside the parallel state `a`
/// of four regions, each holding one atomic state; the chart starts in `p`,
/// and `out` and `back` leave it and enter it again.
pub const INITIAL_HISTORY: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="initial_history" initial="p">
  <state id="p" initial="h0">
    <history id="h0"/>
    <history id="h1"/>
    <history id="h2" type="deep"/>
    <parallel id="a">
      <state id="r0"><state id="c0"/></state>
      <state id="r1"><state id="c1"/></state>
      <state id="r2"><state id="c2"/></state>
      <state id="r3"><state id="c3"/></state>
    </parallel>
    <transition event="out" target="x"/>
  </state>
  <state id="x"><transition event="back" target="p"/></state>
</scxml>"#;

/// `go` enters `h1`, whose default names `k`, whose initial names the
/// history state `h2`, whose default names `k2`; `back` leaves `p`, so that
/// the next `go` restores both records.
pub const DEFAULT_PATH: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="default_path" initial="s">
  <state id="s"><transition event="go" target="h1"/></state>
  <state id="p" initial="x">
    <history id="h1"><transition target="k"><log label="h1"/></transition></history>
    <state id="x"/>
    <state id="k" initial="h2">
      <history id="h2"><transition target="k2"><log label="h2"/></transition></history>
      <state id="k1"/>
      <state id="k2"/>
    </state>
    <transition event="back" target="s"/>
  </state>
</scxml>"#;

/// `s`, whose `go` enters the history state `ph` and whose `into` enters
/// `c`, beside `c`, whose initial names `ph`, the history child of the
/// parallel state `q` of the atomic regions `r1` to `r<regions>`; `ph`
/// writes `r1` as its default, and `back` leaves `c` for `s`.
pub fn region_default(regions: usize) -> String {
    let mut xml = String::from(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="region_default" initial="s"><state id="s"><transition event="go" target="ph"/><transition event="into" target="c"/></state><state id="c" initial="ph"><parallel id="q"><history id="ph"><transition target="r1"/></history>"#,
    );
    for i in 1..=regions {
        xml.push_str(&format!(r#"<state id="r{i}"/>"#));
    }
    xml.push_str(r#"</parallel><transition event="back" target="s"/></state></scxml>"#);
    xml
}

/// The chart `xml`, parsed and resolved; a refusal fails the test with the
/// chart's `name`.
pub fn from_xml(name: &str, xml: &str) -> ResolvedChart {
    let chart = parse_xml(xml).unwrap_or_else(|e| panic!("{name} does not parse: {e}"));
    resolve(&chart).unwrap_or_else(|e| panic!("{name} does not resolve: {e}"))
}

/// The shapes the differential must reach, each in a run of its own: a
/// history default whose action runs before anything is recorded (`hold`),
/// a real internal transition of a compound state (`inner`), two regions
/// that answer one event with overlapping exit sets, the earlier kept
/// (`both`) and the earlier displaced by a deeper source (`both3`), and an
/// eventless chain after an event (`go`).
pub const COVERAGE: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="coverage" initial="idle">
  <state id="idle">
    <transition event="go" target="chain1"/>
    <transition event="enter" target="hold"/>
    <transition event="split" target="duo"/>
  </state>
  <state id="chain1"><transition target="chain2"/></state>
  <state id="chain2"><transition target="chain3"/></state>
  <state id="chain3"><transition event="back" target="idle"/></state>
  <state id="room" initial="r1">
    <onexit><log label="room out"/></onexit>
    <history id="hold"><transition target="r2"><log label="defaulted"/></transition></history>
    <state id="r1"><transition event="next" target="r2"/></state>
    <state id="r2"><transition event="next" target="r1"/></state>
    <transition event="inner" type="internal" target="r1"><log label="internal"/></transition>
    <transition event="leave" target="idle"/>
  </state>
  <parallel id="duo">
    <state id="left" initial="la">
      <state id="la"><transition event="both" target="lb"/></state>
      <state id="lb"/>
    </state>
    <state id="right" initial="ra">
      <state id="ra">
        <transition event="both" target="idle"/>
        <transition event="both3" target="rb"/>
      </state>
      <state id="rb"/>
    </state>
    <transition event="both3" target="idle"/>
    <transition event="leave" target="idle"/>
  </parallel>
</scxml>"#;

/// A parallel state of four regions with three history children, one deep
/// and two shallow, one of which writes a default naming one region; `out` leaves it and each
/// of `deep`, `shallow` and `written` enters it again through one of them.
pub const PARALLEL_HISTORY: &str = r#"
<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="parallel_history" initial="p">
  <parallel id="p">
    <history id="hd" type="deep"/>
    <history id="hs"/>
    <history id="hw"><transition target="rb"/></history>
    <state id="ra" initial="a1">
      <state id="a1"><transition event="step" target="a2"/></state>
      <state id="a2" initial="a21"><state id="a21"><transition event="step" target="a22"/></state><state id="a22"/></state>
    </state>
    <state id="rb" initial="b1">
      <state id="b1"><transition event="step" target="b2"/></state>
      <state id="b2"/>
    </state>
    <state id="rc" initial="c1">
      <state id="c1"><transition event="turn" target="c2"/></state>
      <state id="c2"/>
    </state>
    <state id="rd"><state id="d1"/></state>
    <transition event="out" target="o"/>
  </parallel>
  <state id="o">
    <transition event="deep" target="hd"/>
    <transition event="shallow" target="hs"/>
    <transition event="written" target="hw"/>
  </state>
</scxml>"#;

/// The charts of the interpreter's tests of the domain of a row into a
/// history state from inside its parent, each under its name: a record and
/// a default below the source's parent, an internal row, a default below
/// the parent of a source deeper still, one region beside another, and the
/// chart of the Appendix D note.
pub const HISTORY_DOMAIN: [(&str, &str, &str); 6] = [
    (
        "restored_below",
        "C",
        r#"<state id="C" initial="m"><onentry><log label="C in"/></onentry>
             <history id="h" type="deep"/>
             <state id="m" initial="x"><onentry><log label="m in"/></onentry><onexit><log label="m out"/></onexit>
               <state id="x"><onexit><log label="x out"/></onexit><transition event="e" target="h"/><transition event="to_y" target="y"/></state>
               <state id="y"><onentry><log label="y in"/></onentry></state>
             </state>
             <transition event="out" target="z"/>
           </state>
           <state id="z"><transition event="back_x" target="x"/></state>"#,
    ),
    (
        "default_below",
        "C",
        r#"<state id="C" initial="m">
             <history id="h" type="deep"><transition target="y"/></history>
             <state id="m" initial="x"><onentry><log label="m in"/></onentry><onexit><log label="m out"/></onexit>
               <state id="x"><transition event="e" target="h"/><transition event="to_y" target="y"/></state>
               <state id="y"><transition event="to_x" target="x"/></state>
             </state>
           </state>"#,
    ),
    (
        "internal_history_row",
        "Q",
        r#"<state id="Q" initial="S">
             <history id="h" type="deep"/>
             <state id="S" initial="s1"><onentry><log label="S in"/></onentry><onexit><log label="S out"/></onexit>
               <transition event="e" type="internal" target="h"/>
               <state id="s1"><transition event="to_s2" target="s2"/></state>
               <state id="s2"/>
             </state>
             <transition event="out" target="z"/>
           </state>
           <state id="z"><transition event="back" target="s1"/></state>"#,
    ),
    (
        "default_below_parent",
        "p",
        r#"<state id="p" initial="a">
             <history id="h"/>
             <state id="q"><onentry><log label="q in"/></onentry><onexit><log label="q out"/></onexit>
               <state id="a"><transition event="to_b" target="b"/></state>
               <state id="b"><transition event="go" target="h"/></state>
             </state>
           </state>"#,
    ),
    (
        "history_beside_region",
        "C",
        r#"<state id="C">
             <history id="h" type="deep"><transition target="a1b"/></history>
             <parallel id="P">
               <state id="R1"><state id="a1"><transition event="e" target="h"/></state><state id="a1b"><transition event="back" target="a1"/></state></state>
               <state id="R2"><state id="a2"><transition event="e" target="a2b"/></state><state id="a2b"><transition event="back" target="a2"/></state></state>
             </parallel>
           </state>"#,
    ),
    (
        "appendix_d",
        "s0",
        r#"<state id="s0"><transition event="go" target="a1"/></state>
           <state id="P">
             <transition event="quit" target="end"/>
             <history id="h" type="deep"><transition target="b1"/></history>
             <parallel id="Q"><onentry><log label="Q in"/></onentry>
               <state id="R1" initial="a2"><state id="a1"/><state id="a2"/></state>
               <state id="R2"><state id="b1"><onentry><log label="b1 in"/></onentry><transition event="again" target="h"/><transition event="next" target="b2"/></state><state id="b2"><transition event="prev" target="b1"/></state></state>
             </parallel>
           </state>
           <final id="end"/>"#,
    ),
];

/// The charts of delays and of content, each under its name: an eventless
/// delayed row beside an event, a self-transition that restarts a timer,
/// a raise inside an `<if>` and a send to `#_internal`, the content of a
/// history default beside a child's entry action, and initial content.
pub const DELAYS_AND_CONTENT: [(&str, &str, &str); 6] = [
    (
        "waiting",
        "w",
        r#"<state id="w"><transition target="expired" delay="PT48H"/><transition event="leave" target="other"/></state>
           <state id="other"><transition event="back" target="w"/></state>
           <final id="expired"/>"#,
    ),
    (
        "timed",
        "a",
        r#"<state id="a"><transition event="timeout" target="b" delay="PT1M"/><transition event="again" target="a"/><transition event="go" target="b"/></state>
           <state id="b"><transition event="timeout" target="c" delay="PT5M"/><transition event="wait" target="b"/></state>
           <state id="c"><transition event="again" target="a"/></state>"#,
    ),
    (
        "raise_in_if",
        "idle",
        r##"<state id="idle"><transition event="start" target="s"/></state>
           <state id="s"><onentry><if cond="c"><raise event="go"/></if><send event="sent" target="#_internal"/></onentry>
             <transition event="go" cond="ready" target="t"/><transition event="sent" target="u"/></state>
           <state id="t"><transition event="back" target="idle"/></state>
           <state id="u"><transition event="back" target="idle"/></state>"##,
    ),
    (
        "internal_send",
        "idle",
        r##"<state id="idle"><transition event="start" target="s"/></state>
           <state id="s"><onentry><send event="go" target="#_internal"/></onentry><transition event="go" target="t"/></state>
           <state id="t"><transition event="back" target="idle"/></state>"##,
    ),
    (
        "history_content",
        "out",
        r#"<state id="out"><transition event="go" target="h"/></state>
           <state id="p" initial="a"><onentry><log label="p"/></onentry>
             <history id="h"><transition target="c"><log label="h"/></transition></history>
             <state id="a"><transition event="back" target="h"/></state>
             <state id="c"><onentry><log label="c"/></onentry><transition event="to_a" target="a"/></state>
             <transition event="leave" target="out"/>
           </state>"#,
    ),
    (
        "initial_content",
        "out",
        r#"<state id="out"><transition event="go" target="p"/><transition event="to_a" target="a"/><transition event="to_h" target="h"/></state>
           <state id="p"><onentry><log label="p"/></onentry>
             <initial><transition target="a"><log label="init"/></transition></initial>
             <history id="h"/>
             <state id="a"><onentry><log label="a"/></onentry><transition event="next" target="b"/></state>
             <state id="b"><transition event="leave" target="out"/></state>
           </state>"#,
    ),
];

/// The chart `body` under an `<scxml>` root named `name` whose initial is
/// `initial`, parsed and resolved.
pub fn lowered(name: &str, initial: &str, body: &str) -> ResolvedChart {
    from_xml(
        name,
        &format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="{name}" initial="{initial}">{body}</scxml>"#
        ),
    )
}

/// The charts under test: every example, then the synthetic ones, among
/// them four whose entries meet a history state: through the chart's
/// initial, through a default that names one region of two or of 2,000,
/// and through a default that names a compound state whose initial names
/// another history state; then the shapes the differential must reach, the
/// charts of the domain of a row into a history state ([`HISTORY_DOMAIN`])
/// and those of delays and content ([`DELAYS_AND_CONTENT`]).
pub fn charts() -> Vec<(String, ResolvedChart)> {
    let mut out = super::examples::all_resolved();
    out.push(("synthetic".into(), from_xml("synthetic", SYNTHETIC)));
    out.push((
        "bare_history".into(),
        from_xml("bare_history", BARE_HISTORY),
    ));
    out.push(("livelock".into(), from_xml("livelock", LIVELOCK)));
    out.push(("one_row".into(), from_xml("one_row", ONE_ROW)));
    out.push(("no_rows".into(), from_xml("no_rows", NO_ROWS)));
    out.push((
        "initial_history".into(),
        from_xml("initial_history", INITIAL_HISTORY),
    ));
    out.push((
        "region_default".into(),
        from_xml("region_default", &region_default(2)),
    ));
    out.push((
        "region_default_wide".into(),
        from_xml("region_default_wide", &region_default(2_000)),
    ));
    out.push((
        "default_path".into(),
        from_xml("default_path", DEFAULT_PATH),
    ));
    out.push(("coverage".into(), from_xml("coverage", COVERAGE)));
    out.push((
        "parallel_history".into(),
        from_xml("parallel_history", PARALLEL_HISTORY),
    ));
    for (name, initial, body) in HISTORY_DOMAIN.into_iter().chain(DELAYS_AND_CONTENT) {
        out.push((name.to_string(), lowered(name, initial, body)));
    }
    out
}

/// A chart drawn from `seed`: a tree of at most three levels of atomic,
/// compound, parallel and final states and history states, with
/// transitions on four events, some guarded, eventless or targetless, some
/// to a history state, among them rows from inside a history state's parent,
/// some with a delay or with content, and entry and exit actions that log,
/// raise, send to `#_internal`, or raise inside an `<if>` or log inside a
/// `<foreach>`; history defaults with content, and initial content. A
/// compound state's
/// `initial` may name a deeper descendant than its first child, and a
/// history default any descendant of its parent, so that a row into a
/// history state from inside its parent takes a domain below the one its
/// targets as written give. `None` when the chart drawn does not resolve.
pub fn generated_chart(seed: u64) -> Option<ResolvedChart> {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut drawn = Gen {
        states: Vec::new(),
        parents: Vec::new(),
        histories: Vec::new(),
    };
    let mut body = String::new();
    let top = 2 + rng.below(3);
    for _ in 0..top {
        body.push_str(&drawn.state(&mut rng, 0, None));
    }
    // Transitions are drawn once every id is known.
    let ids: Vec<String> = drawn.states.iter().map(|(id, _)| id.clone()).collect();
    for (n, (id, kind)) in drawn.states.iter().enumerate() {
        if *kind == "final" {
            continue;
        }
        // The history states whose parent holds this state.
        let inside: Vec<&String> = drawn
            .histories
            .iter()
            .filter(|(_, parent)| drawn.holds(*parent, n))
            .map(|(h, _)| h)
            .collect();
        let mut rows = String::new();
        for _ in 0..rng.below(4) {
            let event = match rng.below(10) {
                0 => String::new(),
                n => format!(r#" event="{}""#, ["a", "b", "c", "d"][n % 4]),
            };
            let cond = if rng.below(4) == 0 {
                format!(r#" cond="g{}""#, rng.below(3))
            } else {
                String::new()
            };
            let target = match rng.below(10) {
                0 => String::new(),
                1 if !drawn.histories.is_empty() => {
                    let (h, _) = &drawn.histories[rng.below(drawn.histories.len())];
                    format!(r#" target="{h}""#)
                }
                2..=4 if !inside.is_empty() => {
                    format!(r#" target="{}""#, inside[rng.below(inside.len())])
                }
                _ => format!(r#" target="{}""#, ids[rng.below(ids.len())]),
            };
            let delay = if rng.below(8) == 0 {
                format!(r#" delay="PT{}M""#, 1 + rng.below(3))
            } else {
                String::new()
            };
            let content = match rng.below(12) {
                0 => r#"<log label="row"/>"#.to_string(),
                1 => format!(r#"<raise event="{}"/>"#, ["a", "b", "c", "d"][rng.below(4)]),
                _ => String::new(),
            };
            rows.push_str(&format!(
                "<transition{event}{cond}{target}{delay}>{content}</transition>"
            ));
        }
        body = body.replace(&format!("<!--rows {id}-->"), &rows);
    }
    let xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" name="generated_{seed}">{body}</scxml>"#
    );
    let chart = parse_xml(&xml).ok()?;
    resolve(&chart).ok()
}

/// What `generated_chart` has drawn so far: each state's id and kind, the
/// position of its parent, and the history states' ids with their parents'
/// positions.
struct Gen {
    states: Vec<(String, &'static str)>,
    parents: Vec<Option<usize>>,
    histories: Vec<(String, usize)>,
}

impl Gen {
    /// Whether the state at `a` is a proper ancestor of the state at `d`.
    fn holds(&self, a: usize, d: usize) -> bool {
        let mut cur = self.parents[d];
        while let Some(p) = cur {
            if p == a {
                return true;
            }
            cur = self.parents[p];
        }
        false
    }

    /// A top-level compound state whose deep history's default names the
    /// second leaf of its compound child, whose first leaf enters that
    /// history on one of the events: a row whose domain, the child, lies
    /// below the one its targets as written give, the top-level state, with
    /// an entry and an exit action on the child between the two.
    fn below_upper(&mut self, rng: &mut Rng) -> String {
        let at = self.states.len();
        let ids: Vec<String> = (at..at + 4).map(|n| format!("s{n}")).collect();
        let (p, m, x, y) = (&ids[0], &ids[1], &ids[2], &ids[3]);
        for (n, kind, parent) in [
            (0, "compound", None),
            (1, "compound", Some(at)),
            (2, "atomic", Some(at + 1)),
            (3, "atomic", Some(at + 1)),
        ] {
            self.states.push((ids[n].clone(), kind));
            self.parents.push(parent);
        }
        let h = format!("h{}", self.histories.len());
        self.histories.push((h.clone(), at));
        let event = ["a", "b", "c", "d"][rng.below(4)];
        format!(
            r#"<state id="{p}" initial="{m}"><history id="{h}" type="deep"><transition target="{y}"/></history><state id="{m}" initial="{x}"><onentry><log label="in"/></onentry><onexit><log label="out"/></onexit><state id="{x}"><transition event="{event}" target="{h}"/><!--rows {x}--></state><state id="{y}"><!--rows {y}--></state><!--rows {m}--></state><!--rows {p}--></state>"#
        )
    }

    /// One state at `depth` below the state at `parent`, with what it holds,
    /// as XML.
    fn state(&mut self, rng: &mut Rng, depth: usize, parent: Option<usize>) -> String {
        if depth == 0 && rng.below(5) == 0 {
            return self.below_upper(rng);
        }
        let at = self.states.len();
        let id = format!("s{at}");
        let roll = rng.below(20);
        let kind = match (depth, roll) {
            (2.., _) | (_, 0..=9) => "atomic",
            (_, 10..=14) => "compound",
            (_, 15..=17) => "parallel",
            _ => "final",
        };
        self.states.push((id.clone(), kind));
        self.parents.push(parent);
        let actions = |rng: &mut Rng, tag: &str| {
            let event = ["a", "b", "c", "d"][rng.below(4)];
            match rng.below(16) {
                0..=3 => format!(r#"<{tag}><log label="{tag}"/></{tag}>"#),
                4..=7 => format!(r#"<{tag}><raise event="{event}"/></{tag}>"#),
                8 => format!(r##"<{tag}><send event="{event}" target="#_internal"/></{tag}>"##),
                9 => format!(r#"<{tag}><if cond="g1"><raise event="{event}"/></if></{tag}>"#),
                10 => format!(
                    r#"<{tag}><foreach array="xs" item="x"><log label="each"/></foreach></{tag}>"#
                ),
                _ => String::new(),
            }
        };
        let entry = actions(rng, "onentry");
        let exit = actions(rng, "onexit");
        let rows = format!("<!--rows {id}-->");
        match kind {
            "final" => format!(r#"<final id="{id}">{entry}{exit}</final>"#),
            "atomic" => format!(r#"<state id="{id}">{entry}{exit}{rows}</state>"#),
            _ => {
                let n = 2 + rng.below(2);
                let mut kids = String::new();
                for _ in 0..n {
                    kids.push_str(&self.state(rng, depth + 1, Some(at)));
                }
                // The descendants drawn below this state, any of which an
                // initial or a history default may name.
                let below: Vec<String> = self.states[at + 1..]
                    .iter()
                    .map(|(d, _)| d.clone())
                    .collect();
                let (initial, initial_content) = match (kind, rng.below(6)) {
                    ("compound", 0 | 1) => (
                        format!(r#" initial="{}""#, below[rng.below(below.len())]),
                        String::new(),
                    ),
                    ("compound", 2) => (
                        String::new(),
                        format!(
                            r#"<initial><transition target="{}"><log label="init"/></transition></initial>"#,
                            below[rng.below(below.len())]
                        ),
                    ),
                    _ => (String::new(), String::new()),
                };
                if rng.below(3) == 0 {
                    let h = format!("h{}", self.histories.len());
                    let deep = if rng.below(2) == 0 {
                        r#" type="deep""#
                    } else {
                        ""
                    };
                    let content = match rng.below(3) {
                        0 => r#"<log label="defaulted"/>"#.to_string(),
                        1 => format!(r#"<raise event="{}"/>"#, ["a", "b", "c", "d"][rng.below(4)]),
                        _ => String::new(),
                    };
                    let default = match rng.below(2) {
                        0 => format!(
                            r#"<transition target="{}">{content}</transition>"#,
                            below[rng.below(below.len())]
                        ),
                        _ => String::new(),
                    };
                    kids.push_str(&format!(r#"<history id="{h}"{deep}>{default}</history>"#));
                    self.histories.push((h, at));
                }
                let tag = if kind == "parallel" {
                    "parallel"
                } else {
                    "state"
                };
                format!(
                    r#"<{tag} id="{id}"{initial}>{entry}{exit}{initial_content}{kids}{rows}</{tag}>"#
                )
            }
        }
    }
}

/// The module generated from `ir`, labelled as `<name>.scxml`.
pub fn gen_source(name: &str, ir: &ResolvedChart) -> String {
    generate(
        ir,
        &CodegenOptions::default().with_source(format!("{name}.scxml")),
    )
    .unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The path at which a chart module generated in shared mode reaches its engine here: the
/// engine is its sibling module.
pub const ENGINE_PATH: &str = "super::engine";

/// The options of a chart module generated in shared mode, labelled as `<name>.scxml`.
pub fn shared_opts(name: &str) -> CodegenOptions {
    CodegenOptions::default()
        .with_source(format!("{name}.scxml"))
        .with_engine(EngineMode::Shared(ENGINE_PATH.into()))
}

/// The module generated from `ir` in shared mode, labelled as `<name>.scxml`.
pub fn gen_shared_source(name: &str, ir: &ResolvedChart) -> String {
    generate(ir, &shared_opts(name)).unwrap_or_else(|e| panic!("{name}: {e}"))
}

/// The shared engine, without the snapshot form.
pub fn gen_engine() -> String {
    generate_engine(&CodegenOptions::default()).unwrap_or_else(|e| panic!("the engine: {e}"))
}

/// The working directory of the test `test` for the chart `chart`, one for
/// each pair, so that two tests never write into one directory.
pub fn work_dir(test: &str, chart: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("codegen-{test}-{chart}"));
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    dir
}

/// Write `contents` to `file` in `dir`: under a temporary name first, then
/// renamed into place, so that no reader sees a file half written.
pub fn write_into(dir: &Path, file: &str, contents: &str) -> PathBuf {
    let path = dir.join(file);
    let temp = dir.join(format!("{file}.{}.tmp", std::process::id()));
    std::fs::write(&temp, contents).unwrap_or_else(|e| panic!("{}: {e}", temp.display()));
    std::fs::rename(&temp, &path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    path
}

/// `rustc`, or the compiler `RUSTC` names.
///
/// A codegen test that runs it carries `#[cfg_attr(coverage, ignore = ...)]`:
/// `scripts/ci/coverage.sh` builds the tests with `--cfg coverage`, the code
/// such a test compiles is not instrumented, and the test jobs run it. The
/// one exception is `tests/w3c_conformance.rs`, which is not marked: it
/// compiles every document in one rustc run, and the interpreter coverage
/// it gives no other test does.
pub fn rustc() -> Command {
    Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
}

/// How long one child process, `rustc`, `rustfmt` or a driver, may run.
/// It is a hang guard, sized for a runner loaded with other builds, and
/// makes no claim on how fast the child is: the tests judge the generated
/// module by counted work.
pub const DEADLINE: Duration = Duration::from_secs(180);

/// How long the compile of a driver may run: a module of thousands of
/// states, its typed view among them, takes longer than [`DEADLINE`] while
/// the other tests of its binary compile beside it. It is a hang guard,
/// sized for a runner loaded with other builds, and makes no claim on how
/// fast rustc compiles the module.
pub const COMPILE_DEADLINE: Duration = Duration::from_secs(900);

/// Run `command` to its end and return what it wrote. A child still running
/// at [`DEADLINE`] is killed, and the error names `what`.
pub fn output_within(command: &mut Command, what: &str) -> Result<Output, String> {
    output_within_for(command, what, DEADLINE)
}

/// [`output_within`] with the deadline `deadline`, for a child whose work
/// grows with what it is given, as the compile of many modules at once.
pub fn output_within_for(
    command: &mut Command,
    what: &str,
    deadline: Duration,
) -> Result<Output, String> {
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{what} does not start: {e}"))?;
    let stdout = child.stdout.take().map(drain);
    let stderr = child.stderr.take().map(drain);
    let started = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if started.elapsed() < deadline => {
                std::thread::sleep(Duration::from_millis(10));
            }
            Ok(None) => {
                let killed = child.kill().and_then(|()| child.wait());
                return Err(format!(
                    "{what} was killed at its deadline of {} s ({killed:?})",
                    deadline.as_secs()
                ));
            }
            Err(e) => return Err(format!("{what}: {e}")),
        }
    };
    let joined = |reader: Option<JoinHandle<Vec<u8>>>| {
        reader.map_or_else(Vec::new, |r| r.join().unwrap_or_default())
    };
    Ok(Output {
        status,
        stdout: joined(stdout),
        stderr: joined(stderr),
    })
}

/// A thread that reads `pipe` to its end, so that a child never blocks on a
/// full pipe while the caller waits for it.
fn drain(mut pipe: impl Read + Send + 'static) -> JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = pipe.read_to_end(&mut bytes);
        bytes
    })
}

/// The runs of each script and the events of each run.
pub const RUNS: usize = 100;
pub const STEPS: usize = 30;

/// The seed of the script of the chart at position 0 of [`charts`]; each
/// later position adds 1,000. The examples come first, in name order, so an
/// example's script is the same whichever test replays it.
pub const SEED_BASE: u64 = 0xc0de_0000;

/// The names every script draws from beside the chart's catalogue: a name no
/// chart knows, a name below a descriptor, two done events and a raised name.
pub const ADDED_NAMES: [&str; 5] = [
    "no_such_event",
    "other.event.sub",
    "done.state.left",
    "done.state.work",
    "defaulted",
];

/// The seed of the script of the chart at `position` of [`charts`].
pub fn seed_of(position: usize) -> u64 {
    SEED_BASE + (position as u64) * 1000
}

/// A small deterministic generator (xorshift64*).
pub struct Rng(pub u64);

impl Rng {
    /// A number below `n`.
    pub fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        let v = self.0.wrapping_mul(0x2545_F491_4F6C_DD1D);
        (v >> 33) as usize % n
    }
}

/// The script both engines replay: for each run a seed line, then event
/// names drawn from the catalogue, each also with `.sub` after it, which its
/// descriptor takes as a prefix, and with `x` after it, which it does not
/// take, and from [`ADDED_NAMES`].
///
/// For a chart with a delayed row, each line is followed by `TIMERS`, and
/// one line in four by `FIRE` of a delayed row drawn from a generator of its
/// own, so that the event lines stay those of the chart without delays. For
/// a chart whose content a step refuses ([`marked`]), each run starts with
/// `BEGIN` and each event is taken through `LOOP`, so that the caller runs
/// the content.
pub fn script_for(ir: &ResolvedChart, seed: u64) -> String {
    let mut names: Vec<String> = ir
        .events
        .iter()
        .flat_map(|e| [e.to_string(), format!("{e}.sub"), format!("{e}x")])
        .collect();
    names.extend(ADDED_NAMES.map(String::from));
    let delayed: Vec<usize> = (0..ir.transitions.len())
        .filter(|&i| ir.transitions[i].delay.is_some())
        .collect();
    let (start, each) = if marked(ir) {
        ("BEGIN", "LOOP ")
    } else {
        ("RUN", "")
    };
    let mut rng = Rng(seed);
    let mut timer_rng = Rng(seed ^ 0x7131_e500_0000_0001);
    let mut out = String::new();
    let timers = |out: &mut String, timer_rng: &mut Rng| {
        if delayed.is_empty() {
            return;
        }
        out.push_str("TIMERS\n");
        if timer_rng.below(4) == 0 {
            let row = delayed[timer_rng.below(delayed.len())];
            out.push_str(&format!("FIRE {row}\nTIMERS\n"));
        }
    };
    for run in 0..RUNS {
        out.push_str(&format!("{start} {}\n", seed + run as u64));
        timers(&mut out, &mut timer_rng);
        for _ in 0..STEPS {
            out.push_str(each);
            out.push_str(&names[rng.below(names.len())]);
            out.push('\n');
            timers(&mut out, &mut timer_rng);
        }
    }
    out
}

/// The events of [`script_for`] alone: each run starts with `RUN` and each
/// line is an event name, for a test that writes its own lines around them.
pub fn events_for(ir: &ResolvedChart, seed: u64) -> String {
    script_for(ir, seed)
        .lines()
        .filter(|l| *l != "TIMERS" && !l.starts_with("FIRE "))
        .map(|l| match l.strip_prefix("BEGIN ") {
            Some(seed) => format!("RUN {seed}\n"),
            None => format!("{}\n", l.strip_prefix("LOOP ").unwrap_or(l)),
        })
        .collect()
}

/// The runs of [`script_for`] that [`micro_script_for`] takes.
pub const MICRO_RUNS: usize = RUNS / 4;

/// The first [`MICRO_RUNS`] runs of [`script_for`] taken microstep by
/// microstep: each event goes through
/// `MICRO`, which prints the outcome, the event, the rows, the exited and
/// entered states, the configuration, the records and the ordered actions of
/// every microstep, and every fourth one through `SKIP`, in which the caller
/// skips actions and raises an event between two. `ASKED` after each prints
/// the guards and quorums asked, in order.
pub fn micro_script_for(ir: &ResolvedChart, seed: u64) -> String {
    let mut out = String::new();
    let (mut runs, mut events) = (0, 0);
    for line in script_for(ir, seed).lines() {
        if line == "TIMERS" || line.starts_with("FIRE ") {
            continue;
        }
        if line.starts_with("RUN ") || line.starts_with("BEGIN ") {
            runs += 1;
            if runs > MICRO_RUNS {
                break;
            }
            out.push_str(line);
        } else {
            events += 1;
            out.push_str(if events % 4 == 0 { "SKIP " } else { "MICRO " });
            out.push_str(line.strip_prefix("LOOP ").unwrap_or(line));
        }
        out.push_str("\nASKED\n");
    }
    out
}

/// Whether a step of `ir` refuses an action whose events only the caller
/// sees ([`marked_action`]).
pub fn marked(ir: &ResolvedChart) -> bool {
    ir.actions.iter().any(marked_action)
}

/// Whether a step refuses the action `a` because its events only the caller
/// sees: it holds, below an `<if>` or a `<foreach>`, a `<raise>` or a send
/// to `#_internal`, or it sends to `#_internal` an event written as an
/// expression or as content, as the interpreter marks it.
pub fn marked_action(a: &scxml::Action) -> bool {
    use scxml::{Action, ActionKind, SendMessage, ValueOrExpr};
    fn internal(a: &Action) -> bool {
        matches!(&a.kind, ActionKind::Send { target: Some(ValueOrExpr::Value(t)), .. } if t == "#_internal")
    }
    fn below(a: &Action) -> bool {
        let inner: Vec<&Action> = match &a.kind {
            ActionKind::If {
                actions,
                else_ifs,
                else_actions,
                ..
            } => actions
                .iter()
                .chain(else_ifs.iter().flat_map(|b| b.actions.iter()))
                .chain(else_actions.iter().flatten())
                .collect(),
            ActionKind::Foreach { actions, .. } => actions.iter().collect(),
            _ => Vec::new(),
        };
        inner
            .into_iter()
            .any(|i| internal(i) || matches!(i.kind, ActionKind::Raise { .. }) || below(i))
    }
    let by_value = matches!(
        &a.kind,
        ActionKind::Send {
            message: SendMessage::Event {
                event: ValueOrExpr::Value(_),
                ..
            },
            ..
        }
    );
    (internal(a) && !by_value) || below(a)
}

/// One printed step: the active ids, the history records and the actions.
pub fn line(active: &[&str], history: &[String], actions: &[String]) -> String {
    format!(
        "OK active={} history={} actions={}",
        active.join(","),
        history.join(";"),
        actions.join(";")
    )
}

/// The interpreter's side of a script.
#[cfg(feature = "interpret")]
pub mod interpreter {
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};

    use scxml::interpret::{
        ActionRef, Blocked, Configuration, Env, Event, GuardContext, GuardError, Limits, Machine,
        Micro, Microstep, Outcome, Phase, Raised, StepError, StepResult, TimerRequest, Verdict,
        guard_fn,
    };
    use scxml::{
        Action, ActionKind, GuardId, ResolvedChart, SendMessage, TransitionId, ValueOrExpr,
    };

    use super::{line, script};

    /// What the interpreter measured on one script.
    #[derive(Debug, Default)]
    pub struct Counts {
        pub runs: usize,
        pub steps: usize,
        pub moved: usize,
        pub errors: usize,
        pub guards_true: usize,
        pub guards_false: usize,
    }

    /// The guard's index as the scripted answers take it.
    pub fn guard_index(guard: GuardId) -> u32 {
        u32::try_from(guard.index()).expect("a guard index fits in u32")
    }

    /// The interpreter of `ir`, which every chart under test passes the
    /// check of.
    pub fn machine(ir: &ResolvedChart) -> Machine<&ResolvedChart> {
        Machine::try_new(ir).unwrap_or_else(|e| panic!("the interpreter refuses the chart: {e}"))
    }

    /// Actions as the drivers print them: `phase:id:state`, joined by `;`.
    pub fn acts(list: &[ActionRef]) -> String {
        let actions: Vec<String> = list
            .iter()
            .map(|a| {
                let phase = match a.phase {
                    Phase::Exit => "exit",
                    Phase::Transition => "transition",
                    Phase::Entry => "entry",
                };
                format!("{phase}:{}:{}", a.id.index(), a.state)
            })
            .collect();
        actions.join(";")
    }

    /// A refusal as the drivers print it: `ERR` and what refused, with the
    /// bound it passed, or the transition and the guard that failed.
    pub fn refusal(e: &StepError) -> String {
        match e {
            StepError::Guard {
                transition, guard, ..
            } => {
                let guard = guard.map_or("none".to_string(), |g| g.index().to_string());
                format!("ERR guard {} {guard}", transition.index())
            }
            StepError::Livelock {
                bound,
                configuration,
                transitions,
            } => {
                let ids: Vec<&str> = configuration.iter().map(|i| i.as_str()).collect();
                let rows: Vec<String> = transitions.iter().map(|t| t.index().to_string()).collect();
                format!("ERR livelock {bound} {} {}", ids.join(","), rows.join(","))
            }
            StepError::TooManyActions { bound } => format!("ERR actions {bound}"),
            StepError::TooManyQueuedEvents { bound } => format!("ERR queue {bound}"),
            StepError::NotActive { transition, state } => {
                format!("ERR not-active {} {state}", transition.index())
            }
            StepError::Blocked { transition } => format!("ERR blocked {}", transition.index()),
            StepError::NeedsContent { action } => format!("ERR needs-content {}", action.index()),
            StepError::IllegalEntry {
                transitions, state, ..
            } => {
                let rows: Vec<String> = transitions.iter().map(|t| t.index().to_string()).collect();
                let state = state.as_deref().unwrap_or("");
                format!("ERR illegal-entry {} {state}", rows.join(","))
            }
            other => format!("ERR other {other}"),
        }
    }

    /// One step as the drivers print it, `ERR` and what refused for a
    /// refusal.
    pub fn show(r: &Result<StepResult, StepError>) -> String {
        let r = match r {
            Ok(r) => r,
            Err(e) => return refusal(e),
        };
        let mut history: Vec<String> = r
            .configuration
            .history
            .iter()
            .map(|(h, rec)| {
                let ids: Vec<&str> = rec.iter().map(|i| i.as_str()).collect();
                format!("{h}:{}", ids.join(","))
            })
            .collect();
        history.sort();
        let active: Vec<&str> = r.configuration.active.iter().map(|i| i.as_str()).collect();
        line(&active, &history, &[acts(&r.actions)])
    }

    /// One step with what it did, as the drivers print a line `TRACE ..`:
    /// the outcome, the halted state, each microstep's event, transitions,
    /// exited and entered states, then the step as [`show`] prints it.
    pub fn trace(ir: &ResolvedChart, r: &Result<StepResult, StepError>) -> String {
        let step = match r {
            Ok(step) => step,
            Err(e) => return refusal(e),
        };
        let micro: Vec<String> = step.microsteps.iter().map(|m| record(ir, m)).collect();
        format!(
            "TRACE outcome={:?} halted={} micro={} {}",
            step.outcome,
            step.halted
                .map_or("-".to_string(), |s| ir.states[s.index()].id.to_string()),
            micro.join(";"),
            show(r)
        )
    }

    /// One microstep as the drivers print it: its event, its transitions,
    /// the states it exited and entered.
    pub fn record(ir: &ResolvedChart, m: &Microstep) -> String {
        let ids = |list: &[scxml::StateId]| {
            list.iter()
                .map(|s| ir.states[s.index()].id.to_string())
                .collect::<Vec<_>>()
        };
        let rows: Vec<String> = m
            .transitions
            .iter()
            .map(|t| t.index().to_string())
            .collect();
        format!(
            "{}|{}|{}|{}",
            m.event.as_ref().map_or("-", |e| e.name.as_str()),
            rows.join(","),
            ids(&m.exited).join(","),
            ids(&m.entered).join(",")
        )
    }

    /// A configuration and actions as the drivers print a step.
    pub fn config_line(c: &Configuration, actions: &[ActionRef]) -> String {
        let mut history: Vec<String> = c
            .history
            .iter()
            .map(|(h, rec)| {
                let ids: Vec<&str> = rec.iter().map(|i| i.as_str()).collect();
                format!("{h}:{}", ids.join(","))
            })
            .collect();
        history.sort();
        let active: Vec<&str> = c.active.iter().map(|i| i.as_str()).collect();
        line(&active, &history, &[acts(actions)])
    }

    /// The timers of a step as the drivers print them: `TIMERS` and each
    /// request, `start:<state>:<transition>:<delay>` or `cancel:<state>`,
    /// joined by `;`, or `TIMERS -` after a call that gave no step.
    pub fn timers(ir: &ResolvedChart, r: Option<&StepResult>) -> String {
        let Some(r) = r else {
            return "TIMERS -".to_string();
        };
        let id = |s: scxml::StateId| ir.states[s.index()].id.to_string();
        let requests: Vec<String> = r
            .timers(ir)
            .iter()
            .map(|t| match t {
                TimerRequest::Start {
                    state,
                    transition,
                    delay,
                } => format!("start:{}:{}:{delay}", id(*state), transition.index()),
                TimerRequest::Cancel { state } => format!("cancel:{}", id(*state)),
            })
            .collect();
        format!("TIMERS {}", requests.join(";"))
    }

    /// The events the caller's content raises: for each action of `actions`
    /// the machine marks, the `<raise>`s and the sends of a value event to
    /// `#_internal` it holds, depth first, through the first branch of an
    /// `<if>`, each after that action. The caller runs a `<foreach>` over no
    /// item, so what it holds raises nothing.
    pub fn content_raised(
        machine: &Machine<&ResolvedChart>,
        ir: &ResolvedChart,
        actions: &[ActionRef],
    ) -> Vec<Raised> {
        fn found(a: &Action, out: &mut Vec<String>) {
            match &a.kind {
                ActionKind::Raise { event } => out.push(event.to_string()),
                ActionKind::Send {
                    message:
                        SendMessage::Event {
                            event: ValueOrExpr::Value(event),
                            ..
                        },
                    target: Some(ValueOrExpr::Value(target)),
                    ..
                } if target == "#_internal" => out.push(event.to_string()),
                ActionKind::If { actions, .. } => {
                    for inner in actions {
                        found(inner, out);
                    }
                }
                _ => {}
            }
        }
        let mut raised = Vec::new();
        for (after, a) in actions.iter().enumerate() {
            if !machine.needs_content(a.id) {
                continue;
            }
            let mut events = Vec::new();
            if let Some(action) = ir.action(a.id) {
                found(action, &mut events);
            }
            raised.extend(events.into_iter().map(|e| Raised {
                after,
                event: Event::new(e),
            }));
        }
        raised
    }

    /// The ids of the active states a guard context shows.
    pub fn active_ids<'c>(ctx: &'c GuardContext<'_>) -> Vec<&'c str> {
        ctx.configuration()
            .active
            .iter()
            .map(|i| i.as_str())
            .collect()
    }

    /// What a guard context names beside the configuration, as the drivers
    /// print it: the transition, its source and its quorum.
    pub fn context(ir: &ResolvedChart, ctx: &GuardContext<'_>) -> String {
        format!(
            "{}:{}:{}",
            ctx.transition.index(),
            ir.states[ctx.source.index()].id,
            ctx.quorum.map_or("-".to_string(), |q| q.to_string())
        )
    }

    /// A position as the scripted answers take it.
    pub fn position(i: usize) -> u32 {
        u32::try_from(i).expect("a position fits in u32")
    }

    /// Replay `script` on the interpreter and return its lines and counts.
    ///
    /// A line `TRACE <line>` runs `<line>` and prints it as [`trace`] does,
    /// `QUORUM met`, `QUORUM unmet` and `QUORUM script` set how quorums are
    /// answered from then on, `GUARDS hold`, `GUARDS fail` and
    /// `GUARDS script` how guards are, and `ASKED` prints each guard (`g:<guard>:
    /// <text>:<transition>:<source>:<quorum>`) and quorum (`q:<transition>:
    /// <required>:<transition>:<source>:<quorum>`) asked since the last.
    /// Beside the lines the driver reads, `LIMITS <microsteps> <actions>
    /// <queued>` sets the limits of the calls that follow, `ERRORS false`
    /// makes the calls that follow take an evaluator's error as a false
    /// answer and `ERRORS refuse` refuse it again, and `FAIL <guard>`
    /// makes that guard fail from then on (`FAIL none`: none), each printed
    /// as its first word; `QUORUM fail` makes every quorum's answer fail.
    /// `TIMERS` prints the timers of the last step, initial or fire, as
    /// [`timers`] does, `FIRE <row>` fires a row, and `BEGIN <seed>` starts
    /// a run through `begin_initial`, each microstep's marked content raising
    /// what [`content_raised`] gives, as `LOOP`, `MICRO`, `HOST` and `SKIP`
    /// do.
    /// `SET <active> <records>` sets a configuration the
    /// caller writes: the active ids joined by `,`, then each record as
    /// `<history>:<ids>`, joined by `;`; it prints `SET`, or `SET refused`
    /// when the configuration is not one of the chart. A refused step leaves
    /// the configuration as it was.
    pub fn lines(ir: &ResolvedChart, script: &str) -> (Vec<String>, Counts) {
        lines_observed(ir, script, &mut |_, _| {})
    }

    /// [`lines`], with `observe` shown the microsteps of each step, fire and
    /// begin-resume loop that ends without a refusal, beside the
    /// configuration it was taken from.
    pub fn lines_observed(
        ir: &ResolvedChart,
        script: &str,
        observe: &mut dyn FnMut(&Configuration, &[Microstep]),
    ) -> (Vec<String>, Counts) {
        let seed = AtomicU64::new(0);
        let step = AtomicU64::new(0);
        let truths = AtomicUsize::new(0);
        let falses = AtomicUsize::new(0);
        let failing: Mutex<Option<u32>> = Mutex::new(None);
        let quorums: Mutex<Option<bool>> = Mutex::new(None);
        let quorum_fails = std::sync::atomic::AtomicBool::new(false);
        let fixed_guards: Mutex<Option<bool>> = Mutex::new(None);
        let asked: Mutex<Vec<String>> = Mutex::new(Vec::new());
        let guards = guard_fn(
            |guard, text, ctx| {
                asked.lock().expect("the asks").push(format!(
                    "g:{}:{text}:{}",
                    guard.index(),
                    context(ir, ctx)
                ));
                if *failing.lock().expect("the failing guard") == Some(guard_index(guard)) {
                    return Err(GuardError::new("scripted failure"));
                }
                if let Some(fixed) = *fixed_guards.lock().expect("the guard answers") {
                    return Ok(fixed);
                }
                let held = script::answer(
                    seed.load(Ordering::Relaxed),
                    step.load(Ordering::Relaxed),
                    guard_index(guard),
                    ctx.event.map(|e| e.name.as_str()),
                    &active_ids(ctx),
                );
                let counter = if held { &truths } else { &falses };
                counter.fetch_add(1, Ordering::Relaxed);
                Ok(held)
            },
            |transition, required, ctx| {
                asked.lock().expect("the asks").push(format!(
                    "q:{}:{required}:{}",
                    transition.index(),
                    context(ir, ctx)
                ));
                if quorum_fails.load(Ordering::Relaxed) {
                    return Err(GuardError::new("scripted failure"));
                }
                Ok(match *quorums.lock().expect("the quorum answers") {
                    Some(fixed) => fixed,
                    None => script::quorum(
                        seed.load(Ordering::Relaxed),
                        step.load(Ordering::Relaxed),
                        position(transition.index()),
                        required,
                        ctx.event.map(|e| e.name.as_str()),
                        &active_ids(ctx),
                    ),
                })
            },
        );
        let mut env = Env::new(&guards);
        let mut as_false = false;
        let machine = machine(ir);
        let mut counts = Counts::default();
        let mut lines = Vec::new();
        let mut config = None;
        let mut last: Option<StepResult> = None;
        'lines: for event in script.lines() {
            if event == "TIMERS" {
                lines.push(timers(ir, last.as_ref()));
                continue;
            }
            if let Some(rest) = event.strip_prefix("LIMITS ") {
                let n: Vec<usize> = rest
                    .split(' ')
                    .map(|n| n.parse().expect("a bound"))
                    .collect();
                env = env.with_limits(
                    Limits::default()
                        .with_max_microsteps(n[0])
                        .with_max_actions(n[1])
                        .with_max_queued_events(n[2])
                        .with_guard_errors_as_false(as_false),
                );
                lines.push("LIMITS".to_string());
                continue;
            }
            if let Some(rest) = event.strip_prefix("ERRORS ") {
                as_false = rest == "false";
                env = env.with_limits(env.limits.with_guard_errors_as_false(as_false));
                lines.push("ERRORS".to_string());
                continue;
            }
            if let Some(rest) = event.strip_prefix("FAIL ") {
                *failing.lock().expect("the failing guard") = rest.parse().ok();
                lines.push("FAIL".to_string());
                continue;
            }
            if let Some(rest) = event.strip_prefix("QUORUM ") {
                quorum_fails.store(rest == "fail", Ordering::Relaxed);
                *quorums.lock().expect("the quorum answers") = match rest {
                    "met" => Some(true),
                    "unmet" => Some(false),
                    _ => None,
                };
                lines.push("QUORUM".to_string());
                continue;
            }
            if let Some(rest) = event.strip_prefix("GUARDS ") {
                *fixed_guards.lock().expect("the guard answers") = match rest {
                    "hold" => Some(true),
                    "fail" => Some(false),
                    _ => None,
                };
                lines.push("GUARDS".to_string());
                continue;
            }
            if event == "ASKED" {
                let mut asked = asked.lock().expect("the asks");
                lines.push(format!("ASKED {}", asked.join(";")));
                asked.clear();
                continue;
            }
            if let Some(rest) = event.strip_prefix("SET ") {
                // A configuration the caller writes: the active ids, then
                // each record as `<history>:<ids>`, joined by `;`.
                let (active, records) = rest.split_once(' ').unwrap_or((rest, ""));
                let set = Configuration {
                    active: active.split(',').map(Into::into).collect(),
                    history: records
                        .split(';')
                        .filter(|r| !r.is_empty())
                        .map(|r| {
                            let (h, rec) = r.split_once(':').expect("a record");
                            (h.into(), rec.split(',').map(Into::into).collect())
                        })
                        .collect(),
                };
                match machine.check(&set) {
                    Ok(()) => {
                        lines.push("SET".to_string());
                        config = Some(set);
                    }
                    Err(_) => lines.push("SET refused".to_string()),
                }
                continue;
            }
            let (traced, event) = match event.strip_prefix("TRACE ") {
                Some(rest) => (true, rest),
                None => (false, event),
            };
            let print = |r: &Result<StepResult, StepError>| {
                if traced { trace(ir, r) } else { show(r) }
            };
            if let Some(s) = event.strip_prefix("RUN ") {
                seed.store(s.parse().expect("a seed"), Ordering::Relaxed);
                step.store(0, Ordering::Relaxed);
                counts.runs += 1;
                let result = machine.initial(&env);
                lines.push(print(&result));
                counts.errors += usize::from(result.is_err());
                config = result.as_ref().ok().map(|r| r.configuration.clone());
                last = result.ok();
                continue;
            }
            if let Some(s) = event.strip_prefix("BEGIN ") {
                // The first entry through `begin_initial`, then each
                // microstep resumed with what the content raised.
                seed.store(s.parse().expect("a seed"), Ordering::Relaxed);
                step.store(0, Ordering::Relaxed);
                counts.runs += 1;
                last = None;
                let mut actions = Vec::new();
                let mut run = || -> Result<Configuration, StepError> {
                    let mut micro: Micro = machine.begin_initial(&env)?;
                    loop {
                        actions.extend_from_slice(micro.actions());
                        let raised = content_raised(&machine, ir, micro.actions());
                        let here = micro.configuration().clone();
                        match machine.resume(micro, &raised, &env)? {
                            Some(next) => micro = next,
                            None => return Ok(here),
                        }
                    }
                };
                let result = run();
                counts.errors += usize::from(result.is_err());
                lines.push(match &result {
                    Err(e) => refusal(e),
                    Ok(end) => config_line(end, &actions),
                });
                config = result.ok();
                continue;
            }
            let Some(current) = &config else {
                lines.push("SKIP".to_string());
                continue;
            };
            if event == "REBUILD" || event == "TYPED" {
                // The generated module's own round trips; the interpreter
                // prints what a module that passes them prints.
                lines.push(
                    if event == "TYPED" {
                        "TYPED true"
                    } else {
                        "REBUILD"
                    }
                    .to_string(),
                );
                continue;
            }
            if event == "CANDS" {
                let rows: Vec<String> = machine
                    .candidates(current)
                    .expect("candidates")
                    .iter()
                    .map(|c| {
                        format!(
                            "{}:{}:{}",
                            c.transition.index(),
                            ir.states[c.state.index()].id,
                            ir.states[c.source.index()].id
                        )
                    })
                    .collect();
                lines.push(format!("CANDS {}", rows.join(";")));
                continue;
            }
            if event == "AVAIL" {
                let line = match machine.available(current, &env) {
                    Ok(rows) => {
                        let rows: Vec<String> = rows
                            .iter()
                            .map(|a| {
                                let verdict = match a.verdict {
                                    Verdict::Holds => "holds".to_string(),
                                    Verdict::Shadowed => "shadowed".to_string(),
                                    Verdict::Blocked(Blocked::Guard { guard, .. }) => {
                                        format!("guard:{}", guard.index())
                                    }
                                    Verdict::Blocked(Blocked::Quorum { required, .. }) => {
                                        format!("quorum:{required}")
                                    }
                                };
                                format!(
                                    "{}:{}:{}:{verdict}",
                                    a.candidate.transition.index(),
                                    ir.states[a.candidate.state.index()].id,
                                    ir.states[a.candidate.source.index()].id
                                )
                            })
                            .collect();
                        format!("AVAIL {}", rows.join(";"))
                    }
                    Err(e) => refusal(&e),
                };
                lines.push(line);
                continue;
            }
            step.fetch_add(1, Ordering::Relaxed);
            counts.steps += 1;
            for (prefix, kind) in [("LOOP ", 0), ("MICRO ", 1), ("HOST ", 2), ("SKIP ", 1)] {
                let Some(name) = event.strip_prefix(prefix) else {
                    continue;
                };
                // The step as its first microstep and every one that
                // follows, the actions of each run before the next: for
                // `HOST`, an `<assign>` makes every guard hold; for `SKIP`,
                // every second action is skipped, and the caller raises an
                // event before the second action of the first microstep.
                let mut actions = Vec::new();
                let mut micros = Vec::new();
                let mut taken: Vec<Microstep> = Vec::new();
                let mut run = || -> Result<Configuration, StepError> {
                    let mut micro: Micro = machine.begin(current, &Event::new(name), &env)?;
                    loop {
                        actions.extend_from_slice(micro.actions());
                        taken.extend(micro.microstep().cloned());
                        micros.push(format!(
                            "{:?} {} {}",
                            micro.outcome(),
                            micro.microstep().map_or("-".to_string(), |m| record(ir, m)),
                            config_line(micro.configuration(), micro.actions())
                        ));
                        let assigned = micro.actions().iter().any(|a| {
                            matches!(
                                ir.action(a.id).map(|x| &x.kind),
                                Some(scxml::ActionKind::Assign { .. })
                            )
                        });
                        if kind == 2 && assigned {
                            *fixed_guards.lock().expect("the guard answers") = Some(true);
                        }
                        if prefix == "SKIP " {
                            for index in (1..micro.actions().len()).step_by(2) {
                                micro.skip(index);
                            }
                            if micros.len() == 1 {
                                micro.raise_before(1, Event::new("extra"));
                            }
                        }
                        let raised = content_raised(&machine, ir, micro.actions());
                        let here = micro.configuration().clone();
                        match machine.resume(micro, &raised, &env)? {
                            Some(next) => micro = next,
                            None => return Ok(here),
                        }
                    }
                };
                let result = run();
                last = None;
                lines.push(match (&result, kind) {
                    (Err(e), _) => refusal(e),
                    (Ok(end), 0) => config_line(end, &actions),
                    (Ok(_), 1) => micros.join(" / "),
                    (Ok(end), _) => format!("{} {}", config_line(end, &[]), micros.len()),
                });
                if let Ok(end) = result {
                    observe(current, &taken);
                    counts.moved += usize::from(&end != current);
                    config = Some(end);
                }
                continue 'lines;
            }
            if let Some(rest) = event.strip_prefix("FIRE ") {
                let row = TransitionId::new(position(rest.parse().expect("a row")));
                let result = machine.fire(current, row, &env);
                lines.push(print(&result));
                if let Ok(r) = &result {
                    observe(current, &r.microsteps);
                    config = Some(r.configuration.clone());
                }
                last = result.ok();
                continue;
            }
            let result = machine.step(current, &Event::new(event), &env);
            lines.push(print(&result));
            counts.errors += usize::from(result.is_err());
            if let Ok(r) = &result {
                observe(current, &r.microsteps);
                counts.moved += usize::from(&r.configuration != current);
                config = Some(r.configuration.clone());
            }
            last = result.ok();
        }
        counts.guards_true = truths.into_inner();
        counts.guards_false = falses.into_inner();
        (lines, counts)
    }

    /// The configuration of a sequential chart whose only leaf is `leaf`:
    /// the leaf and its ancestors, in document order.
    pub fn of_leaf(ir: &ResolvedChart, leaf: &str) -> Configuration {
        let mut active = Vec::new();
        let mut cur = ir.state_id(leaf);
        while let Some(at) = cur {
            let state = ir.state(at).expect("a position the chart holds");
            active.push(state.id.clone());
            cur = state.parent;
        }
        Configuration {
            active: ir
                .states
                .iter()
                .filter(|s| active.contains(&s.id))
                .map(|s| s.id.clone())
                .collect(),
            history: Default::default(),
        }
    }

    /// For each line `A <seed> <leaf> <event>` of `script`, the first
    /// microstep the interpreter begins from the configuration of `leaf`:
    /// the leaf it enters and its actions, `<leaf> <actions>`, or `NONE`
    /// when the event enables nothing. Guards are answered as the driver
    /// answers them, at step 1 of the run of the seed.
    pub fn first_microsteps(ir: &ResolvedChart, script: &str) -> Vec<String> {
        let seed = AtomicU64::new(0);
        let guards = guard_fn(
            |guard, _text, ctx| {
                Ok(script::answer(
                    seed.load(Ordering::Relaxed),
                    1,
                    guard_index(guard),
                    ctx.event.map(|e| e.name.as_str()),
                    &active_ids(ctx),
                ))
            },
            |transition, required, ctx| {
                Ok(script::quorum(
                    seed.load(Ordering::Relaxed),
                    1,
                    position(transition.index()),
                    required,
                    ctx.event.map(|e| e.name.as_str()),
                    &active_ids(ctx),
                ))
            },
        );
        let env = Env::new(&guards);
        let machine = machine(ir);
        let mut out = Vec::new();
        for line in script.lines().filter_map(|l| l.strip_prefix("A ")) {
            let mut parts = line.split(' ');
            seed.store(
                parts.next().expect("seed").parse().expect("seed"),
                Ordering::Relaxed,
            );
            let leaf = parts.next().expect("leaf");
            let name = parts.next().expect("event");
            let micro = machine
                .begin(&of_leaf(ir, leaf), &Event::new(name), &env)
                .expect("begins");
            if micro.outcome() != Outcome::Taken {
                out.push("NONE".to_string());
                continue;
            }
            let after: Vec<&str> = micro.configuration().leaves(&machine).collect();
            out.push(format!("{} {}", after.join(","), acts(micro.actions())));
        }
        out
    }
}

/// The driver that links one generated module and replays a script on it.
/// It prints what `line` and `interpreter::show` print.
///
/// A script line `RUN <seed>` starts a run at `Config::initial`, a line
/// `T <seed> <leaf> <event>` asks `transition` and a line
/// `A <seed> <leaf> <event>` asks `transition_with_actions` (both only when
/// `with_transition`), and any other line is an event name for
/// `Config::step_named`. The driver prints one line for each script line:
/// for an `A` line the leaf and the actions as `interpreter::first_microsteps`
/// writes them. Guards are answered by the shared
/// scripted function of the run's seed, the step, the guard's index and the
/// event.
pub fn driver_source(with_transition: bool, has: Has) -> String {
    format!(
        "mod chart;\nmod script {{\n{}\n}}\nuse chart::*;\n{}\n\
         fn main() {{\n    \
         let path = std::env::args().nth(1).expect(\"script path\");\n    \
         let text = std::fs::read_to_string(path).expect(\"script readable\");\n    \
         run(&text);\n}}\n",
        include_str!("script.rs"),
        driver_items(with_transition, has, false)
    )
}

/// What a generated module offers beyond the calls every driver makes, read
/// from its source, so that one driver serves a module of every form: timer
/// requests, and the marking of the content a caller runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Has {
    pub timers: bool,
    pub content: bool,
}

impl Has {
    /// What the module `source` offers.
    pub fn of(source: &str) -> Has {
        Has {
            timers: source.contains("pub enum TimerRequest")
                || source.contains("pub type TimerRequest"),
            content: source.contains("pub fn needs_content("),
        }
    }
}

/// The driver's items for what `has` names, or stand-ins that print
/// `unsupported`, so that a module without them differs from the
/// interpreter rather than failing to build.
fn driver_extras(has: Has) -> String {
    let timers = if has.timers {
        r#"fn timers(r: Option<&StepResult>) -> String {
    let Some(r) = r else {
        return "TIMERS -".to_string();
    };
    let requests: Vec<String> = r
        .timers()
        .iter()
        .map(|t| match t {
            TimerRequest::Start { state, transition, delay } => {
                format!("start:{state}:{}:{}", transition.id(), delay.text)
            }
            TimerRequest::Cancel { state } => format!("cancel:{state}"),
        })
        .collect();
    format!("TIMERS {}", requests.join(";"))
}
"#
    } else {
        r#"fn timers(_: Option<&StepResult>) -> String {
    "TIMERS unsupported".to_string()
}
"#
    };
    let content = if has.content {
        r##"fn found(a: &ActionKind, out: &mut Vec<String>) {
    match a {
        ActionKind::Raise { event } => out.push(event.to_string()),
        ActionKind::Send {
            message: SendMessage::Event { event: ValueOrExpr::Value(event), .. },
            target: Some(ValueOrExpr::Value("#_internal")),
            ..
        } => out.push(event.to_string()),
        ActionKind::If { actions, .. } => {
            for inner in actions.iter() {
                found(inner, out);
            }
        }
        _ => {}
    }
}

fn content_raised(actions: &[ActionRef]) -> Vec<Raised> {
    let mut raised = Vec::new();
    for (after, a) in actions.iter().enumerate() {
        if !needs_content(a.id) {
            continue;
        }
        let mut events = Vec::new();
        found(a.action, &mut events);
        raised.extend(events.into_iter().map(|event| Raised { after, event }));
    }
    raised
}

fn begin_initial(guards: &Scripted, limits: &Limits) -> Result<Micro, StepError<String>> {
    Config::begin_initial_with(guards, limits)
}
"##
    } else {
        r#"fn content_raised(_: &[ActionRef]) -> Vec<Raised> {
    Vec::new()
}

fn begin_initial(_: &Scripted, _: &Limits) -> Result<Micro, StepError<String>> {
    Err(StepError::TooManyActions { bound: 0 })
}
"#
    };
    format!("{timers}\n{content}")
}

/// The driver of `charts` generated modules in one crate: each module
/// `c<n>`, from the file `c<n>.rs`, with the driver's items in its module
/// `drive`, and a `main` that replays the script of its second argument on
/// the module its first names.
pub fn multi_driver_source(charts: usize, has: Has) -> String {
    multi_driver(&vec![false; charts], has, false)
}

/// The driver of chart modules generated in shared mode in one crate with their one
/// engine, the module `engine` from the file `engine.rs`: as `multi_driver_source`, each
/// chart module reaching the engine at `ENGINE_PATH`, one for each entry of `transitions`,
/// which says whether the driver asks that module's `transition`, as `driver_source`
/// asks it.
pub fn shared_multi_driver_source(transitions: &[bool], has: Has) -> String {
    multi_driver(transitions, has, true)
}

/// Whether a driver asks `transition` of the module `source`: only of a module that has
/// it and whose `Event` has a variant, since with none the call would be unreachable.
pub fn asks_transition(source: &str) -> bool {
    source.contains("pub fn transition") && !source.contains("pub enum Event {}")
}

fn multi_driver(transitions: &[bool], has: Has, shared: bool) -> String {
    let mut out = format!("mod script {{\n{}\n}}\n\n", include_str!("script.rs"));
    if shared {
        out.push_str("mod engine {\n    include!(\"engine.rs\");\n}\n\n");
    }
    let charts = transitions.len();
    for (n, &with_transition) in transitions.iter().enumerate() {
        let items = driver_items(with_transition, has, shared);
        out.push_str(&format!(
            "mod c{n} {{\n    include!(\"c{n}.rs\");\n\n    pub mod drive {{\n        \
             use super::*;\n        use crate::script;\n{items}\n    }}\n}}\n\n"
        ));
    }
    out.push_str(
        "fn main() {\n    let mut args = std::env::args().skip(1);\n    \
         let chart: usize = args.next().expect(\"chart\").parse().expect(\"chart\");\n    \
         let path = args.next().expect(\"script path\");\n    \
         let text = std::fs::read_to_string(path).expect(\"script readable\");\n    \
         match chart {\n",
    );
    for n in 0..charts {
        out.push_str(&format!("        {n} => c{n}::drive::run(&text),\n"));
    }
    out.push_str("        _ => panic!(\"no chart {chart}\"),\n    }\n}\n");
    out
}

/// The items of a driver: the scripted guards, the lines it prints and
/// `run`, which replays a script; for a chart module generated in shared mode when
/// `shared`, whose guards implement the engine's `Guards` of its `Chart`.
fn driver_items(with_transition: bool, has: Has, shared: bool) -> String {
    let extras = driver_extras(has);
    let guards = if shared { "Guards<Chart>" } else { "Guards" };
    let needs_arm = if has.content {
        "        StepError::NeedsContent { action } => format!(\"ERR needs-content {action}\"),\n"
    } else {
        ""
    };
    let transition_arm = if with_transition {
        r#"        if let Some(rest) = line.strip_prefix("T ") {
            let mut parts = rest.split(' ');
            let seed: u64 = parts.next().expect("seed").parse().expect("seed");
            let leaf = parts.next().expect("leaf");
            let name = parts.next().expect("event");
            guards.seed.set(seed);
            guards.step.set(1);
            let state = State::ALL.iter().copied().find(|s| s.id() == leaf).expect("leaf");
            let event = Event::from_name(name).expect("event");
            match transition(state, event, &guards) {
                Ok(next) => println!("{}", next.unwrap_or(state).id()),
                Err(e) => println!("ERR {e}"),
            }
            continue;
        }
        if let Some(rest) = line.strip_prefix("A ") {
            let mut parts = rest.split(' ');
            let seed: u64 = parts.next().expect("seed").parse().expect("seed");
            let leaf = parts.next().expect("leaf");
            let name = parts.next().expect("event");
            guards.seed.set(seed);
            guards.step.set(1);
            let state = State::ALL.iter().copied().find(|s| s.id() == leaf).expect("leaf");
            let event = Event::from_name(name).expect("event");
            match transition_with_actions(state, event, &guards) {
                Ok(Some((next, actions))) => println!("{} {}", next.id(), acts(actions)),
                Ok(None) => println!("NONE"),
                Err(e) => println!("ERR {e}"),
            }
            continue;
        }
"#
    } else {
        ""
    };
    format!(
        r#"use std::cell::Cell;

struct Scripted {{
    seed: Cell<u64>,
    step: Cell<u64>,
    failing: Cell<Option<usize>>,
    quorums: Cell<Option<bool>>,
    quorum_fails: Cell<bool>,
    fixed: Cell<Option<bool>>,
    asked: std::cell::RefCell<Vec<String>>,
}}

fn context(cx: &Context<'_>) -> String {{
    let quorum = cx.quorum.map_or("-".to_string(), |q| q.to_string());
    format!("{{}}:{{}}:{{quorum}}", cx.transition.id(), cx.source)
}}

impl {guards} for Scripted {{
    type Error = String;

    fn holds(&self, guard: Guard, cx: &Context<'_>) -> Result<bool, String> {{
        let ask = format!("g:{{}}:{{}}:{{}}", guard.id(), guard.text(), context(cx));
        self.asked.borrow_mut().push(ask);
        if self.failing.get() == Some(guard.id()) {{
            return Err("scripted failure".to_string());
        }}
        if let Some(fixed) = self.fixed.get() {{
            return Ok(fixed);
        }}
        let active = cx.config.active_ids();
        Ok(script::answer(self.seed.get(), self.step.get(), guard.id() as u32, cx.event, &active))
    }}

    fn quorum_met(&self, t: Transition, required: u32, cx: &Context<'_>) -> Result<bool, String> {{
        let ask = format!("q:{{}}:{{required}}:{{}}", t.id(), context(cx));
        self.asked.borrow_mut().push(ask);
        if self.quorum_fails.get() {{
            return Err("scripted failure".to_string());
        }}
        if let Some(fixed) = self.quorums.get() {{
            return Ok(fixed);
        }}
        let active = cx.config.active_ids();
        let (seed, step) = (self.seed.get(), self.step.get());
        Ok(script::quorum(seed, step, t.id() as u32, required, cx.event, &active))
    }}
}}

{extras}
fn refusal(e: &StepError<String>) -> String {{
    match e {{
        StepError::Guard {{ transition, guard, .. }} => {{
            let guard = guard.map_or("none".to_string(), |g| g.id().to_string());
            format!("ERR guard {{}} {{guard}}", transition.id())
        }}
        StepError::Livelock {{ bound, config, transitions }} => {{
            let rows: Vec<String> = transitions.iter().map(|t| t.id().to_string()).collect();
            format!("ERR livelock {{bound}} {{}} {{}}", config.join(","), rows.join(","))
        }}
        StepError::TooManyActions {{ bound }} => format!("ERR actions {{bound}}"),
        StepError::TooManyQueuedEvents {{ bound }} => format!("ERR queue {{bound}}"),
        StepError::NotActive {{ transition, state }} => {{
            format!("ERR not-active {{}} {{state}}", transition.id())
        }}
        StepError::Blocked {{ transition }} => format!("ERR blocked {{}}", transition.id()),
        StepError::IllegalEntry {{ transitions, error }} => {{
            let rows: Vec<String> = transitions.iter().map(|t| t.id().to_string()).collect();
            format!("ERR illegal-entry {{}} {{}}", rows.join(","), faulty(error))
        }}
{needs_arm}    }}
}}

/// The state an illegal entry names: `""` for the chart.
fn faulty(error: &ConfigError) -> &'static str {{
    match error {{
        ConfigError::TwoActiveChildren {{ state, .. }}
        | ConfigError::NoActiveChild {{ state }}
        | ConfigError::MissingRegion {{ state, .. }}
        | ConfigError::TargetBelow {{ state, .. }}
        | ConfigError::ParentNotActive {{ state, .. }} => state,
        _ => "",
    }}
}}

fn acts(list: &[ActionRef]) -> String {{
    let actions: Vec<String> = list
        .iter()
        .map(|a| {{
            let phase = match a.phase {{
                Phase::Exit => "exit",
                Phase::Transition => "transition",
                Phase::Entry => "entry",
            }};
            // Each action carries the descriptor of its index.
            assert_eq!(*a.action, ACTIONS[a.id], "the descriptor of action {{}}", a.id);
            format!("{{phase}}:{{}}:{{}}", a.id, a.state)
        }})
        .collect();
    actions.join(";")
}}

fn trace(result: &Result<StepResult, StepError<String>>) -> String {{
    let r = match result {{
        Ok(r) => r,
        Err(e) => return refusal(e),
    }};
    let micro: Vec<String> = r
        .microsteps
        .iter()
        .map(|m| {{
            let rows: Vec<String> = m.transitions.iter().map(|t| t.id().to_string()).collect();
            format!(
                "{{}}|{{}}|{{}}|{{}}",
                m.event.as_deref().unwrap_or("-"),
                rows.join(","),
                m.exited.join(","),
                m.entered.join(",")
            )
        }})
        .collect();
    format!(
        "TRACE outcome={{:?}} halted={{}} micro={{}} {{}}",
        r.outcome,
        r.halted.unwrap_or("-"),
        micro.join(";"),
        show(result)
    )
}}

fn config_line(config: &Config, actions: &[ActionRef]) -> String {{
    let mut history: Vec<String> = config
        .history_ids()
        .into_iter()
        .map(|(h, rec)| format!("{{h}}:{{}}", rec.join(",")))
        .collect();
    history.sort();
    format!(
        "OK active={{}} history={{}} actions={{}}",
        config.active_ids().join(","),
        history.join(";"),
        acts(actions)
    )
}}

fn record(m: &Microstep) -> String {{
    let rows: Vec<String> = m.transitions.iter().map(|t| t.id().to_string()).collect();
    format!(
        "{{}}|{{}}|{{}}|{{}}",
        m.event.as_deref().unwrap_or("-"),
        rows.join(","),
        m.exited.join(","),
        m.entered.join(",")
    )
}}

fn show(result: &Result<StepResult, StepError<String>>) -> String {{
    let r = match result {{
        Ok(r) => r,
        Err(e) => return refusal(e),
    }};
    let mut history: Vec<String> = r
        .config
        .history_ids()
        .into_iter()
        .map(|(h, rec)| format!("{{h}}:{{}}", rec.join(",")))
        .collect();
    history.sort();
    format!(
        "OK active={{}} history={{}} actions={{}}",
        r.config.active_ids().join(","),
        history.join(";"),
        acts(&r.actions)
    )
}}

pub fn run(text: &str) {{
    let guards = Scripted {{
        seed: Cell::new(0),
        step: Cell::new(0),
        failing: Cell::new(None),
        quorums: Cell::new(None),
        quorum_fails: Cell::new(false),
        fixed: Cell::new(None),
        asked: std::cell::RefCell::new(Vec::new()),
    }};
    let mut limits = Limits::default();
    let mut config: Option<Config> = None;
    let mut last: Option<StepResult> = None;
    for line in text.lines() {{
        if line == "TIMERS" {{
            println!("{{}}", timers(last.as_ref()));
            continue;
        }}
{transition_arm}        if let Some(rest) = line.strip_prefix("LIMITS ") {{
            let n: Vec<usize> = rest.split(' ').map(|n| n.parse().expect("bound")).collect();
            limits.max_microsteps = n[0];
            limits.max_actions = n[1];
            limits.max_queued_events = n[2];
            println!("LIMITS");
            continue;
        }}
        if let Some(rest) = line.strip_prefix("ERRORS ") {{
            limits = limits.with_guard_errors_as_false(rest == "false");
            println!("ERRORS");
            continue;
        }}
        if let Some(rest) = line.strip_prefix("FAIL ") {{
            guards.failing.set(rest.parse().ok());
            println!("FAIL");
            continue;
        }}
        if let Some(rest) = line.strip_prefix("QUORUM ") {{
            guards.quorum_fails.set(rest == "fail");
            guards.quorums.set(match rest {{
                "met" => Some(true),
                "unmet" => Some(false),
                _ => None,
            }});
            println!("QUORUM");
            continue;
        }}
        if let Some(rest) = line.strip_prefix("GUARDS ") {{
            guards.fixed.set(match rest {{
                "hold" => Some(true),
                "fail" => Some(false),
                _ => None,
            }});
            println!("GUARDS");
            continue;
        }}
        if line == "ASKED" {{
            println!("ASKED {{}}", guards.asked.borrow().join(";"));
            guards.asked.borrow_mut().clear();
            continue;
        }}
        if let Some(rest) = line.strip_prefix("SET ") {{
            let (active, records) = rest.split_once(' ').unwrap_or((rest, ""));
            let active: Vec<&str> = active.split(',').collect();
            let records: Vec<(&str, Vec<&str>)> = records
                .split(';')
                .filter(|r| !r.is_empty())
                .map(|r| {{
                    let (h, rec) = r.split_once(':').expect("a record");
                    (h, rec.split(',').collect())
                }})
                .collect();
            let records: Vec<(&str, &[&str])> = records.iter().map(|(h, r)| (*h, r.as_slice())).collect();
            match Config::from_ids(&active, &records) {{
                Ok(set) => {{
                    println!("SET");
                    config = Some(set);
                }}
                Err(_) => println!("SET refused"),
            }}
            continue;
        }}
        let (traced, line) = match line.strip_prefix("TRACE ") {{
            Some(rest) => (true, rest),
            None => (false, line),
        }};
        let print = |r: &Result<StepResult, StepError<String>>| {{
            if traced {{ trace(r) }} else {{ show(r) }}
        }};
        if let Some(seed) = line.strip_prefix("RUN ") {{
            guards.seed.set(seed.parse().expect("seed"));
            guards.step.set(0);
            let result = Config::initial_with(&guards, &limits);
            println!("{{}}", print(&result));
            config = result.as_ref().ok().map(|r| r.config.clone());
            last = result.ok();
            continue;
        }}
        if let Some(seed) = line.strip_prefix("BEGIN ") {{
            guards.seed.set(seed.parse().expect("seed"));
            guards.step.set(0);
            last = None;
            let mut actions: Vec<ActionRef> = Vec::new();
            let mut run = || -> Result<Config, StepError<String>> {{
                let mut micro = begin_initial(&guards, &limits)?;
                loop {{
                    actions.extend_from_slice(micro.actions());
                    let raised = content_raised(micro.actions());
                    let here = micro.config().clone();
                    match Config::resume(micro, &raised, &guards)? {{
                        Some(next) => micro = next,
                        None => return Ok(here),
                    }}
                }}
            }};
            let result = run();
            match &result {{
                Err(e) => println!("{{}}", refusal(e)),
                Ok(end) => println!("{{}}", config_line(end, &actions)),
            }}
            config = result.ok();
            continue;
        }}
        let Some(current) = &config else {{
            println!("SKIP");
            continue;
        }};
        if line == "CANDS" {{
            let rows: Vec<String> = current
                .candidates()
                .iter()
                .map(|c| format!("{{}}:{{}}:{{}}", c.transition.id(), c.state.id(), c.source))
                .collect();
            println!("CANDS {{}}", rows.join(";"));
            continue;
        }}
        if line == "REBUILD" {{
            // The configuration as ids, and back.
            let active = current.active_ids();
            let history = current.history_ids();
            let records: Vec<(&str, &[&str])> = history.iter().map(|(h, r)| (*h, r.as_slice())).collect();
            match Config::from_ids(&active, &records) {{
                Ok(rebuilt) => {{
                    assert_eq!(&rebuilt, current, "rebuilt from its ids");
                    config = Some(rebuilt);
                    println!("REBUILD");
                }}
                Err(e) => println!("REBUILD {{e}}"),
            }}
            continue;
        }}
        if line == "TYPED" {{
            match Typed::try_from(current) {{
                Ok(typed) => println!("TYPED {{}}", Config::from(typed) == *current),
                Err(e) => println!("TYPED {{e}}"),
            }}
            continue;
        }}
        if line == "AVAIL" {{
            match current.available_with(&guards, &limits) {{
                Ok(rows) => {{
                    let rows: Vec<String> = rows
                        .iter()
                        .map(|a| {{
                            let verdict = match a.verdict {{
                                Verdict::Holds => "holds".to_string(),
                                Verdict::Shadowed => "shadowed".to_string(),
                                Verdict::Blocked(Blocked::Guard {{ guard, .. }}) => {{
                                    format!("guard:{{}}", guard.id())
                                }}
                                Verdict::Blocked(Blocked::Quorum {{ required, .. }}) => {{
                                    format!("quorum:{{required}}")
                                }}
                            }};
                            let c = a.candidate;
                            format!("{{}}:{{}}:{{}}:{{verdict}}", c.transition.id(), c.state.id(), c.source)
                        }})
                        .collect();
                    println!("AVAIL {{}}", rows.join(";"));
                }}
                Err(e) => println!("{{}}", refusal(&e)),
            }}
            continue;
        }}
        guards.step.set(guards.step.get() + 1);
        let looped = ["LOOP ", "MICRO ", "HOST ", "SKIP "]
            .iter()
            .enumerate()
            .find_map(|(kind, p)| line.strip_prefix(p).map(|name| (kind, name)));
        if let Some((kind, name)) = looped {{
            let mut actions: Vec<ActionRef> = Vec::new();
            let mut micros: Vec<String> = Vec::new();
            let mut run = || -> Result<Config, StepError<String>> {{
                let mut micro = current.begin_with(name, &guards, &limits)?;
                loop {{
                    actions.extend_from_slice(micro.actions());
                    micros.push(format!(
                        "{{:?}} {{}} {{}}",
                        micro.outcome(),
                        micro.microstep().map_or("-".to_string(), record),
                        config_line(micro.config(), micro.actions())
                    ));
                    let assigned = micro
                        .actions()
                        .iter()
                        .any(|a| matches!(a.action, ActionKind::Assign {{ .. }}));
                    if kind == 2 && assigned {{
                        guards.fixed.set(Some(true));
                    }}
                    if kind == 3 {{
                        for index in (1..micro.actions().len()).step_by(2) {{
                            micro.skip(index);
                        }}
                        if micros.len() == 1 {{
                            micro.raise_before(1, "extra");
                        }}
                    }}
                    let raised = content_raised(micro.actions());
                    let here = micro.config().clone();
                    match Config::resume(micro, &raised, &guards)? {{
                        Some(next) => micro = next,
                        None => return Ok(here),
                    }}
                }}
            }};
            let result = run();
            last = None;
            match (&result, kind) {{
                (Err(e), _) => println!("{{}}", refusal(e)),
                (Ok(end), 0) => println!("{{}}", config_line(end, &actions)),
                (Ok(_), 1 | 3) => println!("{{}}", micros.join(" / ")),
                (Ok(end), _) => println!("{{}} {{}}", config_line(end, &[]), micros.len()),
            }}
            if let Ok(end) = result {{
                config = Some(end);
            }}
            continue;
        }}
        if let Some(rest) = line.strip_prefix("FIRE ") {{
            let row: usize = rest.parse().expect("row");
            let result = current.fire_with(Transition::ALL[row], &guards, &limits);
            println!("{{}}", print(&result));
            if let Ok(r) = &result {{
                config = Some(r.config.clone());
            }}
            last = result.ok();
            continue;
        }}
        let result = current.step_with(line, &guards, &limits);
        println!("{{}}", print(&result));
        if let Ok(r) = &result {{
            config = Some(r.config.clone());
        }}
        last = result.ok();
    }}
}}
"#,
        transition_arm = transition_arm
    )
}

/// Generate the module of `ir`, build it with the driver in the working
/// directory of `test` and `name`, replay `script` on it and return what it
/// printed, one entry for each line.
pub fn run_generated(test: &str, name: &str, ir: &ResolvedChart, script: &str) -> Vec<String> {
    run_source(test, name, &gen_source(name, ir), script)
}

/// Build the module `source` with the driver in the working directory of
/// `test` and `name`, replay `script` on it and return what it printed, one
/// entry for each line.
pub fn run_source(test: &str, name: &str, source: &str, script: &str) -> Vec<String> {
    let dir = work_dir(test, name);
    write_into(&dir, "chart.rs", source);
    let driver = write_into(
        &dir,
        "driver.rs",
        &driver_source(asks_transition(source), Has::of(source)),
    );
    let script = write_into(&dir, "script.txt", script);
    let exe = dir.join(format!("driver{}", std::env::consts::EXE_SUFFIX));
    let built = output_within_for(
        rustc()
            .args(["--edition=2024", "-D", "warnings", "-o"])
            .arg(&exe)
            .arg(&driver),
        &format!("{name}: rustc of the driver"),
        COMPILE_DEADLINE,
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        built.status.success(),
        "{name}: the driver does not build:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let run = output_within(
        Command::new(&exe).arg(&script),
        &format!("{name}: the driver"),
    )
    .unwrap_or_else(|e| panic!("{e}"));
    assert!(
        run.status.success(),
        "{name}: the driver failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    String::from_utf8(run.stdout)
        .expect("utf-8")
        .lines()
        .map(String::from)
        .collect()
}
