//! The reference interpreter on SCXML documents and on resolved charts built
//! in code: entering and leaving states, history, parallel regions with a
//! join, conflict resolution, the bounds of a step, guards, quorums and their
//! errors, delays and timers, the check of the chart, machines that own their
//! chart, the transitions available, firing one, and microsteps run one at a
//! time.
#![cfg(feature = "interpret")]

#[path = "common/chart_gen.rs"]
pub mod chart_gen;
#[path = "common/json_schema.rs"]
pub mod json_schema;
// Public, so that the parts of the shared table this file does not read
// are not dead code.
#[path = "common/hostile_ir.rs"]
pub mod hostile_ir;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::sync::atomic::{AtomicI64, AtomicUsize, Ordering};
use std::sync::{Arc, LazyLock, Mutex, mpsc};
use std::time::{Duration, Instant};

use scxml::interpret::{
    ActionRef, Blocked, ByText, Configuration, Diagnosis, Env, Event, GuardContext, GuardError,
    GuardEvaluator, Limits, Machine, Outcome, Phase, Raised, StepError, StepResult, TimerRequest,
    Verdict, guard_fn, guards_by_text, initial, step,
};
use scxml::resolve::IrError;
use scxml::{
    Domain, Fingerprint, GuardId, ResolvedChart, StateId, StateKind, TransitionId, Unresolvable,
    parse_xml, resolve,
};

fn lower(body: &str, initial: &str) -> ResolvedChart {
    let xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    );
    resolve(&parse_xml(&xml).expect("test document parses")).expect("test document resolves")
}

/// The evaluator of `env`, built from two functions.
type ByFunctions = ByText<fn(&str) -> bool, fn(u32) -> bool>;

/// Every guard holds and every quorum is met.
static ALL_HOLD: LazyLock<ByFunctions> = LazyLock::new(|| {
    let guard: fn(&str) -> bool = |_| true;
    let quorum: fn(u32) -> bool = |_| true;
    guards_by_text(guard, quorum)
});

fn env() -> Env<'static> {
    Env::new(&*ALL_HOLD)
}

/// A chart in a document that declares the extension's namespace.
fn lower_ext(body: &str, initial: &str) -> ResolvedChart {
    let xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" xmlns:gnomes="http://gnomes.dev/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    );
    resolve(&parse_xml(&xml).expect("test document parses")).expect("test document resolves")
}

/// The machine of a chart the check admits.
fn machine(ir: &ResolvedChart) -> Machine<&ResolvedChart> {
    Machine::try_new(ir).expect("the chart passes the check")
}

fn start(ir: &ResolvedChart) -> Configuration {
    initial(ir, &env()).expect("initial settles").configuration
}

fn send(ir: &ResolvedChart, cfg: &Configuration, event: &str) -> StepResult {
    step(ir, cfg, &Event::new(event), &env()).expect("step succeeds")
}

fn active(cfg: &Configuration) -> Vec<&str> {
    cfg.active.iter().map(|s| s.as_str()).collect()
}

fn example(name: &str) -> ResolvedChart {
    let path = format!("{}/examples/{name}.scxml", env!("CARGO_MANIFEST_DIR"));
    resolve(&parse_xml(&std::fs::read_to_string(path).expect("example readable")).expect("parses"))
        .expect("resolves")
}

fn owners(actions: &[ActionRef], phase: Phase) -> Vec<&str> {
    actions
        .iter()
        .filter(|a| a.phase == phase)
        .map(|a| a.state.as_str())
        .collect()
}

// ── Entering and leaving states ──────────────────────────────────────────────

/// An atomic state is entered and left by a plain transition.
#[test]
fn atomic_state_is_entered_and_left_by_a_plain_transition() {
    let ir = lower(
        r#"<state id="s1"><transition event="done" target="pass"/></state><final id="pass"/>"#,
        "s1",
    );
    let cfg = start(&ir);
    assert_eq!(active(&cfg), ["s1"]);
    assert_eq!(active(&send(&ir, &cfg, "done").configuration), ["pass"]);
}

/// A compound state is entered through its initial child.
#[test]
fn compound_state_is_entered_through_its_initial_child() {
    let ir = lower(
        r#"<state id="s1" initial="s1_1"><state id="s1_1"><transition event="done" target="pass"/></state></state><final id="pass"/>"#,
        "s1",
    );
    let cfg = start(&ir);
    assert_eq!(active(&cfg), ["s1", "s1_1"]);
    assert_eq!(active(&send(&ir, &cfg, "done").configuration), ["pass"]);
}

/// Every region of a parallel state is active at once.
#[test]
fn every_region_of_a_parallel_state_is_active_at_once() {
    let ir = lower(
        r#"<parallel id="p">
             <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
             <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
           </parallel>"#,
        "p",
    );
    assert_eq!(active(&start(&ir)), ["p", "r1", "r1a", "r2", "r2a"]);
}

/// An eventless transition fires as soon as its state is entered.
#[test]
fn eventless_transition_fires_as_soon_as_its_state_is_entered() {
    let ir = lower(
        r#"<state id="a"><transition target="b"/></state><state id="b"><transition target="c"/></state><state id="c"/>"#,
        "a",
    );
    assert_eq!(active(&start(&ir)), ["c"]);
}

/// A guard that does not hold keeps the transition from firing.
#[test]
fn guard_that_does_not_hold_keeps_the_transition_from_firing() {
    let ir = lower(
        r#"<state id="a">
             <transition event="go" target="b" cond="no"/>
             <transition event="go" target="c" cond="yes"/>
           </state><state id="b"/><state id="c"/>"#,
        "a",
    );
    let guards = guard_fn(|_, text, _| Ok(text == "yes"), |_, _, _| Ok(true));
    let env = Env::new(&guards);
    let cfg = initial(&ir, &env).expect("initial").configuration;
    let next = step(&ir, &cfg, &Event::new("go"), &env).expect("step");
    assert_eq!(active(&next.configuration), ["c"]);
}

/// Several targets enter several regions.
#[test]
fn several_targets_enter_several_regions() {
    let ir = lower(
        r#"<state id="a"><transition event="go" target="r1b r2b"/></state>
           <parallel id="p">
             <state id="r1" initial="r1a"><state id="r1a"/><state id="r1b"/></state>
             <state id="r2" initial="r2a"><state id="r2a"/><state id="r2b"/></state>
           </parallel>"#,
        "a",
    );
    let next = send(&ir, &start(&ir), "go").configuration;
    assert_eq!(active(&next), ["p", "r1", "r1b", "r2", "r2b"]);
}

/// An internal transition to a descendant does not exit the source.
#[test]
fn internal_transition_to_a_descendant_does_not_exit_the_source() {
    let ir = lower(
        r#"<state id="p" initial="a">
             <onexit><log label="p-exit"/></onexit>
             <onentry><log label="p-entry"/></onentry>
             <transition event="in" target="b" type="internal"/>
             <transition event="out" target="b"/>
             <state id="a"/><state id="b"/>
           </state>"#,
        "p",
    );
    let cfg = start(&ir);
    let internal = send(&ir, &cfg, "in");
    assert_eq!(active(&internal.configuration), ["p", "b"]);
    assert!(
        owners(&internal.actions, Phase::Exit).is_empty(),
        "p must not exit"
    );
    assert!(
        owners(&internal.actions, Phase::Entry).is_empty(),
        "p must not re-enter"
    );

    let external = send(&ir, &cfg, "out");
    // `a` has no exit action of its own; only `p` does.
    assert_eq!(owners(&external.actions, Phase::Exit), ["p"]);
    assert_eq!(owners(&external.actions, Phase::Entry), ["p"]);
}

/// A top-level final state halts the machine, which then answers every
/// event with `Halted`.
#[test]
fn a_halted_machine_answers_halted() {
    let ir = lower(
        r#"<state id="a"><transition event="go" target="end"/></state><final id="end"/>"#,
        "a",
    );
    let machine = machine(&ir);
    let halted = send(&ir, &start(&ir), "go").configuration;
    assert!(halted.is_halted(&machine));
    let again = machine
        .step(&halted, &Event::new("go"), &env())
        .expect("step");
    assert_eq!(again.outcome, Outcome::Halted);
    assert_eq!(again.configuration, halted);
    assert!(again.actions.is_empty() && again.microsteps.is_empty());
    assert_eq!(again.halted, ir.state_id("end"));
    let diagnosis = machine
        .diagnose(&halted, &Event::new("go"), &env())
        .expect("diagnose");
    assert!(!diagnosis.fires && diagnosis.blocked.is_empty());
}

/// A raised event is consumed inside the same step.
#[test]
fn raised_event_is_consumed_inside_the_same_step() {
    let ir = lower(
        r#"<state id="a"><transition event="go" target="b"><raise event="next"/></transition></state>
           <state id="b"><transition event="next" target="c"/></state><state id="c"/>"#,
        "a",
    );
    let result = send(&ir, &start(&ir), "go");
    assert_eq!(active(&result.configuration), ["c"]);
    assert_eq!(
        result.actions.len(),
        1,
        "the raise stays visible as an action"
    );
    assert_eq!(result.actions[0].phase, Phase::Transition);
}

/// Event descriptors match by dot-delimited prefix and `*`.
#[test]
fn event_descriptors_match_prefixes_and_wildcards() {
    let ir = lower(
        r#"<state id="a">
             <transition event="error" target="b"/>
             <transition event="*" target="c"/>
           </state><state id="b"/><state id="c"/>"#,
        "a",
    );
    let cfg = start(&ir);
    assert_eq!(
        active(&send(&ir, &cfg, "error.timeout").configuration),
        ["b"]
    );
    assert_eq!(active(&send(&ir, &cfg, "errors").configuration), ["c"]);
    assert_eq!(active(&send(&ir, &cfg, "anything").configuration), ["c"]);
}

#[test]
fn an_event_nothing_matches_changes_nothing() {
    let ir = lower(
        r#"<state id="a"><transition event="go" target="b"/></state><state id="b"/>"#,
        "a",
    );
    let cfg = start(&ir);
    let result = send(&ir, &cfg, "unrelated");
    assert_eq!(result.configuration, cfg);
    assert!(result.actions.is_empty());
}

// ── History ──────────────────────────────────────────────────────────────────

fn drive(ir: &ResolvedChart, events: &[&str]) -> Configuration {
    events
        .iter()
        .fold(start(ir), |cfg, e| send(ir, &cfg, e).configuration)
}

#[test]
fn shallow_history_resumes_the_child_and_enters_it_by_default() {
    let ir = example("history_modes");
    let cfg = drive(
        &ir,
        &["assign", "evidence_complete", "interrupt", "resume_shallow"],
    );
    // The shallow history of `working` recorded `investigation`; the step
    // inside it is entered by default, so work restarts at `gathering`.
    assert_eq!(
        active(&cfg),
        ["working", "investigation", "gathering"],
        "history map: {:?}",
        cfg.history
    );
}

#[test]
fn deep_history_resumes_the_exact_step() {
    let ir = example("history_modes");
    let cfg = drive(
        &ir,
        &["assign", "evidence_complete", "interrupt", "resume_deep"],
    );
    assert_eq!(active(&cfg), ["working", "investigation", "analysis"]);
}

#[test]
fn history_records_what_was_active_at_each_exit() {
    let ir = example("history_modes");
    let paused = drive(&ir, &["assign", "evidence_complete", "interrupt"]);
    assert_eq!(active(&paused), ["paused"]);
    assert_eq!(
        paused
            .history
            .get("recent")
            .map(|v| v.iter().map(|s| s.as_str()).collect::<Vec<_>>()),
        Some(vec!["investigation"])
    );
    assert_eq!(
        paused
            .history
            .get("exact")
            .map(|v| v.iter().map(|s| s.as_str()).collect::<Vec<_>>()),
        Some(vec!["analysis"])
    );
}

#[test]
fn history_with_nothing_recorded_takes_its_default_row() {
    let ir = example("history_modes");
    // Pause immediately: the histories record `triage`; clear them to force
    // the default rows instead.
    let mut paused = drive(&ir, &["interrupt"]);
    paused.history.clear();
    let resumed = send(&ir, &paused, "resume_deep").configuration;
    assert_eq!(active(&resumed), ["working", "triage"]);
}

/// A history state with no default transition takes its parent's default
/// entry when nothing is recorded: the declared initial, else the first
/// child that is not a history state (validation's reachability rule 6).
#[test]
fn history_with_nothing_recorded_and_no_default_row_takes_its_parents_default_entry() {
    for (initial, entered) in [(r#" initial="b""#, "b"), ("", "a")] {
        let ir = lower(
            &format!(
                r#"<state id="x"><transition event="go" target="h"/></state>
                   <state id="p"{initial}>
                     <history id="h"/>
                     <state id="a"/>
                     <state id="b"/>
                   </state>"#
            ),
            "x",
        );
        let cfg = start(&ir);
        let resumed = send(&ir, &cfg, "go");
        assert_eq!(active(&resumed.configuration), ["p", entered], "{initial}");
        assert_eq!(
            owners(&resumed.actions, Phase::Transition),
            Vec::<&str>::new()
        );
    }
}

// ── History met while entering ───────────────────────────────────────────────
//
// Each configuration below is the one the W3C algorithm's Appendix D gives:
// addDescendantStatesToEnter replaces a history state by its record or its
// default wherever it meets one, and computeEntrySet's
// addAncestorStatesToEnter, from the states that replaced it up to the
// transition's domain, enters every region of a parallel ancestor that
// nothing entered covers.

/// The compound state `p`, whose initial names `h0`, the first of three
/// history children that write no transition, beside the parallel state `a`
/// of four regions `r0` to `r3`, each holding one atomic state; `out`
/// leaves `p` for `x`, whose `back` enters `p` again.
const INITIAL_HISTORY: &str = r#"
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
  <state id="x"><transition event="back" target="p"/></state>"#;

/// The chart starts in `p`, whose initial names `h0`: Appendix D replaces
/// `h0` by its default, the parent's default entry, which is `a` with every
/// region (the first child of `p` that is not a history state, since `p`'s
/// own initial names `h0`). Entered again, `p` restores `h0`'s record.
#[test]
fn the_first_configuration_substitutes_a_history_state_the_initial_names() {
    let ir = lower(INITIAL_HISTORY, "p");
    let every = ["p", "a", "r0", "c0", "r1", "c1", "r2", "c2", "r3", "c3"];
    let first = initial(&ir, &env()).expect("initial settles");
    assert_eq!(active(&first.configuration), every);
    let entered: Vec<&str> = first.microsteps[0]
        .entered
        .iter()
        .map(|&s| ir.states[s.index()].id.as_str())
        .collect();
    assert_eq!(entered, every);
    let left = send(&ir, &first.configuration, "out").configuration;
    assert_eq!(active(&left), ["x"]);
    assert_eq!(active(&send(&ir, &left, "back").configuration), every);
}

/// The chart's initial names the history state `h` itself, which writes no
/// transition: the chart starts in `h`'s parent and its default entry.
#[test]
fn a_chart_whose_initial_is_a_history_state_starts_in_its_default() {
    let ir = lower(
        r#"<state id="p" initial="a"><history id="h"/><state id="a"/></state>"#,
        "h",
    );
    assert_eq!(active(&start(&ir)), ["p", "a"]);
}

/// `s`, whose `go` enters the history state `ph` and whose `into` enters
/// `c`, beside `c`, whose initial names `ph`, the history child of the
/// parallel state `q` of the atomic regions `r1` to `r<regions>`; `ph`
/// writes `r1` as its default.
fn region_default(regions: usize) -> ResolvedChart {
    let mut body = String::from(
        r#"<state id="s"><transition event="go" target="ph"/><transition event="into" target="c"/></state><state id="c" initial="ph"><parallel id="q"><history id="ph"><transition target="r1"/></history>"#,
    );
    for i in 1..=regions {
        body.push_str(&format!(r#"<state id="r{i}"/>"#));
    }
    body.push_str("</parallel></state>");
    lower(&body, "s")
}

/// `c`, `q` and every region of `region_default(regions)`, in document
/// order.
fn region_default_entered(regions: usize) -> Vec<String> {
    let mut states = vec!["c".to_string(), "q".to_string()];
    states.extend((1..=regions).map(|i| format!("r{i}")));
    states
}

/// `go` enters `ph`, whose default names `r1` only: computeEntrySet's walk
/// from `r1` up to the root enters `q` with its other region.
#[test]
fn a_written_default_naming_one_region_completes_the_others() {
    let ir = region_default(2);
    let after = send(&ir, &start(&ir), "go").configuration;
    assert_eq!(active(&after), ["c", "q", "r1", "r2"]);
}

#[test]
fn a_written_default_naming_one_region_completes_the_others_at_two_thousand_regions() {
    let ir = region_default(2_000);
    let after = send(&ir, &start(&ir), "go").configuration;
    assert_eq!(after.active.len(), 2_002);
    assert_eq!(active(&after), region_default_entered(2_000));
}

/// `into` enters `c`, whose initial names `ph`: addDescendantStatesToEnter
/// replaces `ph` by `r1`, and its walk from `ph` up to `c` enters `q` with
/// its other region.
#[test]
fn a_transition_into_the_parent_completes_what_the_default_leaves_out() {
    let ir = region_default(2);
    let after = send(&ir, &start(&ir), "into").configuration;
    assert_eq!(active(&after), ["c", "q", "r1", "r2"]);
}

/// The row of `into` stores `c`, `q` and `ph` only, holding back the regions
/// of `q`, whose history child the set enters: the interpreter completes
/// them once it has replaced `ph`. The structural tier, which the
/// interpreter runs, admits the set.
#[test]
fn the_interpreter_completes_a_parallel_state_the_stored_entry_holds_back() {
    let mut ir = region_default(2);
    let held: Vec<StateId> = ["c", "q", "ph"]
        .iter()
        .map(|id| ir.state_id(id).expect("a state of the chart"))
        .collect();
    let into = row_on(&ir, "into");
    ir.transitions[into].exit_entry.entry = held;
    let machine = machine(&ir);
    let env = env();
    let first = machine.initial(&env).expect("initial").configuration;
    let after = machine
        .step(&first, &Event::new("into"), &env)
        .expect("step")
        .configuration;
    assert_eq!(active(&after), ["c", "q", "r1", "r2"]);
}

/// The chart starts in `c`, and its stored initial entry holds `c`, `q` and
/// `ph` only, with `q` written as its domain, which the full tier refuses
/// and the structural tier, which the interpreter runs, admits. The chart's
/// initial transition has the chart itself as its domain, so the walk up
/// from `r1`, which replaces `ph`, passes `q` and enters its other region.
#[test]
fn the_first_configuration_walks_up_to_the_root_whatever_domain_is_stored() {
    let mut ir = region_default(2);
    let at = |ir: &ResolvedChart, id: &str| ir.state_id(id).expect("a state of the chart");
    let (c, q) = (at(&ir, "c"), at(&ir, "q"));
    ir.initial = vec![c];
    ir.initial_entry.entry = vec![c, q, at(&ir, "ph")];
    ir.initial_entry.domain = Domain::State(q);
    assert_eq!(active(&start(&ir)), ["c", "q", "r1", "r2"]);
}

/// `go` enters `h1`, whose default names `k`, whose initial names the
/// history state `h2`, whose default names `k2`. Both defaults are taken,
/// with their actions; entered again, `p` restores both records.
const DEFAULT_PATH: &str = r#"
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
  </state>"#;

#[test]
fn a_history_state_on_a_default_path_is_substituted() {
    let ir = lower(DEFAULT_PATH, "s");
    let entered = send(&ir, &start(&ir), "go");
    assert_eq!(active(&entered.configuration), ["p", "k", "k2"]);
    assert_eq!(owners(&entered.actions, Phase::Transition), ["h1", "h2"]);
    let left = send(&ir, &entered.configuration, "back").configuration;
    assert_eq!(active(&left), ["s"]);
    let again = send(&ir, &left, "go");
    assert_eq!(active(&again.configuration), ["p", "k", "k2"]);
    assert_eq!(
        owners(&again.actions, Phase::Transition),
        Vec::<&str>::new()
    );
}

/// `back` enters the shallow history state `hP`, which recorded `A`;
/// `A`'s initial names `hq`, the deep history child of the parallel state
/// `Q`, which recorded `r1b` and `r2b`. Appendix D restores both records,
/// so the regions take their recorded leaves, not their defaults.
const RESTORED_RECORD: &str = r#"
  <state id="X">
    <transition event="go" target="P"/>
    <transition event="back" target="hP"/>
  </state>
  <state id="P" initial="A">
    <history id="hP"/>
    <state id="A" initial="hq">
      <parallel id="Q">
        <history id="hq" type="deep"/>
        <state id="r1" initial="r1a">
          <state id="r1a"><transition event="next" target="r1b"/></state>
          <state id="r1b"/>
        </state>
        <state id="r2" initial="r2a">
          <state id="r2a"><transition event="next" target="r2b"/></state>
          <state id="r2b"/>
        </state>
      </parallel>
    </state>
    <state id="B"/>
    <transition event="out" target="X"/>
  </state>"#;

#[test]
fn a_recorded_history_met_inside_a_restored_state_restores_its_record() {
    let ir = lower(RESTORED_RECORD, "X");
    let entered = drive(&ir, &["go"]);
    assert_eq!(active(&entered), ["P", "A", "Q", "r1", "r1a", "r2", "r2a"]);
    let left = drive(&ir, &["go", "next", "out"]);
    assert_eq!(active(&left), ["X"]);
    let recorded = |h: &str| {
        left.history
            .get(h)
            .map(|v| v.iter().map(|s| s.as_str()).collect::<Vec<_>>())
    };
    assert_eq!(recorded("hP"), Some(vec!["A"]));
    assert_eq!(recorded("hq"), Some(vec!["r1b", "r2b"]));
    assert_eq!(
        active(&send(&ir, &left, "back").configuration),
        ["P", "A", "Q", "r1", "r1b", "r2", "r2b"]
    );
}

/// The row of `go`, which enters `P` itself, stores `P`, `A`, `Q` and `hq`
/// only, holding back the regions of `Q`, whose history child `A`'s initial
/// names. With nothing recorded `hq` takes its default; once it recorded
/// `r1b` and `r2b`, entering `P` again restores that record alone, and no
/// region takes its default leaf beside it.
#[test]
fn the_interpreter_enters_only_the_record_of_a_history_state_the_stored_entry_holds() {
    let mut ir = lower(RESTORED_RECORD, "X");
    let held: Vec<StateId> = ["P", "A", "Q", "hq"]
        .iter()
        .map(|id| ir.state_id(id).expect("a state of the chart"))
        .collect();
    let go = row_on(&ir, "go");
    ir.transitions[go].exit_entry.entry = held;
    assert_eq!(
        active(&drive(&ir, &["go"])),
        ["P", "A", "Q", "r1", "r1a", "r2", "r2a"]
    );
    assert_eq!(
        active(&drive(&ir, &["go", "next", "out", "go"])),
        ["P", "A", "Q", "r1", "r1b", "r2", "r2b"]
    );
}

/// `go` enters `P` itself, whose initial names `A`, whose initial names
/// `hq`: once `hq` recorded `r1b` and `r2b`, the descent from `P` meets `hq`
/// and restores that record alone, and no region takes its default leaf
/// beside it.
#[test]
fn a_recorded_history_met_below_a_target_enters_only_its_record() {
    let ir = lower(RESTORED_RECORD, "X");
    assert_eq!(
        active(&drive(&ir, &["go", "next", "out", "go"])),
        ["P", "A", "Q", "r1", "r1b", "r2", "r2b"]
    );
}

/// The deep history state `hd`, a child of the parallel state `Q`, and the
/// deep history state `hw` above `Q` each record one leaf of each region;
/// restored through either, each region holds its recorded leaf and no
/// other.
const DEEP_UNDER_PARALLEL: &str = r#"
  <state id="X">
    <transition event="go" target="W"/>
    <transition event="back" target="hd"/>
    <transition event="back_above" target="hw"/>
  </state>
  <state id="W" initial="Q">
    <history id="hw" type="deep"/>
    <parallel id="Q">
      <history id="hd" type="deep"/>
      <state id="r1" initial="r1a">
        <state id="r1a"><transition event="next" target="r1b"/></state>
        <state id="r1b"/>
      </state>
      <state id="r2" initial="r2a">
        <state id="r2a"><transition event="next" target="r2b"/></state>
        <state id="r2b"/>
      </state>
    </parallel>
    <transition event="out" target="X"/>
  </state>"#;

#[test]
fn a_deep_history_under_a_parallel_state_restores_one_child_per_region() {
    let ir = lower(DEEP_UNDER_PARALLEL, "X");
    let restored = ["W", "Q", "r1", "r1b", "r2", "r2b"];
    for back in ["back", "back_above"] {
        let cfg = drive(&ir, &["go", "next", "out", back]);
        assert_eq!(active(&cfg), restored, "{back}");
    }
}

/// `body`, whose `h2` defaults to `h1`, lowered with `h2` defaulting to `a`
/// and then its written default set to `h1` in the IR: `resolve` refuses
/// the chart as written (`HistoryDefaultCycle`) and so does the full tier of
/// the check, but the machine runs the structural tier only.
fn with_defaults_in_a_cycle(body: &str, initial: &str) -> ResolvedChart {
    let cycle = r#"<history id="h2"><transition target="h1"/></history>"#;
    let xml = format!(
        r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="{initial}">{body}</scxml>"#
    );
    let written = parse_xml(&xml).expect("test document parses");
    assert!(matches!(
        resolve(&written),
        Err(scxml::ScxmlError::HistoryDefaultCycle(_))
    ));
    let mut ir = lower(
        &body.replace(
            cycle,
            r#"<history id="h2"><transition target="a"/></history>"#,
        ),
        initial,
    );
    let at = |id: &str| ir.states.iter().position(|s| s.id == id).expect(id);
    let (h1, h2) = (at("h1"), at("h2"));
    if let Some(scxml::HistoryDefault {
        targets: scxml::HistoryDefaultTargets::Written { targets, .. },
        ..
    }) = ir.states[h2].history_default.as_mut()
    {
        *targets = vec![StateId::new(u32::try_from(h1).expect("a position"))];
    }
    ir
}

/// `h1`'s default names `h2`, whose default names `h1`: Appendix D would
/// descend between them without end. The interpreter replaces each history
/// state once per list, so the replacement ends with no state, and `p`,
/// which the stored entry holds with no child entered, takes its default
/// entry, `a`.
#[test]
fn a_default_that_names_another_history_state_ends() {
    let ir = with_defaults_in_a_cycle(
        r#"<state id="s"><transition event="go" target="h1"/></state>
           <state id="p" initial="a">
             <history id="h1"><transition target="h2"/></history>
             <history id="h2"><transition target="h1"/></history>
             <state id="a"/>
           </state>"#,
        "s",
    );
    let (entered, took) = within_a_minute("two defaults naming each other", move || {
        let cfg = start(&ir);
        send(&ir, &cfg, "go").configuration
    });
    println!("entered in {took:?}");
    assert_eq!(active(&entered), ["p", "a"]);
}

/// The same cycle in a parallel state: the stored entry holds `P` back,
/// and once the replacement of `h1` ends with no state, every region of `P`
/// is entered by default.
#[test]
fn a_default_cycle_in_a_parallel_state_enters_every_region_by_default() {
    let ir = with_defaults_in_a_cycle(
        r#"<state id="s"><transition event="go" target="h1"/></state>
           <parallel id="P">
             <history id="h1"><transition target="h2"/></history>
             <history id="h2"><transition target="h1"/></history>
             <state id="a" initial="a1"><state id="a1"/><state id="a2"/></state>
             <state id="b"/>
           </parallel>"#,
        "s",
    );
    let (entered, took) = within_a_minute("a cycle in a parallel state", move || {
        let cfg = start(&ir);
        send(&ir, &cfg, "go").configuration
    });
    println!("entered in {took:?}");
    assert_eq!(active(&entered), ["P", "a", "a1", "b"]);
}

// ── History states replaced before the entry set is built ────────────────────

/// `o`, whose `go` names `targets`, beside `P`, which holds the deep history
/// states `h1`, defaulting to `x2`, and `h2`, defaulting to `r2`, declared
/// in the other order when `swapped`; the parallel state `a` of the regions
/// `r1` (entered at `x1`, with `x2` beside it) and `r2`; and `b`.
fn two_regions(targets: &str, swapped: bool) -> ResolvedChart {
    let h1 = r#"<history id="h1" type="deep"><transition target="x2"/></history>"#;
    let h2 = r#"<history id="h2" type="deep"><transition target="r2"/></history>"#;
    let histories = if swapped {
        format!("{h2}{h1}")
    } else {
        format!("{h1}{h2}")
    };
    lower(
        &format!(
            r#"<state id="o"><transition event="go" target="{targets}"/></state>
<state id="P"><transition event="out" target="o"/>{histories}
  <parallel id="a">
    <state id="r1" initial="x1"><state id="x1"/><state id="x2"><transition event="n" target="x1"/></state></state>
    <state id="r2"/>
  </parallel>
  <state id="b"/>
</state>"#
        ),
        "o",
    )
}

/// Both history states are replaced before the entry set is built, so `a`
/// is completed once and `r1` takes `x2` alone, whatever order the list is
/// written in and the history states are declared in. Once recorded, the
/// two records restore the configuration `P` left.
#[test]
fn two_history_states_whose_defaults_enter_two_regions_complete_the_parallel_state_once() {
    for targets in ["h1 h2", "h2 h1"] {
        for swapped in [false, true] {
            let ir = two_regions(targets, swapped);
            let what = format!("{targets}, swapped {swapped}");
            assert_eq!(
                active(&drive(&ir, &["go"])),
                ["P", "a", "r1", "x2", "r2"],
                "{what}"
            );
            assert_eq!(
                active(&drive(&ir, &["go", "n", "out", "go"])),
                ["P", "a", "r1", "x1", "r2"],
                "{what}"
            );
        }
    }
}

/// The deep history states `h1` and `h2` of `P`, whose one child is the
/// parallel state `a`, default to `x2` and `y2`, one in each region.
const SOLE_CHILD: &str = r#"<history id="h1" type="deep"><transition target="x2"/></history>
  <history id="h2" type="deep"><transition target="y2"/></history>
  <parallel id="a">
    <state id="r1" initial="x1"><state id="x1"/><state id="x2"/></state>
    <state id="r2" initial="y1"><state id="y1"/><state id="y2"/></state>
  </parallel>"#;

/// The pseudocode of Appendix D completes `a` with `y1` after it replaced
/// `h1`, then enters `y2` for `h2`: two children of `r2`. Each region takes
/// the state its default names, from a row, from `P`'s initial attribute,
/// from its `<initial>` element and from the chart's initial list.
#[test]
fn two_defaults_in_the_regions_of_a_sole_child_enter_one_state_in_each() {
    let expected = ["P", "a", "r1", "x2", "r2", "y2"];
    let row = lower(
        &format!(
            r#"<state id="o"><transition event="go" target="h1 h2"/></state><state id="P">{SOLE_CHILD}</state>"#
        ),
        "o",
    );
    assert_eq!(active(&drive(&row, &["go"])), expected, "row");
    for (body, initial) in [
        (
            format!(r#"<state id="P" initial="h1 h2">{SOLE_CHILD}</state>"#),
            "P",
        ),
        (
            format!(
                r#"<state id="P"><initial><transition target="h1 h2"/></initial>{SOLE_CHILD}</state>"#
            ),
            "P",
        ),
        (format!(r#"<state id="P">{SOLE_CHILD}</state>"#), "h1 h2"),
    ] {
        assert_eq!(active(&start(&lower(&body, initial))), expected, "{body}");
    }
}

/// The chart's initial list is taken only by the first entry, when no
/// history state holds a record, so it is read with every history state
/// replaced by its default. A shallow `h1` and a deep `h2` of `P` both
/// default to `a`, which is not atomic: a record could set `b` beside `a1`,
/// but none exists yet, and the list enters `P`, `a` and `a1`. The chart
/// resolves, its IR passes the check, and the interpreter enters that set.
#[test]
fn the_charts_initial_list_is_read_with_no_record() {
    let ir = lower(
        r#"<state id="P">
  <history id="h1" type="shallow"><transition target="a"/></history>
  <history id="h2" type="deep"><transition target="a"/></history>
  <state id="a"><state id="a1"/></state>
  <state id="b"/>
</state>"#,
        "h1 h2",
    );
    assert_eq!(ir.check(), Ok(()));
    assert_eq!(active(&start(&ir)), ["P", "a", "a1"]);
}

/// `P` holds the deep history state `h1`, defaulting to `x2`, and the
/// parallel state `a` of the region `r1` (entered at `x1`, with `x2` beside
/// it) and `second`; `o`'s `go` names `targets`.
fn beside_a_region(second: &str, targets: &str) -> ResolvedChart {
    lower(
        &format!(
            r#"<state id="o"><transition event="go" target="{targets}"/></state>
<state id="P"><transition event="out" target="o"/>
  <history id="h1" type="deep"><transition target="x2"/></history>
  <parallel id="a">
    <state id="r1" initial="x1"><state id="x1"/><state id="x2"/></state>
    {second}
  </parallel>
</state>"#
        ),
        "o",
    )
}

/// The stored entry of `h1 r2` held `r1` with its default `x1`, and the
/// default of `h1` then entered `x2` beside it. Every substitution of `h1`
/// enters `r1`, so the set holds `a` back and `r1` takes `x2` alone; the
/// same below a nested parallel state.
#[test]
fn a_history_state_beside_a_region_enters_only_what_it_restores_there() {
    let atomic = beside_a_region(r#"<state id="r2"/>"#, "h1 r2");
    assert_eq!(
        active(&drive(&atomic, &["go"])),
        ["P", "a", "r1", "x2", "r2"]
    );
    let nested = beside_a_region(
        r#"<parallel id="X">
      <state id="s1" initial="t1"><state id="t1"/><state id="t2"/></state>
      <state id="s2"/>
    </parallel>"#,
        "h1 s2",
    );
    assert_eq!(
        active(&drive(&nested, &["go"])),
        ["P", "a", "r1", "x2", "X", "s1", "t1", "s2"]
    );
}

/// The region `r2` holds the shallow history state `hq`, defaulting to
/// `q2`, and `q1`, its first child, and `q2`.
const NESTED_REGION: &str = r#"<state id="r2" initial="q1">
      <history id="hq"><transition target="q2"/></history>
      <state id="q1"/><state id="q2"/>
    </state>"#;

/// History states of nested parents named from outside them: `h1` of `P`
/// and `hq` of the region `r2` below it. Every record state leaves the
/// list legal, since the records of `r2` follow those of `P`, and after a
/// leave and a return the records agree and restore the same states. The
/// same two named by `P`'s initial attribute are admitted too.
#[test]
fn history_states_of_nested_parents_named_from_outside_enter_both() {
    let ir = beside_a_region(NESTED_REGION, "h1 hq");
    let entered = ["P", "a", "r1", "x2", "r2", "q2"];
    assert_eq!(active(&drive(&ir, &["go"])), entered);
    let left = drive(&ir, &["go", "out"]);
    assert_eq!(machine(&ir).check(&left), Ok(()));
    assert_eq!(active(&send(&ir, &left, "go").configuration), entered);
    let initial = lower(
        &format!(
            r#"<state id="P" initial="h1 hq">
  <history id="h1" type="deep"><transition target="x2"/></history>
  <parallel id="a">
    <state id="r1" initial="x1"><state id="x1"/><state id="x2"/></state>
    {NESTED_REGION}
  </parallel>
</state>"#
        ),
        "P",
    );
    assert_eq!(active(&start(&initial)), entered);
}

/// From inside `P`, which the row keeps, `r2` can record `q1` while `P`
/// keeps a record that holds `q2`: `w` would enter both. `resolve` refuses
/// the row.
#[test]
fn history_states_of_nested_parents_named_from_inside_the_outer_one_are_refused() {
    let xml = |targets: &str| {
        format!(
            r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="o">
<state id="o"><transition event="go" target="{targets}"/></state>
<state id="P"><transition event="out" target="o"/>
  <history id="h1" type="deep"><transition target="x2"/></history>
  <parallel id="a">
    <state id="r1" initial="x1"><state id="x1"><transition event="w" target="h1 hq"/></state><state id="x2"/></state>
    {NESTED_REGION}
  </parallel>
</state></scxml>"#
        )
    };
    let chart = parse_xml(&xml("h1 hq")).expect("parses");
    assert_eq!(
        resolve(&chart).map(drop),
        Err(scxml::ScxmlError::IllegalTargetSet {
            state: "x1".into(),
            transition: 0,
            first: "h1".into(),
            second: "hq".into(),
        })
    );
}

/// The parallel state `P` holds the deep history state `h1`, whose default
/// names `hq`, the shallow history state of the region `Q`. `w` names `h1`
/// and `q1`. With no record, `h1` stands for `q2`, so `Q` would hold `q1`
/// and `q2`.
const PINNED_DEFAULT: &str = r#"<state id="o"><transition event="go" target="P"/></state>
<parallel id="P">
  <history id="h1" type="deep"><transition target="hq"/></history>
  <state id="Q" initial="q1">
    <history id="hq"><transition target="q2"/></history>
    <state id="q1"><transition event="w" target="h1 q1"/></state>
    <state id="q2"/>
  </state>
  <state id="b"/>
</parallel>"#;

/// `P` holds the deep history states `h1`, whose default names `hq`, and
/// `h2`, whose default names `q2`. After `re`, `hq` records `q1`, so `w`
/// from `q2` would enter `q1` and `q2`.
const KEPT_DEFAULT: &str = r#"<state id="o"><transition event="go" target="P"/></state>
<state id="P" initial="Q">
  <history id="h1" type="deep"><transition target="hq"/></history>
  <history id="h2" type="deep"><transition target="q2"/></history>
  <state id="Q" initial="q1">
    <history id="hq"><transition target="q2"/></history>
    <state id="q1"><transition event="re" target="Q"/><transition event="n" target="q2"/></state>
    <state id="q2"><transition event="w" target="h1 h2"/></state>
  </state>
</state>"#;

/// `e` from `Q` names `h`, whose default leads to `Q`, and `hq`, which then
/// records `q2`: a state and one below it.
const ABOVE_ANOTHER: &str = r#"<parallel id="P">
  <history id="h" type="deep"><transition target="hr"/></history>
  <state id="R" initial="q2">
    <history id="hr" type="deep"><transition target="Q"/></history>
    <state id="Q" initial="q1">
      <transition event="e" target="h hq"/>
      <transition event="alone" target="h"/>
      <transition event="beside" target="hq b"/>
      <history id="hq" type="deep"><transition target="q1"/></history>
      <state id="q1"/>
      <state id="q2"/>
    </state>
  </state>
  <state id="b"/>
</parallel>"#;

/// `e` from `W` names `h`, whose default leads to `W`, and `hq` of the region
/// `Q` of `W`, which then records `q1`, the child `Q` starts at: the states
/// the two enter are a legal configuration all the same.
const ABOVE_REGION: &str = r#"<parallel id="P">
  <history id="h" type="deep"><transition target="hr"/></history>
  <state id="R" initial="W">
    <history id="hr" type="deep"><transition target="W"/></history>
    <parallel id="W">
      <transition event="e" target="h hq"/>
      <state id="Q" initial="q1">
        <history id="hq" type="deep"><transition target="q1"/></history>
        <state id="q1"/>
        <state id="q2"/>
      </state>
      <state id="v"/>
    </parallel>
  </state>
  <state id="b"/>
</parallel>"#;

/// `w` from `v1` names `h0` alone, whose default names `h1`, whose default is
/// `U`, and `hq`, which then records `u1` and `v1`: one written target that
/// stands for `U` and a state below it.
const ABOVE_BY_DEFAULT: &str = r#"<state id="W" initial="P">
  <history id="h0" type="deep"><transition target="h1 hq"/></history>
  <state id="P" initial="S">
    <history id="h1" type="deep"><transition target="U"/></history>
    <parallel id="S">
      <history id="hq" type="deep"><transition target="v1"/></history>
      <state id="U" initial="u1"><state id="u1"/></state>
      <state id="V" initial="v1"><state id="v1"><transition event="w" target="h0"/></state></state>
    </parallel>
  </state>
</state>"#;

/// Section 3.11 of the Recommendation allows no target to lie below another
/// one. `resolve` admits these rows, since only the records show it, and the
/// microstep is refused whether or not the states it would enter are a legal
/// configuration. A row that names one of the history states alone, or
/// beside a state apart from it, is taken.
#[test]
fn a_target_below_another_one_after_replacement_is_refused() {
    let cases = [
        (ABOVE_ANOTHER, "P", "Q", "e", "Q"),
        (ABOVE_REGION, "P", "W", "e", "W"),
        (ABOVE_BY_DEFAULT, "W", "v1", "w", "U"),
    ];
    for (body, initial, source, event, upper) in cases {
        let ir = lower(body, initial);
        let m = machine(&ir);
        let env = env();
        let row = ir
            .transitions
            .iter()
            .position(|t| ir.states[t.source.index()].id == source)
            .expect("the refused row");
        let expected = format!(
            "transitions {row} enter targets that are not legal together: \
             a target with another target below it '{upper}'"
        );
        let stepped = m
            .step(&drive(&ir, &[]), &Event::new(event), &env)
            .map(|r| r.configuration.active)
            .map_err(|e| e.to_string());
        assert_eq!(stepped, Err(expected.clone()), "step from {source}");
        let held = m.initial_held(&env).expect("initial").held;
        let held = m
            .step_held(held, &Event::new(event), &env)
            .map(|r| m.configuration_of(&r.held).expect("its own").active)
            .map_err(|e| e.to_string());
        assert_eq!(held, Err(expected), "step_held from {source}");
    }
    let ir = lower(ABOVE_ANOTHER, "P");
    for (event, child) in [("alone", "q1"), ("beside", "q2")] {
        let next = drive(&ir, &[event]);
        assert_eq!(active(&next), ["P", "R", "Q", child, "b"], "{event}");
    }
}

/// `resolve` admits both rows, since some records make each list legal.
/// `step` and `step_held` refuse the microstep that would give `Q` two
/// active children.
#[test]
fn a_microstep_into_an_illegal_configuration_is_refused() {
    let cases = [
        (PINNED_DEFAULT, "q1", &["go"][..]),
        (KEPT_DEFAULT, "q2", &["go", "re", "n"][..]),
    ];
    for (body, source, events) in cases {
        let ir = lower(body, "o");
        let m = machine(&ir);
        let env = env();
        let row = ir
            .transitions
            .iter()
            .position(|t| ir.states[t.source.index()].id == source)
            .expect("the row of w");
        let expected = format!(
            "transitions {row} enter a configuration that is not legal: \
             a compound state without exactly one active child 'Q'"
        );
        let w = Event::new("w");
        let stepped = m
            .step(&drive(&ir, events), &w, &env)
            .map(|r| r.configuration.active)
            .map_err(|e| e.to_string());
        assert_eq!(stepped, Err(expected.clone()), "step from {source}");
        let mut held = m.initial_held(&env).expect("initial").held;
        for e in events {
            held = m.step_held(held, &Event::new(*e), &env).expect("step").held;
        }
        let held = m
            .step_held(held, &w, &env)
            .map(|r| m.configuration_of(&r.held).expect("its own").active)
            .map_err(|e| e.to_string());
        assert_eq!(held, Err(expected), "step_held from {source}");
    }
}

// ── Parallel regions, join and conflicts ─────────────────────────────────────

const JOIN: &str = r#"
  <parallel id="p">
    <state id="r1" initial="a1">
      <state id="a1"><transition event="x" target="f1"/></state>
      <final id="f1"/>
    </state>
    <state id="r2" initial="a2">
      <state id="a2"><transition event="y" target="f2"/></state>
      <final id="f2"/>
    </state>
    <transition event="done.state.p" target="after"/>
  </parallel>
  <state id="after"/>"#;

#[test]
fn parallel_regions_join_when_every_region_is_final() {
    let ir = lower(JOIN, "p");
    let cfg = start(&ir);
    let after_x = send(&ir, &cfg, "x").configuration;
    assert_eq!(active(&after_x), ["p", "r1", "f1", "r2", "a2"]);
    let after_y = send(&ir, &after_x, "y").configuration;
    assert_eq!(active(&after_y), ["after"]);
}

#[test]
fn the_join_is_order_independent() {
    let ir = lower(JOIN, "p");
    let xy = drive(&ir, &["x", "y"]);
    let yx = drive(&ir, &["y", "x"]);
    assert_eq!(xy, yx);
    assert_eq!(active(&xy), ["after"]);
}

/// A parallel state of one region, with a history state beside the region
/// when `history` is set: `p` enters the region with it, and when the region
/// reaches its final state `done.state.r` comes first, then `done.state.p`.
fn one_region(history: bool) -> ResolvedChart {
    let history = if history {
        r#"<history id="h"><transition target="r"/></history>"#
    } else {
        ""
    };
    lower(
        &format!(
            r#"<parallel id="p">
                 {history}
                 <state id="r" initial="a">
                   <state id="a"><transition event="x" target="f"/></state>
                   <final id="f"/>
                 </state>
                 <transition event="done.state.r"/>
                 <transition event="done.state.p" target="after"/>
               </parallel>
               <state id="after"/>"#
        ),
        "p",
    )
}

#[test]
fn a_parallel_state_of_one_region_completes_when_its_region_is_final() {
    for history in [false, true] {
        let ir = one_region(history);
        let cfg = start(&ir);
        assert_eq!(active(&cfg), ["p", "r", "a"], "history: {history}");
        let x = send(&ir, &cfg, "x");
        let events: Vec<Option<&str>> = x
            .microsteps
            .iter()
            .map(|m| m.event.as_ref().map(|e| e.name.as_str()))
            .collect();
        assert_eq!(
            events,
            [Some("x"), Some("done.state.r"), Some("done.state.p")],
            "history: {history}"
        );
        assert_eq!(active(&x.configuration), ["after"], "history: {history}");
    }
}

/// `p` is a parallel state of one region `a`, beside its deep history
/// state `h`, whose default names `a`. Before any record, `e` in `a1`
/// targets `h`: the effective target `a` and the source `a1` give the
/// domain, the nearest compound ancestor above both, which lies above `p`.
/// So `e` exits `p` and enters it again, at `a1`.
#[test]
fn a_history_row_inside_a_parallel_state_of_one_region_exits_and_enters_it() {
    let ir = lower(
        r#"<parallel id="p">
             <onentry><log label="p in"/></onentry>
             <onexit><log label="p out"/></onexit>
             <history id="h" type="deep"><transition target="a"/></history>
             <state id="a" initial="a1">
               <state id="a1"><transition event="e" target="h"/></state>
               <state id="a2"/>
             </state>
           </parallel>"#,
        "p",
    );
    let cfg = start(&ir);
    assert_eq!(active(&cfg), ["p", "a", "a1"]);
    let e = send(&ir, &cfg, "e");
    assert_eq!(active(&e.configuration), ["p", "a", "a1"]);
    assert_eq!(logged(&ir, &e), [exit("p", "p out"), entry("p", "p in")]);
}

/// `p` is a parallel state of one region `a`, beside its deep history
/// state `h`, whose default names `a`; `next` moves `a` to `a2`, whose `e`
/// targets `h`. The domain is taken once, before the exits: with nothing
/// recorded the effective target is `a`, so the domain lies above `p`, and
/// `e` exits `a2`, `a` and `p`, recording `a2`, then enters `p`, `a` and
/// the restored `a2`. Appendix D's `computeEntrySet` calls
/// `getTransitionDomain` again after `exitStates` has recorded `a2`; read
/// so, the domain would be `a`, `p` would not be entered again, and the
/// configuration would hold `a` without its parent. Once `a2` is recorded,
/// `e` takes `a` as its domain under both readings.
#[test]
fn a_history_row_inside_a_parallel_state_of_one_region_takes_its_domain_before_the_exits() {
    let logs = |id: &str| {
        format!(
            r#"<onentry><log label="{id} in"/></onentry><onexit><log label="{id} out"/></onexit>"#
        )
    };
    let ir = lower(
        &format!(
            r#"<parallel id="p">{p}
                 <history id="h" type="deep"><transition target="a"/></history>
                 <state id="a" initial="a1">{a}
                   <state id="a1">{a1}<transition event="next" target="a2"/></state>
                   <state id="a2">{a2}<transition event="e" target="h"/></state>
                 </state>
               </parallel>"#,
            p = logs("p"),
            a = logs("a"),
            a1 = logs("a1"),
            a2 = logs("a2"),
        ),
        "p",
    );
    let cfg = drive(&ir, &["next"]);
    assert_eq!(active(&cfg), ["p", "a", "a2"]);
    assert!(cfg.history.is_empty(), "{cfg:?}");
    let e = send(&ir, &cfg, "e");
    assert_eq!(
        logged(&ir, &e),
        [
            exit("a2", "a2 out"),
            exit("a", "a out"),
            exit("p", "p out"),
            entry("p", "p in"),
            entry("a", "a in"),
            entry("a2", "a2 in"),
        ]
    );
    let cfg = e.configuration;
    assert_eq!(active(&cfg), ["p", "a", "a2"]);
    assert!(is_legal(&ir, &cfg), "{cfg:?}");
    let recorded: Option<Vec<String>> = cfg
        .history
        .get("h")
        .map(|r| r.iter().map(ToString::to_string).collect());
    assert_eq!(recorded, Some(vec!["a2".to_owned()]));
    let again = send(&ir, &cfg, "e");
    assert_eq!(
        logged(&ir, &again),
        [exit("a2", "a2 out"), entry("a2", "a2 in")]
    );
    assert_eq!(active(&again.configuration), ["p", "a", "a2"]);
}

/// `p` holds two final states as its regions. Section 3.4.2 of the
/// Recommendation gives a `<parallel>` no `<final>` child, and section 3.7
/// places `<final>` only in `<scxml>` or a compound `<state>`. Run, `p`
/// would complete on entering `x`, before `y` is entered, and once more on
/// entering `y`. So `resolve` and `validate` refuse the chart, naming the
/// first final state and its parallel parent, and the check of a resolved
/// chart refuses a region edited into a final state, before any run.
#[test]
fn a_final_child_of_a_parallel_state_is_refused_before_any_run() {
    let xml = r#"<scxml xmlns="http://www.w3.org/2005/07/scxml" version="1.0" initial="p">
        <parallel id="p">
          <final id="x"/>
          <final id="y"><onentry><raise event="ry"/></onentry></final>
          <transition event="ry"/>
          <transition event="done.state.p"/>
        </parallel>
      </scxml>"#;
    let chart = parse_xml(xml).expect("test document parses");
    let refusal = scxml::ScxmlError::FinalInParallel {
        state: "x".into(),
        parallel: "p".into(),
    };
    assert_eq!(resolve(&chart).map(|_| ()), Err(refusal.clone()));
    assert_eq!(scxml::validate(&chart), Err(refusal));

    // The same chart with compound regions resolves; editing the region
    // `y` into a final state is refused by the interpreter's check, and the
    // free functions surface that refusal instead of running.
    let mut ir = lower(
        r#"<parallel id="p">
             <state id="x" initial="x1"><final id="x1"/></state>
             <state id="y"/>
           </parallel>"#,
        "p",
    );
    let p = ir.state_id("p").expect("p is a state");
    let y = ir.state_id("y").expect("y is a state");
    ir.states[y.index()].kind = StateKind::Final;
    let edited = IrError::FinalInParallel {
        state: y,
        parallel: p,
    };
    assert_eq!(Machine::try_new(&ir).err(), Some(edited.clone()));
    assert!(matches!(initial(&ir, &env()), Err(StepError::Ir(e)) if e == edited));
}

#[test]
fn transitions_in_disjoint_regions_all_fire() {
    let ir = lower(
        r#"<parallel id="p">
             <state id="r1" initial="a1"><state id="a1"><transition event="go" target="b1"/></state><state id="b1"/></state>
             <state id="r2" initial="a2"><state id="a2"><transition event="go" target="b2"/></state><state id="b2"/></state>
           </parallel>"#,
        "p",
    );
    let next = send(&ir, &start(&ir), "go").configuration;
    assert_eq!(active(&next), ["p", "r1", "b1", "r2", "b2"]);
}

#[test]
fn overlapping_transitions_keep_the_first_in_document_order() {
    let ir = lower(
        r#"<parallel id="p">
             <state id="r1" initial="a1"><state id="a1"><transition event="go" target="out"/></state></state>
             <state id="r2" initial="a2"><state id="a2"><transition event="go" target="b2"/></state><state id="b2"/></state>
           </parallel>
           <state id="out"/>"#,
        "p",
    );
    // r1's transition leaves the whole parallel state, so its exit set contains
    // a2; r2's transition would exit a2 too. Neither source is a descendant of
    // the other, so the earlier one wins and the later one is dropped.
    let next = send(&ir, &start(&ir), "go").configuration;
    assert_eq!(active(&next), ["out"]);
}

#[test]
fn a_descendant_source_displaces_an_ancestor_source() {
    // The parallel state's own transition is inherited by `a1`, which comes
    // first in document order, so it is selected first. `a2` has a transition of
    // its own, whose source is a descendant of the parallel state and whose exit
    // set overlaps: the more specific transition replaces the earlier one.
    let ir = lower(
        r#"<parallel id="p">
             <transition event="go" target="out"/>
             <state id="r1" initial="a1"><state id="a1"/></state>
             <state id="r2" initial="a2"><state id="a2"><transition event="go" target="b2"/></state><state id="b2"/></state>
           </parallel>
           <state id="out"/>"#,
        "p",
    );
    let next = send(&ir, &start(&ir), "go").configuration;
    assert_eq!(active(&next), ["p", "r1", "a1", "r2", "b2"]);
}

#[test]
fn a_descendant_transition_that_came_first_keeps_its_place() {
    // Here the specific transition (`a1`'s own) is selected first and the
    // inherited ancestor transition is dropped, by the document-order rule.
    let ir = lower(
        r#"<parallel id="p">
             <transition event="go" target="out"/>
             <state id="r1" initial="a1"><state id="a1"><transition event="go" target="b1"/></state><state id="b1"/></state>
             <state id="r2" initial="a2"><state id="a2"/></state>
           </parallel>
           <state id="out"/>"#,
        "p",
    );
    let next = send(&ir, &start(&ir), "go").configuration;
    assert_eq!(active(&next), ["p", "r1", "b1", "r2", "a2"]);
}

/// The events of the microsteps of `result`, in order.
fn microstep_events(result: &StepResult) -> Vec<&str> {
    result
        .microsteps
        .iter()
        .map(|m| m.event.as_ref().map_or("", |e| e.name.as_str()))
        .collect()
}

/// `outer` has a compound region and a region that is itself a parallel
/// state. A targetless row on `done.state` makes every done event a
/// microstep, so the events show which states completed; `ALL` enters a
/// final state in every region at once, and `finished`'s row on
/// `done.state.outer` makes a second completion of `outer` a microstep too.
const NESTED_JOIN: &str = r#"
  <parallel id="outer">
    <transition event="done.state.outer" target="finished"/>
    <transition event="done.state"/>
    <transition event="ALL" target="sent virus_ok hash_ok"/>
    <state id="transfer" initial="sending">
      <state id="sending"><transition event="UPLOADED" target="sent"/></state>
      <final id="sent"/>
    </state>
    <parallel id="checks">
      <state id="virus" initial="scanning">
        <state id="scanning"><transition event="CHECKED" target="virus_ok"/></state>
        <final id="virus_ok"/>
      </state>
      <state id="hash" initial="hashing">
        <state id="hashing"><transition event="CHECKED" target="hash_ok"/></state>
        <final id="hash_ok"/>
      </state>
    </parallel>
  </parallel>
  <state id="finished"><transition event="done.state.outer"/></state>"#;

#[test]
fn a_parallel_state_completes_whichever_region_reaches_its_final_state_last() {
    let ir = lower(NESTED_JOIN, "outer");

    // The compound region finishes last.
    let checked = send(&ir, &start(&ir), "CHECKED");
    assert_eq!(
        microstep_events(&checked),
        [
            "CHECKED",
            "done.state.virus",
            "done.state.hash",
            "done.state.checks"
        ]
    );
    let checks_first = send(&ir, &checked.configuration, "UPLOADED");
    assert_eq!(
        microstep_events(&checks_first),
        ["UPLOADED", "done.state.transfer", "done.state.outer"]
    );
    assert_eq!(active(&checks_first.configuration), ["finished"]);
    assert!(is_legal(&ir, &checks_first.configuration));

    // The nested parallel region finishes last: its done event is followed
    // by the outer state's.
    let uploaded = send(&ir, &start(&ir), "UPLOADED");
    assert_eq!(
        microstep_events(&uploaded),
        ["UPLOADED", "done.state.transfer"]
    );
    assert_eq!(
        active(&uploaded.configuration),
        [
            "outer", "transfer", "sent", "checks", "virus", "scanning", "hash", "hashing"
        ]
    );
    let upload_first = send(&ir, &uploaded.configuration, "CHECKED");
    assert_eq!(
        microstep_events(&upload_first),
        [
            "CHECKED",
            "done.state.virus",
            "done.state.hash",
            "done.state.checks",
            "done.state.outer"
        ]
    );
    assert_eq!(active(&upload_first.configuration), ["finished"]);
    assert!(is_legal(&ir, &upload_first.configuration));

    assert_eq!(checks_first.configuration, upload_first.configuration);
}

/// A transition that enters a final state in every region in one microstep
/// completes `checks` when the last of them is entered, then `outer`, and
/// each once: no second `done.state.outer` reaches `finished`.
#[test]
fn a_parallel_state_whose_regions_all_finish_in_one_microstep_completes_once() {
    let ir = lower(NESTED_JOIN, "outer");
    let all = send(&ir, &start(&ir), "ALL");
    assert_eq!(
        microstep_events(&all),
        [
            "ALL",
            "done.state.transfer",
            "done.state.virus",
            "done.state.hash",
            "done.state.checks",
            "done.state.outer"
        ]
    );
    assert_eq!(active(&all.configuration), ["finished"]);
    assert!(is_legal(&ir, &all.configuration));
}

/// `outer` is a parallel state of one region, `inner`, itself a parallel
/// state of two compound regions. When both regions of `inner` reach their
/// final states, `inner` completes, and with it `outer`.
#[test]
fn a_parallel_state_of_one_region_completes_when_its_parallel_region_does() {
    let ir = lower(
        r#"<parallel id="outer">
             <transition event="done.state.outer" target="finished"/>
             <transition event="done.state"/>
             <parallel id="inner">
               <state id="a" initial="a1">
                 <state id="a1"><transition event="go" target="a2"/></state>
                 <final id="a2"/>
               </state>
               <state id="b" initial="b1">
                 <state id="b1"><transition event="go" target="b2"/></state>
                 <final id="b2"/>
               </state>
             </parallel>
           </parallel>
           <state id="finished"/>"#,
        "outer",
    );
    let done = send(&ir, &start(&ir), "go");
    assert_eq!(
        microstep_events(&done),
        [
            "go",
            "done.state.a",
            "done.state.b",
            "done.state.inner",
            "done.state.outer"
        ]
    );
    assert_eq!(active(&done.configuration), ["finished"]);
    assert!(is_legal(&ir, &done.configuration));
}

// ── Bounds, guard errors, delays ─────────────────────────────────────────────

const LOOP: &str = r#"<state id="a"><transition target="b"/></state><state id="b"><transition target="a"/></state>"#;

#[test]
fn an_eventless_cycle_is_refused_by_name_with_its_bound() {
    let ir = lower(LOOP, "a");
    let err = initial(&ir, &env()).expect_err("must not settle");
    match err {
        StepError::Livelock {
            bound,
            configuration,
            transitions,
        } => {
            assert_eq!(bound, 1000);
            assert_eq!(configuration.len(), 1);
            let (a_to_b, b_to_a) = (TransitionId::new(0), TransitionId::new(1));
            assert!(transitions.contains(&a_to_b), "{transitions:?}");
            assert!(transitions.contains(&b_to_a), "{transitions:?}");
        }
        other => panic!("expected Livelock, got {other:?}"),
    }
}

#[test]
fn the_bound_is_the_one_configured() {
    let ir = lower(LOOP, "a");
    let env = env().with_limits(Limits::default().with_max_microsteps(7));
    let err = initial(&ir, &env).expect_err("must not settle");
    assert!(
        matches!(err, StepError::Livelock { bound: 7, .. }),
        "{err:?}"
    );
    assert!(err.to_string().contains("7 microsteps"), "{err}");
}

#[test]
fn a_raise_loop_is_refused_too() {
    let ir = lower(
        r#"<state id="a"><transition event="e" target="a"><raise event="e"/></transition></state>"#,
        "a",
    );
    let err = step(&ir, &start(&ir), &Event::new("e"), &env()).expect_err("must not settle");
    assert!(
        matches!(err, StepError::Livelock { bound: 1000, .. }),
        "{err:?}"
    );
}

/// Fails every guard it is asked with the error it makes.
struct Failing(fn() -> GuardError);

impl GuardEvaluator for Failing {
    fn holds(
        &self,
        _guard: GuardId,
        _text: &str,
        _ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Err((self.0)())
    }

    fn quorum_met(
        &self,
        _transition: TransitionId,
        _required: u32,
        _ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Err((self.0)())
    }
}

#[test]
fn a_guard_error_propagates_unchanged() {
    let ir = lower(
        r#"<state id="a"><transition event="go" target="b" cond=" g "/></state><state id="b"/>"#,
        "a",
    );
    let guards = Failing(|| GuardError::new("the ledger is unreachable"));
    let env = Env::new(&guards);
    let cfg = initial(&ir, &env)
        .expect("initial has no guard")
        .configuration;
    let err = step(&ir, &cfg, &Event::new("go"), &env).expect_err("guard error");
    assert_eq!(
        err,
        StepError::Guard {
            transition: TransitionId::new(0),
            guard: Some(GuardId::new(0)),
            error: GuardError::new("the ledger is unreachable"),
        }
    );
    assert_eq!(ir.guard(GuardId::new(0)), Some("g"));
}

#[test]
fn a_typed_guard_error_is_recovered_by_downcast() {
    use std::error::Error as _;
    let ir = lower(
        r#"<state id="a"><transition event="go" target="b" cond="funded"/></state><state id="b"/>"#,
        "a",
    );
    let guards = Failing(|| GuardError::from_error(std::io::Error::other("ledger")));
    let env = Env::new(&guards);
    let err = step(&ir, &start(&ir), &Event::new("go"), &env).expect_err("guard error");
    assert!(
        matches!(
            err,
            StepError::Guard {
                transition,
                guard: Some(_),
                ..
            } if transition == TransitionId::new(0)
        ),
        "{err:?}"
    );
    let guard_error = err
        .source()
        .and_then(|e| e.downcast_ref::<GuardError>())
        .expect("the step error's source is the guard error");
    assert_eq!(guard_error.message(), "ledger");
    let io = guard_error
        .source()
        .and_then(|e| e.downcast_ref::<std::io::Error>())
        .expect("the guard error's source is the io error");
    assert_eq!(io.to_string(), "ledger");
}

#[test]
fn timers_carry_the_parsed_delay_and_fixed_refuses_calendar_units() {
    let ir = lower(
        r#"<state id="a"><transition event="soon" target="b" delay="PT30M"/></state>
           <state id="b"><transition event="later" target="c" delay="P1W"/></state>
           <state id="c"><transition event="much_later" target="d" delay="P1M"/></state>
           <state id="d"><transition event="now" target="a" delay="PT0.5S"/></state>"#,
        "a",
    );
    let machine = machine(&ir);
    let env = env();
    let mut result = machine.initial(&env).expect("initial");
    let mut delays = Vec::new();
    for event in ["soon", "later", "much_later", "now"] {
        let starts: Vec<TimerRequest> = result
            .timers(&ir)
            .into_iter()
            .filter(|t| matches!(t, TimerRequest::Start { .. }))
            .collect();
        let [
            TimerRequest::Start {
                state,
                transition,
                delay,
            },
        ] = starts.as_slice()
        else {
            panic!("one start: {starts:?}");
        };
        let row = &ir.transitions[transition.index()];
        assert_eq!(row.delay, Some(*delay));
        assert_eq!(row.source, *state);
        delays.push(*delay);
        result = machine
            .step(&result.configuration, &Event::new(event), &env)
            .expect("step");
    }
    assert_eq!(delays[0].fixed(), Ok(Duration::from_secs(1_800)));
    assert_eq!(delays[1].fixed(), Ok(Duration::from_secs(604_800)));
    assert_eq!(delays[2].months(), 1);
    assert_eq!(delays[2].fixed(), Err(Unresolvable::Months));
    assert_eq!(delays[3].fixed(), Ok(Duration::from_millis(500)));
}

#[cfg(feature = "xstate")]
#[test]
fn an_imported_xstate_delay_waits_in_its_state() {
    let chart = scxml::parse_xstate(
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"1500":"b"}},"b":{"type":"final"}}}"#,
    )
    .expect("the machine imports");
    let ir = resolve(&chart).expect("the machine resolves");
    // An `after` imports as an eventless delayed row, which waits for its
    // timer: the first configuration rests in `a`.
    let first = initial(&ir, &env()).expect("initial settles");
    assert_eq!(active(&first.configuration), ["a"]);
    let requests = first.timers(&ir);
    let [TimerRequest::Start { delay, .. }] = requests.as_slice() else {
        panic!("one start: {requests:?}");
    };
    assert_eq!(delay.fixed(), Ok(Duration::from_millis(1_500)));
}

#[test]
fn an_unknown_state_in_a_configuration_is_refused() {
    let ir = lower(r#"<state id="a"/>"#, "a");
    let cfg = Configuration {
        active: vec!["ghost".into()],
        history: Default::default(),
    };
    let err = step(&ir, &cfg, &Event::new("e"), &env()).expect_err("unknown state");
    assert_eq!(
        err,
        StepError::Configuration {
            reason: "a state the chart does not have",
            state: Some("ghost".into()),
        }
    );
}

// ── Reading the resolved chart ───────────────────────────────────────────────

/// Every example of the examples folder, in order of file name, resolved.
fn examples() -> Vec<(String, ResolvedChart)> {
    let dir = format!("{}/examples", env!("CARGO_MANIFEST_DIR"));
    let mut paths: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .expect("examples folder readable")
        .map(|entry| entry.expect("examples entry").path())
        .filter(|path| path.extension().is_some_and(|e| e == "scxml"))
        .collect();
    paths.sort();
    paths
        .into_iter()
        .map(|path| {
            let text = std::fs::read_to_string(&path).expect("example readable");
            let ir = resolve(&parse_xml(&text).expect("example parses")).expect("example resolves");
            (path.display().to_string(), ir)
        })
        .collect()
}

/// The chart's event names, three times round.
fn rounds(ir: &ResolvedChart) -> Vec<Event> {
    ir.events
        .iter()
        .cycle()
        .take(3 * ir.events.len())
        .map(|e| Event::new(e.as_str()))
        .collect()
}

/// The XML reader takes one id for the chart's `initial`, so the chart is
/// built through the model, which holds a list.
#[test]
fn the_chart_initial_list_enters_every_state_it_names() {
    let region = |id: &str| {
        scxml::State::compound(
            id,
            format!("{id}1"),
            vec![
                scxml::State::atomic(format!("{id}1")),
                scxml::State::atomic(format!("{id}2")),
            ],
        )
    };
    let mut chart = scxml::Statechart::new(
        "p",
        vec![scxml::State::parallel("p", vec![region("a"), region("b")])],
    );
    chart.initial = vec!["a2".into(), "b2".into()];
    let ir = resolve(&chart).expect("the chart resolves");
    assert_eq!(active(&start(&ir)), ["p", "a", "a2", "b", "b2"]);
}

#[test]
fn a_through_history_domain_exits_as_its_upper_domain() {
    let ir = lower(
        r#"<state id="p" initial="a">
             <state id="a">
               <onexit><log label="a"/></onexit>
               <transition event="in" target="b"/>
               <transition event="out" target="q"/>
             </state>
             <state id="b"><onexit><log label="b"/></onexit></state>
           </state>
           <state id="q"/>"#,
        "p",
    );
    let mut through = ir.clone();
    for row in &mut through.transitions {
        let upper = match &row.exit_entry.domain {
            Domain::State(d) => Some(*d),
            Domain::Root => None,
            other => panic!("unexpected domain {other:?}"),
        };
        row.exit_entry.domain = Domain::ThroughHistory { upper };
    }
    let (plain, mutated) = (machine(&ir), machine(&through));
    let env = env();
    let cfg = plain.initial(&env).expect("initial").configuration;
    for event in ["in", "out"] {
        let event = Event::new(event);
        let expected = plain.step(&cfg, &event, &env).expect("step");
        assert_eq!(
            mutated.step(&cfg, &event, &env),
            Ok(expected),
            "{}",
            event.name
        );
    }
}

#[test]
fn descriptors_match_a_name_and_its_continuations() {
    for attribute in ["error", "error.", "error.*"] {
        let ir = lower(
            &format!(
                r#"<state id="a"><transition event="{attribute}" target="b"/></state><state id="b"/>"#
            ),
            "a",
        );
        let cfg = start(&ir);
        for (event, after) in [("error", "b"), ("error.send", "b"), ("errors", "a")] {
            assert_eq!(
                active(&send(&ir, &cfg, event).configuration),
                [after],
                "{attribute} on {event}"
            );
        }
    }
    let ir = lower(
        r#"<state id="s"><transition event="a b" target="t"/></state><state id="t"/>"#,
        "s",
    );
    let cfg = start(&ir);
    for event in ["a", "b"] {
        assert_eq!(
            active(&send(&ir, &cfg, event).configuration),
            ["t"],
            "{event}"
        );
    }
}

/// Records every guard it is asked, and answers by the parity of the
/// guard text's length.
#[derive(Default)]
struct Recording {
    asked: Mutex<Vec<(GuardId, String)>>,
}

impl GuardEvaluator for Recording {
    fn holds(
        &self,
        guard: GuardId,
        text: &str,
        _ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        self.asked
            .lock()
            .expect("lock")
            .push((guard, text.to_string()));
        Ok(text.len().is_multiple_of(2))
    }

    fn quorum_met(
        &self,
        _transition: TransitionId,
        _required: u32,
        _ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(true)
    }
}

#[test]
fn the_evaluator_is_asked_the_table_text_of_each_guard() {
    let mut asked_any = false;
    for (name, ir) in examples() {
        let recording = Recording::default();
        let env = Env::new(&recording);
        let machine = machine(&ir);
        let mut cfg = machine.initial(&env).expect("initial").configuration;
        for event in rounds(&ir) {
            if let Ok(next) = machine.step(&cfg, &event, &env) {
                cfg = next.configuration;
            }
        }
        let asked = recording.asked.into_inner().expect("lock");
        asked_any |= !asked.is_empty();
        for (id, text) in asked {
            assert_eq!(ir.guard(id), Some(text.as_str()), "{name}");
        }
    }
    assert!(asked_any, "no example asked a guard");
}

#[test]
fn leaves_and_halt_read_the_index() {
    for (name, ir) in examples() {
        let machine = machine(&ir);
        let env = env();
        let mut reached = vec![machine.initial(&env).expect("initial").configuration];
        for event in rounds(&ir) {
            let last = reached.last().expect("a configuration").clone();
            if let Ok(next) = machine.step(&last, &event, &env) {
                reached.push(next.configuration);
            }
        }
        for cfg in &reached {
            let scanned: Vec<&str> = cfg
                .active
                .iter()
                .map(|s| s.as_str())
                .filter(|id| {
                    let state = ir
                        .states
                        .iter()
                        .find(|s| s.id == *id)
                        .expect("an active state is in the chart");
                    !state
                        .children
                        .iter()
                        .any(|c| cfg.is_active(&ir.states[c.index()].id))
                })
                .collect();
            assert_eq!(cfg.leaves(&machine).collect::<Vec<_>>(), scanned, "{name}");
            let halted = ir
                .states
                .iter()
                .any(|s| s.parent.is_none() && s.kind == StateKind::Final && cfg.is_active(&s.id));
            assert_eq!(cfg.is_halted(&machine), halted, "{name}");
        }
    }
}

// ── The check before any walk ────────────────────────────────────────────────

/// Run `f` on its own thread and wait at most 60 seconds for its answer,
/// with the time the call took. A call that never returns fails the test
/// instead of hanging the suite; the bound asserts nothing about cost.
fn within_a_minute<T: Send + 'static>(
    what: &str,
    f: impl FnOnce() -> T + Send + 'static,
) -> (T, Duration) {
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let start = Instant::now();
        let value = f();
        let _ = tx.send((value, start.elapsed()));
    });
    rx.recv_timeout(Duration::from_secs(60))
        .unwrap_or_else(|_| panic!("{what} did not return within 60 seconds"))
}

/// The position of the first transition with a descriptor named `event`.
fn row_on(ir: &ResolvedChart, event: &str) -> usize {
    ir.transitions
        .iter()
        .position(|t| t.descriptors.iter().any(|d| d.name() == Some(event)))
        .expect("a transition on the event")
}

#[test]
fn try_new_refuses_a_hostile_ir_by_name() {
    let rows: Vec<hostile_ir::Hostile> = hostile_ir::hostile()
        .into_iter()
        .filter(|row| row.tier == hostile_ir::Tier::Structural)
        .collect();
    assert!(!rows.is_empty());
    println!("{} structural rows", rows.len());
    for row in rows {
        let (what, chart, expected) = (row.what, row.chart, row.refusal);
        let (answer, took) = within_a_minute(what, move || Machine::try_new(&chart).err());
        assert_eq!(answer, Some(expected), "{what}");
        println!("{what}: refused in {took:?}");
    }
}

#[test]
fn try_new_runs_what_the_structural_tier_admits() {
    let base = example("history_modes");
    let at = |name: &str| base.state_id(name).expect("a state of the example");
    let mut rows: Vec<(&str, ResolvedChart)> = Vec::new();

    let mut ir = base.clone();
    let assign = row_on(&ir, "assign");
    ir.transitions[assign].exit_entry.entry = vec![at("gathering"), at("analysis")];
    rows.push(("an entry set naming two siblings", ir));

    let mut ir = base.clone();
    let complete = row_on(&ir, "evidence_complete");
    ir.transitions[complete].exit_entry.domain = Domain::State(at("paused"));
    rows.push(("a domain that is not an ancestor", ir));

    let mut ir = base.clone();
    ir.states[at("investigation").index()].initial = vec![at("investigation")];
    let own_default = ir.clone();
    rows.push(("a compound whose initial names itself", ir));

    // Whether the configuration this chart enters is legal is not asserted
    // here: entering a history state as the chart's initial is the history
    // substitution's to decide.
    let mut ir = base.clone();
    ir.initial = vec![at("recent")];
    rows.push(("a chart initial naming a history state", ir));

    let events: Vec<Event> = base
        .events
        .iter()
        .cycle()
        .take(50)
        .map(|e| Event::new(e.as_str()))
        .collect();
    for (name, ir) in rows {
        let events = events.clone();
        let ((), took) = within_a_minute(name, move || {
            let machine = Machine::try_new(&ir).expect("the structural tier admits it");
            let env = env();
            if let Ok(start) = machine.initial(&env) {
                let mut cfg = start.configuration;
                for event in &events {
                    if let Ok(next) = machine.step(&cfg, event, &env) {
                        cfg = next.configuration;
                    }
                }
            }
        });
        println!("{name}: ran in {took:?}");
    }

    // The engines read a compound's initial through the filter of proper
    // descendants, so the compound enters its first child.
    let entered = send(&own_default, &start(&own_default), "assign").configuration;
    assert_eq!(active(&entered), ["working", "investigation", "gathering"]);
}

#[test]
fn every_example_is_admitted_by_try_new() {
    for (name, ir) in examples() {
        assert!(Machine::try_new(&ir).is_ok(), "{name}");
    }
}

#[test]
fn the_free_functions_pass_the_check_on_as_a_step_error() {
    let row = hostile_ir::hostile()
        .into_iter()
        .find(|row| row.tier == hostile_ir::Tier::Structural)
        .expect("a structural row");
    let (hostile, expected) = (row.chart, row.refusal);
    assert!(matches!(expected, IrError::ParentOrder { .. }));
    assert_eq!(initial(&hostile, &env()), Err(StepError::Ir(expected)));
}

/// The places of a JSON value to mutate, as JSON pointers: every string,
/// every number and every array that is not empty.
fn pointers(value: &serde_json::Value) -> Vec<String> {
    use serde_json::Value;
    let mut out = Vec::new();
    let mut stack = vec![(String::new(), value)];
    while let Some((at, node)) = stack.pop() {
        match node {
            Value::Object(map) => {
                for (key, child) in map {
                    let key = key.replace('~', "~0").replace('/', "~1");
                    stack.push((format!("{at}/{key}"), child));
                }
            }
            Value::Array(items) => {
                for (i, child) in items.iter().enumerate() {
                    stack.push((format!("{at}/{i}"), child));
                }
                if !items.is_empty() {
                    out.push(at);
                }
            }
            Value::String(_) | Value::Number(_) => out.push(at),
            Value::Bool(_) | Value::Null => {}
        }
    }
    out.sort();
    out
}

/// `value` with the node at `at` mutated by its kind: a string gets another
/// value, a number one more, an array loses its first element.
fn mutated_at(value: &serde_json::Value, at: &str) -> Option<serde_json::Value> {
    use serde_json::Value;
    let mut copy = value.clone();
    let node = copy.pointer_mut(at)?;
    let replacement = match &*node {
        Value::String(text) => Value::from(format!("{text}x")),
        Value::Number(n) => Value::from(n.as_u64()?.checked_add(1)?),
        Value::Array(items) if !items.is_empty() => Value::Array(items[1..].to_vec()),
        _ => return None,
    };
    *node = replacement;
    Some(copy)
}

#[test]
fn a_mutated_ir_is_refused_or_runs() {
    let (mut runs, mut refused, mut ran, mut skipped) = (0usize, 0usize, 0usize, 0usize);
    let mut longest = Duration::ZERO;
    for (name, ir) in examples() {
        let value = serde_json::to_value(&ir).expect("a chart writes as JSON");
        let events: Vec<Event> = ir
            .events
            .iter()
            .cycle()
            .take(50)
            .map(|e| Event::new(e.as_str()))
            .collect();
        for at in pointers(&value) {
            let Some(chart) = mutated_at(&value, &at)
                .and_then(|v| serde_json::from_value::<ResolvedChart>(v).ok())
            else {
                skipped += 1;
                continue;
            };
            runs += 1;
            let events = events.clone();
            let (admitted, took) = within_a_minute(&format!("{name} at {at}"), move || {
                let Ok(machine) = Machine::try_new(&chart) else {
                    return false;
                };
                let env = env();
                if let Ok(start) = machine.initial(&env) {
                    let mut cfg = start.configuration;
                    for event in &events {
                        if let Ok(next) = machine.step(&cfg, event, &env) {
                            cfg = next.configuration;
                        }
                    }
                }
                true
            });
            if admitted {
                ran += 1;
            } else {
                refused += 1;
            }
            longest = longest.max(took);
        }
    }
    println!(
        "runs {runs}, refused {refused}, ran {ran}, skipped {skipped}, longest run {longest:?}"
    );
    assert!(ran > 0 && refused > 0, "runs {runs}, refused {refused}");
}

// ── Owning and borrowing machines ────────────────────────────────────────────

fn assert_send_sync<T: Send + Sync>() {}

/// Machines kept beside one another, each owning a share of its chart.
struct Registry {
    machines: HashMap<Fingerprint, Machine<Arc<ResolvedChart>>>,
}

#[test]
fn a_registry_of_owning_machines_steps_a_chart() {
    assert_send_sync::<Registry>();
    let ir = Arc::new(example("document_lifecycle"));
    let mut registry = Registry {
        machines: HashMap::new(),
    };
    let owned = Machine::try_new(Arc::clone(&ir)).expect("the chart passes the check");
    registry.machines.insert(ir.fingerprint(), owned);
    let machine = &registry.machines[&ir.fingerprint()];
    let env = env();
    let cfg = machine.initial(&env).expect("initial").configuration;
    let next = machine
        .step(&cfg, &Event::new("submit"), &env)
        .expect("step");
    assert_eq!(active(&next.configuration), ["submitted"]);
}

#[test]
fn owning_and_borrowing_machines_agree() {
    for (name, ir) in examples() {
        let borrowing = machine(&ir);
        let owning = Machine::try_new(Arc::new(ir.clone())).expect("the chart passes the check");
        let env = env();
        let (mut a, mut b) = (borrowing.initial(&env), owning.initial(&env));
        assert_eq!(a, b, "{name}");
        for event in rounds(&ir) {
            let (Ok(at_a), Ok(at_b)) = (&a, &b) else {
                break;
            };
            let (next_a, next_b) = (
                borrowing.step(&at_a.configuration, &event, &env),
                owning.step(&at_b.configuration, &event, &env),
            );
            assert_eq!(next_a, next_b, "{name} on {}", event.name);
            if next_a.is_ok() {
                (a, b) = (next_a, next_b);
            }
        }
    }
}

#[test]
fn a_machine_prints_its_chart() {
    let ir = example("history_modes");
    let printed = format!("{:?}", machine(&ir));
    assert!(printed.contains("case-handling"), "{printed}");
}

// ── Quorums ──────────────────────────────────────────────────────────────────

/// Records every quorum it is asked, and meets each.
#[derive(Default)]
struct Quorums {
    asked: Mutex<Vec<(TransitionId, u32, Option<u32>)>>,
}

impl GuardEvaluator for Quorums {
    fn holds(
        &self,
        _guard: GuardId,
        _text: &str,
        _ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(true)
    }

    fn quorum_met(
        &self,
        transition: TransitionId,
        required: u32,
        ctx: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        assert_eq!(ctx.transition, transition);
        self.asked
            .lock()
            .expect("lock")
            .push((transition, required, ctx.quorum));
        Ok(true)
    }
}

#[test]
fn one_guard_text_on_two_rows_is_asked_with_each_rows_quorum() {
    let ir = lower_ext(
        r#"<state id="a"><transition event="go" target="b" cond="signed" gnomes:quorum="2"/></state>
           <state id="b"><transition event="go" target="c" cond="signed" gnomes:quorum="3"/></state>
           <state id="c"/>"#,
        "a",
    );
    assert_eq!(ir.guards.len(), 1, "one text, one guard id");
    let quorums = Quorums::default();
    let env = Env::new(&quorums);
    let machine = machine(&ir);
    let in_a = machine.initial(&env).expect("initial").configuration;
    let in_b = machine
        .step(&in_a, &Event::new("go"), &env)
        .expect("step")
        .configuration;
    machine.step(&in_b, &Event::new("go"), &env).expect("step");
    let (first, second) = (TransitionId::new(0), TransitionId::new(1));
    assert_eq!(
        quorums.asked.into_inner().expect("lock"),
        [(first, 2, Some(2)), (second, 3, Some(3))]
    );
}

#[test]
fn a_quorum_without_a_guard_blocks_when_not_met() {
    let ir = lower_ext(
        r#"<state id="a"><transition event="approve" target="b" gnomes:quorum="2"/></state>
           <state id="b"/>"#,
        "a",
    );
    assert_eq!(ir.transitions[0].guard_id, None);
    let machine = machine(&ir);
    let approve = Event::new("approve");

    let unmet = guards_by_text(|_| true, |_| false);
    let env = Env::new(&unmet);
    let cfg = machine.initial(&env).expect("initial").configuration;
    let stayed = machine.step(&cfg, &approve, &env).expect("step");
    assert_eq!(active(&stayed.configuration), ["a"]);
    assert_eq!(
        machine.diagnose(&cfg, &approve, &env),
        Ok(Diagnosis::new(
            false,
            vec![Blocked::Quorum {
                transition: TransitionId::new(0),
                required: 2,
            }]
        ))
    );

    let met = guards_by_text(|_| true, |_| true);
    let env = Env::new(&met);
    let moved = machine.step(&cfg, &approve, &env).expect("step");
    assert_eq!(active(&moved.configuration), ["b"]);
}

// ── The guard contract ───────────────────────────────────────────────────────

#[test]
fn a_guard_inherited_by_three_regions_is_asked_once() {
    let ir = lower(
        r#"<parallel id="p">
             <transition event="go" target="out" cond="ready"/>
             <state id="r1"/><state id="r2"/><state id="r3"/>
           </parallel>
           <state id="out"/>"#,
        "p",
    );
    let asked = AtomicUsize::new(0);
    let guards = guards_by_text(
        |_| {
            asked.fetch_add(1, Ordering::SeqCst);
            true
        },
        |_| true,
    );
    let env = Env::new(&guards);
    let machine = machine(&ir);
    let cfg = machine.initial(&env).expect("initial").configuration;
    assert_eq!(asked.load(Ordering::SeqCst), 0);
    let next = machine.step(&cfg, &Event::new("go"), &env).expect("step");
    assert_eq!(active(&next.configuration), ["out"]);
    assert_eq!(asked.load(Ordering::SeqCst), 1);
}

#[test]
fn two_rows_with_one_guard_text_are_asked_once_each() {
    let ir = lower(
        r#"<state id="a">
             <transition event="go" target="b" cond="ready"/>
             <transition event="go" target="c" cond="ready"/>
           </state>
           <state id="b"/><state id="c"/>"#,
        "a",
    );
    assert_eq!(ir.guards.len(), 1);
    let (first, second) = (TransitionId::new(0), TransitionId::new(1));
    let asked = Mutex::new(Vec::new());
    let guards = guard_fn(
        |guard, _, ctx| {
            asked.lock().expect("lock").push((guard, ctx.transition));
            Ok(ctx.transition == second)
        },
        |_, _, _| Ok(true),
    );
    let env = Env::new(&guards);
    let next = step(&ir, &start(&ir), &Event::new("go"), &env).expect("step");
    assert_eq!(active(&next.configuration), ["c"]);
    let ready = GuardId::new(0);
    assert_eq!(
        asked.into_inner().expect("lock"),
        [(ready, first), (ready, second)]
    );
}

#[test]
fn diagnose_reports_fires_and_its_blocked_rows_in_the_order_tried() {
    let ir = lower(
        r#"<parallel id="p">
             <transition event="go" target="out" cond="never"/>
             <state id="r1" initial="a1">
               <state id="a1">
                 <transition event="go" target="b1" cond="not_a"/>
                 <transition event="go" target="b1" cond="yes"/>
               </state>
               <state id="b1"/>
             </state>
             <state id="r2" initial="a2">
               <state id="a2"><transition event="go" target="b2" cond="not_b"/></state>
               <state id="b2"/>
             </state>
             <state id="r3" initial="a3"><state id="a3"/></state>
           </parallel>
           <state id="out"/>"#,
        "p",
    );
    let guards = guards_by_text(|text| text == "yes", |_| true);
    let env = Env::new(&guards);
    let machine = machine(&ir);
    let cfg = machine.initial(&env).expect("initial").configuration;
    let guard = |text: &str| ir.guard_id(text).expect("a guard of the chart");
    let row = |text: &str| {
        let id = guard(text);
        let at = ir
            .transitions
            .iter()
            .position(|t| t.guard_id == Some(id))
            .expect("a row with the guard");
        TransitionId::new(u32::try_from(at).expect("a position"))
    };
    // a1 tries its own two rows and stops at the one that holds; a2 tries
    // its own row, then the parallel state's; a3 inherits only that row,
    // already asked in this selection.
    let expected = vec![
        Blocked::Guard {
            transition: row("not_a"),
            guard: guard("not_a"),
        },
        Blocked::Guard {
            transition: row("not_b"),
            guard: guard("not_b"),
        },
        Blocked::Guard {
            transition: row("never"),
            guard: guard("never"),
        },
    ];
    assert_eq!(
        machine.diagnose(&cfg, &Event::new("go"), &env),
        Ok(Diagnosis::new(true, expected))
    );
    let nothing = guards_by_text(|_| false, |_| true);
    let none_hold = machine
        .diagnose(&cfg, &Event::new("go"), &Env::new(&nothing))
        .expect("diagnose");
    assert!(!none_hold.fires);
    assert_eq!(none_hold.blocked.len(), 4, "{:?}", none_hold.blocked);
}

#[test]
fn a_closure_needs_no_parameter_types_through_guard_fn() {
    let ir = lower(
        r#"<state id="a"><transition event="go" target="b" cond="yes"/></state><state id="b"/>"#,
        "a",
    );
    let guards = guard_fn(|_, text, _| Ok(text == "yes"), |_, _, _| Ok(true));
    let env = Env::new(&guards);
    let next = step(&ir, &start(&ir), &Event::new("go"), &env).expect("step");
    assert_eq!(active(&next.configuration), ["b"]);
}

// ── The microstep bound ──────────────────────────────────────────────────────

/// A chain in which `go` takes `k` microsteps: the event's own, then `k - 1`
/// eventless ones, ending in `s{k}`.
fn chain_of_microsteps(k: usize) -> ResolvedChart {
    let mut body = String::from(r#"<state id="s0"><transition event="go" target="s1"/></state>"#);
    for i in 1..k {
        body.push_str(&format!(
            r#"<state id="s{i}"><transition target="s{}"/></state>"#,
            i + 1
        ));
    }
    body.push_str(&format!(r#"<state id="s{k}"/>"#));
    lower(&body, "s0")
}

#[test]
fn a_step_of_k_microsteps_passes_with_bound_k_and_fails_with_k_minus_one() {
    for k in [1, 2, 5] {
        let ir = chain_of_microsteps(k);
        let cfg = start(&ir);
        let at_bound = env().with_limits(Limits::default().with_max_microsteps(k));
        let next = step(&ir, &cfg, &Event::new("go"), &at_bound).expect("k microsteps pass");
        assert_eq!(active(&next.configuration), [format!("s{k}")], "k = {k}");
        let below = env().with_limits(Limits::default().with_max_microsteps(k - 1));
        let err = step(&ir, &cfg, &Event::new("go"), &below).expect_err("k - 1 refuses");
        assert!(
            matches!(err, StepError::Livelock { bound, .. } if bound == k - 1),
            "k = {k}: {err:?}"
        );
    }
}

#[test]
fn bound_one_takes_one_microstep_and_an_ignored_event() {
    let ir = chain_of_microsteps(1);
    let env = env().with_limits(Limits::default().with_max_microsteps(1));
    let cfg = initial(&ir, &env).expect("initial").configuration;
    let ignored = step(&ir, &cfg, &Event::new("unrelated"), &env).expect("nothing to take");
    assert_eq!(ignored.configuration, cfg);
    let taken = step(&ir, &cfg, &Event::new("go"), &env).expect("one microstep");
    assert_eq!(active(&taken.configuration), ["s1"]);
}

// ── The bounds on actions and internal events ────────────────────────────────

#[test]
fn a_raise_storm_stops_at_the_action_bound() {
    let raises = r#"<raise event="e"/>"#.repeat(1_000);
    let ir = lower(
        &format!(r#"<state id="a"><onentry>{raises}</onentry><transition target="a"/></state>"#),
        "a",
    );
    let env = env().with_limits(Limits::default().with_max_actions(10_000));
    // Each pass of the eventless self-loop enters `a` again, with its 1,000
    // entry actions, so the ten-thousandth action reference is the last one
    // the bound admits.
    assert_eq!(
        initial(&ir, &env),
        Err(StepError::TooManyActions { bound: 10_000 })
    );
}

#[test]
fn a_queue_past_its_bound_is_refused() {
    let raises = r#"<raise event="e"/>"#.repeat(4);
    let ir = lower(
        &format!(
            r#"<state id="a"><transition event="go" target="b"/></state>
               <state id="b"><onentry>{raises}</onentry></state>"#
        ),
        "a",
    );
    let cfg = start(&ir);
    let tight = env().with_limits(Limits::default().with_max_queued_events(3));
    assert_eq!(
        step(&ir, &cfg, &Event::new("go"), &tight),
        Err(StepError::TooManyQueuedEvents { bound: 3 })
    );
    let enough = env().with_limits(Limits::default().with_max_queued_events(4));
    let next = step(&ir, &cfg, &Event::new("go"), &enough).expect("four fit");
    assert_eq!(active(&next.configuration), ["b"]);
}

// ── What a step did ──────────────────────────────────────────────────────────

#[test]
fn an_ignored_event_and_a_targetless_transition_are_told_apart() {
    let ir = lower(r#"<state id="a"><transition event="noop"/></state>"#, "a");
    let cfg = start(&ir);
    let ignored = send(&ir, &cfg, "unrelated");
    let targetless = send(&ir, &cfg, "noop");
    assert_eq!(ignored.configuration, targetless.configuration);
    assert_eq!(ignored.actions, targetless.actions);
    assert_eq!(ignored.outcome, Outcome::NoTransition);
    assert!(!ignored.fired() && ignored.microsteps.is_empty());
    assert_eq!(targetless.outcome, Outcome::Taken);
    assert!(targetless.fired());
    assert_eq!(targetless.microsteps[0].transitions, [TransitionId::new(0)]);
}

/// A state with a delayed transition and an external self-transition.
const TIMED: &str = r#"<state id="a">
     <transition event="timeout" target="b" delay="PT1M"/>
     <transition event="again" target="a"/>
     <transition event="go" target="b"/>
   </state>
   <state id="b">
     <transition event="timeout" target="c" delay="PT5M"/>
     <transition target="c"/>
   </state>
   <state id="c"/>"#;

#[test]
fn a_self_transition_cancels_and_restarts_its_timer() {
    let ir = lower(TIMED, "a");
    let a = ir.state_id("a").expect("a");
    let result = send(&ir, &start(&ir), "again");
    assert!(result.microsteps[0].exited.contains(&a));
    assert!(result.microsteps[0].entered.contains(&a));
    assert_eq!(
        result.timers(&ir),
        [
            TimerRequest::Cancel { state: a },
            TimerRequest::Start {
                state: a,
                transition: TransitionId::new(0),
                delay: ir.transitions[0].delay.expect("a delay"),
            },
        ]
    );
}

#[test]
fn first_entry_starts_one_timer() {
    let ir = lower(TIMED, "a");
    let a = ir.state_id("a").expect("a");
    let first = initial(&ir, &env()).expect("initial");
    assert_eq!(first.outcome, Outcome::Taken);
    assert_eq!(
        first.timers(&ir),
        [TimerRequest::Start {
            state: a,
            transition: TransitionId::new(0),
            delay: ir.transitions[0].delay.expect("a delay"),
        }]
    );
}

#[test]
fn a_state_entered_and_left_in_one_step_gets_no_timer() {
    let ir = lower(TIMED, "a");
    let (a, b) = (ir.state_id("a").expect("a"), ir.state_id("b").expect("b"));
    let result = send(&ir, &start(&ir), "go");
    assert_eq!(active(&result.configuration), ["c"]);
    assert!(result.microsteps.iter().any(|m| m.entered.contains(&b)));
    assert!(result.microsteps.iter().any(|m| m.exited.contains(&b)));
    // `a` leaves with its timer running; `b` came and went within the step.
    assert_eq!(result.timers(&ir), [TimerRequest::Cancel { state: a }]);
}

#[test]
fn traces_match_the_actions_on_every_example() {
    for (name, ir) in examples() {
        let machine = machine(&ir);
        let env = env();
        let mut results = vec![machine.initial(&env).expect("initial")];
        for event in rounds(&ir) {
            let last = &results[results.len() - 1].configuration;
            if let Ok(next) = machine.step(last, &event, &env) {
                results.push(next);
            }
        }
        for result in &results {
            let ran = |phase: Phase| -> Vec<(String, scxml::ActionId)> {
                result
                    .actions
                    .iter()
                    .filter(|a| a.phase == phase)
                    .map(|a| (a.state.to_string(), a.id))
                    .collect()
            };
            let traced = |states: &dyn Fn(&scxml::interpret::Microstep) -> Vec<StateId>,
                          ids: &dyn Fn(&scxml::ResolvedState) -> Vec<scxml::ActionId>|
             -> Vec<(String, scxml::ActionId)> {
                result
                    .microsteps
                    .iter()
                    .flat_map(states)
                    .flat_map(|s| {
                        let state = &ir.states[s.index()];
                        ids(state)
                            .into_iter()
                            .map(|id| (state.id.to_string(), id))
                            .collect::<Vec<_>>()
                    })
                    .collect()
            };
            assert_eq!(
                ran(Phase::Exit),
                traced(&|m| m.exited.clone(), &|s| s.on_exit_ids.clone()),
                "{name}"
            );
            assert_eq!(
                ran(Phase::Entry),
                traced(&|m| m.entered.clone(), &|s| s.on_entry_ids.clone()),
                "{name}"
            );
        }
    }
}

// ── Halting ──────────────────────────────────────────────────────────────────

#[test]
fn reaching_a_final_state_runs_its_exit_last_and_names_it() {
    let ir = lower(
        r#"<state id="a">
             <onexit><log label="a out"/></onexit>
             <transition event="go" target="end"><log label="go"/></transition>
           </state>
           <final id="end">
             <onentry><log label="end in"/></onentry>
             <onexit><log label="end out"/></onexit>
           </final>"#,
        "a",
    );
    let result = send(&ir, &start(&ir), "go");
    assert_eq!(active(&result.configuration), ["end"]);
    assert_eq!(result.halted, ir.state_id("end"));
    let order: Vec<(Phase, &str)> = result
        .actions
        .iter()
        .map(|a| (a.phase, a.state.as_str()))
        .collect();
    assert_eq!(
        order,
        [
            (Phase::Exit, "a"),
            (Phase::Transition, "a"),
            (Phase::Entry, "end"),
            (Phase::Exit, "end"),
        ]
    );
    let end = &ir.states[ir.state_id("end").expect("end").index()];
    assert_eq!(result.actions[3].id, end.on_exit_ids[0]);
}

#[test]
fn a_chart_that_starts_final_is_halted() {
    let ir = lower(
        r#"<final id="f">
             <onentry><log label="in"/></onentry>
             <onexit><log label="out"/></onexit>
           </final>"#,
        "f",
    );
    let first = initial(&ir, &env()).expect("initial");
    assert_eq!(first.halted, ir.state_id("f"));
    assert!(first.configuration.is_halted(&machine(&ir)));
    let phases: Vec<Phase> = first.actions.iter().map(|a| a.phase).collect();
    assert_eq!(phases, [Phase::Entry, Phase::Exit]);
}

// ── The transitions available, and firing one ────────────────────────────────

/// The id of the first transition with a descriptor named `event`.
fn transition_on(ir: &ResolvedChart, event: &str) -> TransitionId {
    TransitionId::new(u32::try_from(row_on(ir, event)).expect("a position"))
}

#[test]
fn available_lists_every_row_of_every_active_leaf_in_priority_order() {
    let ir = example("parallel_checks");
    let machine = machine(&ir);
    let guards = guards_by_text(|text| text != "ops.all_clear", |_| true);
    let env = Env::new(&guards);
    let cfg = machine.initial(&env).expect("initial").configuration;
    let listed = machine.available(&cfg, &env).expect("available");
    let row = |event: &str| transition_on(&ir, event);
    let id = |name: &str| ir.state_id(name).expect("a state of the example");
    let withheld = Verdict::Blocked(Blocked::Guard {
        transition: row("checks_complete"),
        guard: ir.guard_id("ops.all_clear").expect("the guard"),
    });
    let (sanctions, fraud, screening) = (
        id("sanctions_pending"),
        id("fraud_pending"),
        id("screening"),
    );
    let expected = vec![
        (row("sanctions_clear"), sanctions, sanctions, Verdict::Holds),
        (row("sanctions_hit"), sanctions, sanctions, Verdict::Holds),
        (row("checks_complete"), sanctions, screening, withheld),
        (row("check_failed"), sanctions, screening, Verdict::Holds),
        (row("timeout"), sanctions, screening, Verdict::Holds),
        (row("risk_low"), fraud, fraud, Verdict::Holds),
        (row("risk_high"), fraud, fraud, Verdict::Holds),
        (row("checks_complete"), fraud, screening, withheld),
        (row("check_failed"), fraud, screening, Verdict::Holds),
        (row("timeout"), fraud, screening, Verdict::Holds),
    ];
    let got: Vec<_> = listed
        .iter()
        .map(|a| {
            let c = a.candidate;
            (c.transition, c.state, c.source, a.verdict)
        })
        .collect();
    assert_eq!(got, expected);
    for a in &listed {
        let t = &ir.transitions[a.candidate.transition.index()];
        assert_eq!(a.descriptors, t.descriptors.as_slice());
        assert_eq!(a.targets, t.targets.as_slice());
        assert_eq!((a.guard, a.quorum), (t.guard_id, t.quorum));
    }
    let clear = listed
        .iter()
        .find(|a| a.candidate.transition == row("sanctions_clear"))
        .expect("listed");
    assert_eq!(clear.entry_leaves, [id("sanctions_passed")]);

    // A row whose events an earlier holding row of the state takes is
    // shadowed there.
    let ir = lower(
        r#"<state id="a">
             <transition event="go" target="b"/>
             <transition event="go.on" target="c"/>
             <transition event="stop" target="c"/>
           </state>
           <state id="b"/><state id="c"/>"#,
        "a",
    );
    let machine = self::machine(&ir);
    let verdicts: Vec<Verdict> = machine
        .available(&start(&ir), &env)
        .expect("available")
        .iter()
        .map(|a| a.verdict)
        .collect();
    assert_eq!(
        verdicts,
        [Verdict::Holds, Verdict::Shadowed, Verdict::Holds]
    );
}

#[test]
fn candidates_lists_the_same_rows_without_asking() {
    let ir = example("parallel_checks");
    let machine = machine(&ir);
    let asked = AtomicUsize::new(0);
    let counting = guards_by_text(
        |_| {
            asked.fetch_add(1, Ordering::SeqCst);
            true
        },
        |_| {
            asked.fetch_add(1, Ordering::SeqCst);
            true
        },
    );
    let env = Env::new(&counting);
    let cfg = machine.initial(&env).expect("initial").configuration;
    let before = asked.load(Ordering::SeqCst);
    let candidates = machine.candidates(&cfg).expect("candidates");
    assert_eq!(asked.load(Ordering::SeqCst), before, "no guard is asked");
    let available: Vec<_> = machine
        .available(&cfg, &env)
        .expect("available")
        .iter()
        .map(|a| a.candidate)
        .collect();
    assert_eq!(candidates, available);
}

#[test]
fn firing_an_enabled_row_equals_stepping_its_event() {
    let ir = example("parallel_checks");
    let machine = machine(&ir);
    let env = env();
    let cfg = machine.initial(&env).expect("initial").configuration;
    let mut compared = 0;
    for a in machine.available(&cfg, &env).expect("available") {
        let transition = a.candidate.transition;
        let Some(event) = a.descriptors.first().and_then(|d| d.name()) else {
            continue;
        };
        let stepped = machine.step(&cfg, &Event::new(event), &env).expect("step");
        if stepped.microsteps.first().map(|m| m.transitions.as_slice()) != Some(&[transition]) {
            continue;
        }
        let fired = machine.fire(&cfg, transition, &env).expect("fire");
        assert_eq!(fired.configuration, stepped.configuration, "{event}");
        assert_eq!(fired.actions, stepped.actions, "{event}");
        assert_eq!(
            (fired.outcome, fired.halted),
            (stepped.outcome, stepped.halted),
            "{event}"
        );
        let shape = |r: &StepResult| -> Vec<_> {
            r.microsteps
                .iter()
                .map(|m| (m.transitions.clone(), m.exited.clone(), m.entered.clone()))
                .collect()
        };
        assert_eq!(shape(&fired), shape(&stepped), "{event}");
        compared += 1;
    }
    assert!(compared >= 6, "{compared} rows compared");
}

#[test]
fn fire_refuses_by_name() {
    let ir = example("parallel_checks");
    let machine = machine(&ir);
    let guards = guards_by_text(|text| text != "ops.all_clear", |_| true);
    let env = Env::new(&guards);
    let cfg = machine.initial(&env).expect("initial").configuration;
    let inactive = transition_on(&ir, "false_positive");
    assert_eq!(
        machine.fire(&cfg, inactive, &env),
        Err(StepError::NotActive {
            transition: inactive,
            state: "sanctions_escalated".into(),
        })
    );
    let withheld = transition_on(&ir, "checks_complete");
    assert_eq!(
        machine.fire(&cfg, withheld, &env),
        Err(StepError::Blocked {
            transition: withheld
        })
    );
    let past = TransitionId::new(u32::try_from(ir.transitions.len()).expect("a position"));
    assert_eq!(
        machine.fire(&cfg, past, &env),
        Err(StepError::UnknownTransition { transition: past })
    );
}

// ── Running actions between microsteps ───────────────────────────────────────

/// An action that sets `x` to 1, then an eventless transition guarded on it.
const ASSIGNS: &str = r#"<datamodel><data id="x" expr="0"/></datamodel>
   <state id="a"><transition event="go" target="b"><assign location="x" expr="1"/></transition></state>
   <state id="b"><transition cond="x_is_1" target="c"/></state>
   <state id="c"/>"#;

#[test]
fn a_host_that_runs_actions_between_microsteps_sees_their_effect() {
    let ir = lower(ASSIGNS, "a");
    let machine = machine(&ir);
    let x = AtomicI64::new(0);
    let guards = guard_fn(
        |_, text, _| Ok(text == "x_is_1" && x.load(Ordering::SeqCst) == 1),
        |_, _, _| Ok(true),
    );
    let env = Env::new(&guards);
    let cfg = machine.initial(&env).expect("initial").configuration;
    let mut micro = machine.begin(&cfg, &Event::new("go"), &env).expect("begin");
    let last = loop {
        // The host runs the microstep's actions on its own store.
        for action in micro.actions() {
            if let Some(scxml::ActionKind::Assign { location, .. }) =
                ir.action(action.id).map(|a| &a.kind)
                && location == "x"
            {
                x.store(1, Ordering::SeqCst);
            }
        }
        let here = micro.configuration().clone();
        match machine.resume(micro, &[], &env).expect("resume") {
            Some(next) => micro = next,
            None => break here,
        }
    };
    assert_eq!(active(&last), ["c"]);
}

#[test]
fn step_does_not_see_an_action_of_its_own_macrostep() {
    let ir = lower(ASSIGNS, "a");
    let x = AtomicI64::new(0);
    let guards = guard_fn(
        |_, text, _| Ok(text == "x_is_1" && x.load(Ordering::SeqCst) == 1),
        |_, _, _| Ok(true),
    );
    let env = Env::new(&guards);
    let cfg = initial(&ir, &env).expect("initial").configuration;
    // The step hands the assignment back only when the macrostep is over,
    // so the guard of the eventless transition reads the old value.
    let result = step(&ir, &cfg, &Event::new("go"), &env).expect("step");
    assert_eq!(active(&result.configuration), ["b"]);
}

/// The macrostep of `event` as the loop of `begin` and `resume`, with no
/// event raised by the caller.
fn begin_resume_loop(
    machine: &Machine<&ResolvedChart>,
    cfg: &Configuration,
    event: &Event,
    env: &Env<'_>,
) -> Result<StepResult, StepError> {
    let first = machine.begin(cfg, event, env)?;
    let (outcome, blocked) = (first.outcome(), first.blocked().to_vec());
    let mut actions = first.actions().to_vec();
    let mut microsteps: Vec<scxml::interpret::Microstep> =
        first.microstep().into_iter().cloned().collect();
    let mut configuration = first.configuration().clone();
    let mut micro = first;
    while let Some(next) = machine.resume(micro, &[], env)? {
        actions.extend_from_slice(next.actions());
        microsteps.extend(next.microstep().cloned());
        configuration = next.configuration().clone();
        micro = next;
    }
    Ok(StepResult {
        halted: None,
        configuration,
        actions,
        outcome,
        blocked,
        microsteps,
    })
}

/// Every example, resolved once.
static EXAMPLES: LazyLock<Vec<(String, ResolvedChart)>> = LazyLock::new(examples);

proptest::proptest! {
    #![proptest_config(proptest::prelude::ProptestConfig::with_cases(64))]

    #[test]
    fn step_equals_the_begin_resume_loop(
        which in 0usize..64,
        picks in proptest::collection::vec(0usize..64, 0..24),
    ) {
        let (name, ir) = &EXAMPLES[which % EXAMPLES.len()];
        let machine = machine(ir);
        let env = env();
        let mut cfg = machine.initial(&env).expect("initial").configuration;
        for pick in picks {
            if ir.events.is_empty() {
                break;
            }
            let event = Event::new(ir.events[pick % ir.events.len()].as_str());
            let stepped = machine.step(&cfg, &event, &env);
            let looped = begin_resume_loop(&machine, &cfg, &event, &env);
            match (stepped, looped) {
                (Ok(stepped), Ok(looped)) => {
                    proptest::prop_assert_eq!(&stepped.configuration, &looped.configuration, "{}", name);
                    proptest::prop_assert_eq!(&stepped.actions, &looped.actions, "{}", name);
                    proptest::prop_assert_eq!(stepped.outcome, looped.outcome, "{}", name);
                    proptest::prop_assert_eq!(&stepped.blocked, &looped.blocked, "{}", name);
                    proptest::prop_assert_eq!(&stepped.microsteps, &looped.microsteps, "{}", name);
                    cfg = stepped.configuration;
                }
                (stepped, looped) => {
                    proptest::prop_assert_eq!(stepped.err(), looped.err(), "{}", name);
                }
            }
        }
    }
}

// ── The text of errors ───────────────────────────────────────────────────────

/// An id of 200 characters with a control character inside.
fn hostile_id() -> String {
    format!("{}\u{7}{}", "x".repeat(100), "y".repeat(99))
}

/// `text` shows input escaped and cut: no raw control character, the cut
/// marked, and far shorter than the input.
fn escaped_and_cut(text: &str) {
    assert!(!text.contains('\u{7}'), "{text}");
    assert!(text.contains("..."), "{text}");
    assert!(text.chars().count() < 200, "{text}");
}

#[test]
fn step_error_text_is_escaped_and_cut() {
    let mut ir = lower(
        r#"<state id="a"/><state id="b"><transition event="go" target="a"/></state>"#,
        "a",
    );
    let b = ir.state_id("b").expect("b").index();
    ir.states[b].id = hostile_id().into();
    let machine = machine(&ir);
    let cfg = machine.initial(&env()).expect("initial").configuration;
    let not_active = machine
        .fire(&cfg, TransitionId::new(0), &env())
        .expect_err("b is not active");
    assert!(matches!(not_active, StepError::NotActive { .. }));
    escaped_and_cut(&not_active.to_string());

    let mut ir = lower(LOOP, "a");
    ir.states[0].id = hostile_id().into();
    let livelock = initial(&ir, &env()).expect_err("must not settle");
    assert!(matches!(livelock, StepError::Livelock { .. }));
    escaped_and_cut(&livelock.to_string());
}

#[test]
fn guard_error_text_is_escaped_and_cut() {
    let error = GuardError::new(hostile_id());
    escaped_and_cut(&error.to_string());
    assert_eq!(error.message(), hostile_id());
    let in_a_step = StepError::Guard {
        transition: TransitionId::new(0),
        guard: Some(GuardId::new(0)),
        error,
    };
    escaped_and_cut(&in_a_step.to_string());
}

// ── Constructors, and sharing across threads ─────────────────────────────────

#[test]
fn interpreter_types_are_send_and_sync() {
    assert_send_sync::<Configuration>();
    assert_send_sync::<Machine<&'static ResolvedChart>>();
    assert_send_sync::<Machine<Arc<ResolvedChart>>>();
    assert_send_sync::<Env<'static>>();
    assert_send_sync::<StepResult>();
    assert_send_sync::<StepError>();
    assert_send_sync::<scxml::simulate::Simulator>();
}

#[test]
fn the_values_have_constructors() {
    let cfg = Configuration {
        active: vec!["a".into()],
        history: Default::default(),
    };
    let event = Event::new("go");
    let ctx = GuardContext::new(
        Some(&event),
        &cfg,
        TransitionId::new(1),
        StateId::new(2),
        Some(3),
    );
    assert_eq!(
        (ctx.transition, ctx.source, ctx.quorum),
        (TransitionId::new(1), StateId::new(2), Some(3))
    );
    let action = ActionRef::new(scxml::ActionId::new(4), Phase::Entry, "a");
    assert_eq!(action.state, "a");
    assert!(Diagnosis::new(true, Vec::new()).fires);
}
// ── Delayed transitions wait for their timer ─────────────────────────────────

/// A state that leaves for `expired` through an eventless delayed row, and
/// for `other` on `leave`.
const WAITING: &str = r#"<state id="w">
       <transition target="expired" delay="PT48H"/>
       <transition event="leave" target="other"/>
   </state>
   <state id="other"/>
   <final id="expired"/>"#;

#[test]
fn an_eventless_delayed_transition_waits_for_its_timer() {
    let ir = lower(WAITING, "w");
    let machine = machine(&ir);
    let env = env();
    let first = machine.initial(&env).expect("initial");
    assert_eq!(active(&first.configuration), ["w"]);
    let row = ir
        .state(ir.state_id("w").expect("w"))
        .expect("w")
        .transitions[0];
    let timers = first.timers(&ir);
    let [TimerRequest::Start { transition, .. }] = timers.as_slice() else {
        panic!("one start: {timers:?}");
    };
    assert_eq!(*transition, row);
    let fired = machine.fire(&first.configuration, row, &env).expect("fire");
    assert_eq!(active(&fired.configuration), ["expired"]);
    assert!(fired.halted.is_some());
}

#[test]
fn a_delayed_row_whose_state_has_left_is_refused_when_fired() {
    let ir = lower(WAITING, "w");
    let machine = machine(&ir);
    let env = env();
    let first = machine.initial(&env).expect("initial").configuration;
    let row = ir
        .state(ir.state_id("w").expect("w"))
        .expect("w")
        .transitions[0];
    let left = machine
        .step(&first, &Event::new("leave"), &env)
        .expect("leave")
        .configuration;
    assert_eq!(active(&left), ["other"]);
    assert_eq!(
        machine.fire(&left, row, &env),
        Err(StepError::NotActive {
            transition: row,
            state: "w".into(),
        })
    );
}

#[test]
fn a_delayed_row_whose_guard_is_false_is_blocked_when_fired() {
    let ir = lower(
        r#"<state id="w"><transition cond="late" target="expired" delay="PT1H"/></state>
           <final id="expired"/>"#,
        "w",
    );
    let machine = machine(&ir);
    let guards = guards_by_text(|text| text != "late", |_| true);
    let env = Env::new(&guards);
    let at = machine.initial(&env).expect("initial").configuration;
    assert_eq!(active(&at), ["w"]);
    let row = TransitionId::new(0);
    assert_eq!(
        machine.fire(&at, row, &env),
        Err(StepError::Blocked { transition: row })
    );
    assert_eq!(active(&at), ["w"]);
}

#[test]
fn a_delayed_row_with_an_event_is_taken_by_fire_and_by_its_event() {
    let ir = lower(
        r#"<state id="w"><transition event="a b" target="x" delay="PT1H"/></state>
           <state id="x"/>"#,
        "w",
    );
    let machine = machine(&ir);
    let env = env();
    let at = machine.initial(&env).expect("initial").configuration;
    assert_eq!(active(&at), ["w"]);
    let fired = machine.fire(&at, TransitionId::new(0), &env).expect("fire");
    assert_eq!(active(&fired.configuration), ["x"]);
    for event in ["a", "b"] {
        let stepped = machine.step(&at, &Event::new(event), &env).expect("step");
        assert_eq!(active(&stepped.configuration), ["x"], "{event}");
    }
}

#[test]
fn an_eventless_delayed_row_shadows_no_row() {
    let ir = lower(
        r#"<state id="w">
               <transition target="x" delay="PT1H"/>
               <transition cond="ready" target="y"/>
           </state>
           <state id="x"/>
           <state id="y"/>"#,
        "w",
    );
    let machine = machine(&ir);
    let at = Configuration {
        active: vec!["w".into()],
        history: Default::default(),
    };
    let verdicts: Vec<Verdict> = machine
        .available(&at, &env())
        .expect("available")
        .into_iter()
        .map(|row| row.verdict)
        .collect();
    assert_eq!(verdicts, [Verdict::Holds, Verdict::Holds]);
}

#[cfg(feature = "xstate")]
#[test]
fn an_xstate_machine_with_two_delays_yields_two_timers_and_fires_each_by_id() {
    let chart = scxml::parse_xstate(
        r#"{"id":"m","initial":"a","states":{"a":{"after":{"1500":"x","5000":"y"}},
            "x":{"type":"final"},"y":{"type":"final"}}}"#,
    )
    .expect("the machine imports");
    assert!(scxml::validate(&chart).is_ok(), "the machine validates");
    let ir = resolve(&chart).expect("the machine resolves");
    let machine = machine(&ir);
    let env = env();
    let first = machine.initial(&env).expect("initial");
    assert_eq!(active(&first.configuration), ["a"]);
    let starts: Vec<(TransitionId, Duration)> = first
        .timers(&ir)
        .into_iter()
        .map(|request| match request {
            TimerRequest::Start {
                transition, delay, ..
            } => (transition, delay.fixed().expect("a fixed delay")),
            TimerRequest::Cancel { .. } => panic!("no cancel on the first entry"),
        })
        .collect();
    let delays: Vec<Duration> = starts.iter().map(|&(_, d)| d).collect();
    assert_eq!(
        delays,
        [Duration::from_millis(1_500), Duration::from_millis(5_000)]
    );
    for ((transition, _), target) in starts.into_iter().zip(["x", "y"]) {
        let fired = machine
            .fire(&first.configuration, transition, &env)
            .expect("fire");
        assert_eq!(active(&fired.configuration), [target]);
    }
}

// ── Content the caller runs ──────────────────────────────────────────────────

/// `idle` moves to `s` on `start`; `s` raises `go` inside `onentry`, through
/// `body`, and moves to `t` on `go`.
fn raising(body: &str) -> ResolvedChart {
    lower(
        &format!(
            r#"<state id="idle"><transition event="start" target="s"/></state>
               <state id="s"><onentry>{body}</onentry><transition event="go" target="t"/></state>
               <state id="t"/>"#
        ),
        "idle",
    )
}

/// The first entry action of the state `id`.
fn first_entry_action(ir: &ResolvedChart, id: &str) -> scxml::ActionId {
    ir.state(ir.state_id(id).expect("a state"))
        .expect("a state")
        .on_entry_ids[0]
}

const RAISE_IN_IF: &str = r#"<if cond="c"><raise event="go"/></if>"#;

#[test]
fn a_raise_inside_an_if_is_refused_by_step_naming_its_action() {
    let ir = raising(RAISE_IN_IF);
    let machine = machine(&ir);
    let idle = machine.initial(&env()).expect("initial").configuration;
    let answer = machine.step(&idle, &Event::new("start"), &env());
    assert_eq!(
        answer,
        Err(StepError::NeedsContent {
            action: first_entry_action(&ir, "s"),
        })
    );
    assert!(machine.needs_content(first_entry_action(&ir, "s")));
}

#[test]
fn a_raise_two_levels_deep_is_marked() {
    let ir =
        raising(r#"<if cond="c"><foreach array="xs" item="x"><raise event="go"/></foreach></if>"#);
    let machine = machine(&ir);
    let idle = machine.initial(&env()).expect("initial").configuration;
    assert_eq!(
        machine.step(&idle, &Event::new("start"), &env()),
        Err(StepError::NeedsContent {
            action: first_entry_action(&ir, "s"),
        })
    );
}

#[test]
fn a_raise_inside_a_transitions_foreach_is_refused_by_fire() {
    let ir = lower(
        r#"<state id="idle">
               <transition event="start" target="s">
                   <foreach array="xs" item="x"><raise event="go"/></foreach>
               </transition>
           </state>
           <state id="s"><transition event="go" target="t"/></state>
           <state id="t"/>"#,
        "idle",
    );
    let machine = machine(&ir);
    let idle = machine.initial(&env()).expect("initial").configuration;
    let row = TransitionId::new(0);
    let action = ir.transition(row).expect("the row").action_ids[0];
    assert_eq!(
        machine.fire(&idle, row, &env()),
        Err(StepError::NeedsContent { action })
    );
}

#[test]
fn begin_and_resume_take_the_transition_of_a_raise_the_caller_reports() {
    let ir = raising(RAISE_IN_IF);
    let machine = machine(&ir);
    let env = env();
    let idle = machine.initial(&env).expect("initial").configuration;
    let marked = first_entry_action(&ir, "s");
    let at = |micro: &scxml::interpret::Micro| {
        micro
            .actions()
            .iter()
            .position(|a| a.id == marked)
            .expect("the microstep returns the marked action")
    };

    let micro = machine
        .begin(&idle, &Event::new("start"), &env)
        .expect("begin");
    assert_eq!(active(micro.configuration()), ["s"]);
    let raised = [Raised {
        after: at(&micro),
        event: Event::new("go"),
    }];
    let next = machine
        .resume(micro, &raised, &env)
        .expect("resume")
        .expect("the reported event is taken");
    assert_eq!(active(next.configuration()), ["t"]);
    assert!(machine.resume(next, &[], &env).expect("resume").is_none());

    let micro = machine
        .begin(&idle, &Event::new("start"), &env)
        .expect("begin");
    at(&micro);
    assert_eq!(active(micro.configuration()), ["s"]);
    assert!(machine.resume(micro, &[], &env).expect("resume").is_none());
}

#[test]
fn a_chart_whose_first_entry_raises_inside_an_if_starts_through_begin_initial() {
    let ir = lower(
        &format!(
            r#"<state id="s"><onentry>{RAISE_IN_IF}</onentry><transition event="go" target="t"/></state>
               <state id="t"/>"#
        ),
        "s",
    );
    let machine = machine(&ir);
    let env = env();
    let marked = first_entry_action(&ir, "s");
    assert_eq!(
        machine.initial(&env),
        Err(StepError::NeedsContent { action: marked })
    );
    let first = machine.begin_initial(&env).expect("begin_initial");
    assert_eq!(active(first.configuration()), ["s"]);
    let after = first
        .actions()
        .iter()
        .position(|a| a.id == marked)
        .expect("the first entry returns the marked action");
    let raised = [Raised {
        after,
        event: Event::new("go"),
    }];
    let next = machine
        .resume(first, &raised, &env)
        .expect("resume")
        .expect("the reported event is taken");
    assert_eq!(active(next.configuration()), ["t"]);
}

/// The names of the events the microsteps from `micro` on take, each action
/// at an index of `skipped` in the first microstep not run by the caller.
fn events_after_skipping(
    machine: &Machine<&ResolvedChart>,
    mut micro: scxml::interpret::Micro,
    skipped: &[usize],
) -> Vec<String> {
    for &index in skipped {
        micro.skip(index);
    }
    let mut events = Vec::new();
    while let Some(next) = machine.resume(micro, &[], &env()).expect("resume") {
        if let Some(event) = next.microstep().and_then(|m| m.event.as_ref()) {
            events.push(event.name.to_string());
        }
        micro = next;
    }
    events
}

#[test]
fn an_action_the_caller_skips_raises_no_event() {
    // Section 4.9: when an element of a block fails, the rest of the block is
    // not processed. The caller sees the failure, so it names the actions it
    // did not run, and the events they would have raised are not queued.
    let ir = lower(
        r##"<state id="idle"><transition event="start" target="s"/></state>
            <state id="s">
              <onentry>
                <assign location="nowhere" expr="1"/>
                <raise event="a"/>
                <send event="b" target="#_internal"/>
              </onentry>
              <transition event="*"/>
            </state>"##,
        "idle",
    );
    let machine = machine(&ir);
    let idle = start(&ir);
    let micro = machine
        .begin(&idle, &Event::new("start"), &env())
        .expect("begin");
    assert_eq!(micro.actions().len(), 3);
    let after = |skipped: &[usize]| events_after_skipping(&machine, micro.clone(), skipped);
    assert_eq!(after(&[]), ["a", "b"]);
    assert_eq!(after(&[0, 1, 2]), Vec::<String>::new());
    assert_eq!(after(&[2]), ["a"]);
    assert_eq!(after(&[1]), ["b"]);
    // An action that raises nothing, one named twice, and an index past the
    // list change nothing.
    assert_eq!(after(&[0]), ["a", "b"]);
    assert_eq!(after(&[1, 1]), ["b"]);
    assert_eq!(after(&[3]), ["a", "b"]);
}

#[test]
fn skipping_the_last_entry_action_keeps_the_done_event_that_follows_it() {
    let ir = lower(
        r#"<state id="idle"><transition event="start" target="p"/></state>
           <state id="p" initial="f">
             <final id="f"><onentry><raise event="a"/></onentry></final>
             <transition event="*"/>
           </state>"#,
        "idle",
    );
    let machine = machine(&ir);
    let idle = start(&ir);
    let micro = machine
        .begin(&idle, &Event::new("start"), &env())
        .expect("begin");
    let after = |skipped: &[usize]| events_after_skipping(&machine, micro.clone(), skipped);
    assert_eq!(after(&[]), ["a", "done.state.p"]);
    assert_eq!(after(&[0]), ["done.state.p"]);
    assert_eq!(after(&[0, 0]), ["done.state.p"]);
}

#[test]
fn an_event_raised_between_two_actions_is_queued_at_its_place() {
    // Appendix D, `enterStates`: the `<donedata>` of a final state is
    // evaluated after its `onentry`, before `done.state.<id>` is queued, so
    // its error comes first.
    let ir = lower(
        r#"<state id="idle"><transition event="start" target="p"/></state>
           <state id="p" initial="f">
             <final id="f"><onentry><raise event="a"/><raise event="b"/></onentry></final>
             <transition event="*"/>
           </state>"#,
        "idle",
    );
    let machine = machine(&ir);
    let idle = start(&ir);
    let after = |raised: &[(usize, &str)], ir: &ResolvedChart, at: &Configuration| {
        let machine = self::machine(ir);
        let mut micro = machine
            .begin(at, &Event::new("start"), &env())
            .expect("begin");
        for (index, name) in raised {
            micro.raise_before(*index, Event::new(*name));
        }
        events_after_skipping(&machine, micro, &[])
    };
    let taken = |raised: &[(usize, &str)]| after(raised, &ir, &idle);
    assert_eq!(machine.ir().actions.len(), 2);
    assert_eq!(taken(&[]), ["a", "b", "done.state.p"]);
    assert_eq!(taken(&[(0, "x")]), ["x", "a", "b", "done.state.p"]);
    assert_eq!(taken(&[(1, "x")]), ["a", "x", "b", "done.state.p"]);
    assert_eq!(taken(&[(2, "x")]), ["a", "b", "x", "done.state.p"]);
    assert_eq!(taken(&[(9, "x")]), ["a", "b", "x", "done.state.p"]);
    assert_eq!(
        taken(&[(2, "x"), (0, "y"), (2, "z")]),
        ["y", "a", "b", "x", "z", "done.state.p"]
    );
    // With no action in the microstep the event still comes first.
    let bare = lower(
        r#"<state id="idle"><transition event="start" target="q"/></state>
           <state id="q" initial="g">
             <final id="g"/>
             <transition event="*"/>
           </state>"#,
        "idle",
    );
    assert_eq!(
        after(&[(0, "x")], &bare, &start(&bare)),
        ["x", "done.state.q"]
    );
}

#[test]
fn an_internal_send_is_queued_like_a_raise() {
    let ir = raising(r##"<send event="go" target="#_internal"/>"##);
    let idle = start(&ir);
    let next = send(&ir, &idle, "start");
    assert_eq!(active(&next.configuration), ["t"]);
    assert_eq!(next.microsteps.len(), 2);
}

#[test]
fn a_delayed_or_external_send_is_not_queued() {
    for body in [
        r##"<send event="go" target="#_internal" delay="1s"/>"##,
        r##"<send event="go" target="#_parent"/>"##,
        r##"<send event="go" targetexpr="where"/>"##,
        r##"<send event="go" target="_internal"/>"##,
    ] {
        let ir = raising(body);
        let idle = start(&ir);
        let next = send(&ir, &idle, "start");
        assert_eq!(active(&next.configuration), ["s"], "{body}");
    }
}

#[test]
fn an_internal_send_inside_an_if_is_refused_by_step() {
    let ir = raising(r##"<if cond="c"><send event="go" target="#_internal"/></if>"##);
    let idle = start(&ir);
    assert_eq!(
        step(&ir, &idle, &Event::new("start"), &env()),
        Err(StepError::NeedsContent {
            action: first_entry_action(&ir, "s"),
        })
    );
}

#[test]
fn an_internal_send_whose_event_is_an_expression_is_refused_by_step() {
    let ir = raising(r##"<send eventexpr="next_event" target="#_internal"/>"##);
    let idle = start(&ir);
    assert_eq!(
        step(&ir, &idle, &Event::new("start"), &env()),
        Err(StepError::NeedsContent {
            action: first_entry_action(&ir, "s"),
        })
    );
}

/// A chart marks an action exactly when `validate::warnings` reports a raise
/// or an internal send below an `if` or a `foreach`, or the chart holds a
/// send to `#_internal` whose event is an expression or whose message is
/// content: two readings of one rule, held to each other.
#[test]
fn the_marking_agrees_with_the_nested_raise_warning() {
    use proptest::strategy::{Strategy, ValueTree};
    use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
    use scxml::model::{ActionKind, SendMessage, ValueOrExpr};

    fn caller_send(action: &scxml::model::Action) -> bool {
        matches!(
            &action.kind,
            ActionKind::Send {
                target: Some(ValueOrExpr::Value(target)),
                message,
                ..
            } if target == "#_internal"
                && !matches!(message, SendMessage::Event { event: ValueOrExpr::Value(_), .. })
        )
    }
    fn expected(chart: &scxml::Statechart) -> bool {
        let nested = scxml::validate::warnings(chart)
            .iter()
            .any(|w| matches!(w, scxml::Warning::NestedRaise { .. }));
        nested
            || chart.iter_all_states().any(|s| {
                s.on_entry
                    .iter()
                    .chain(&s.on_exit)
                    .chain(&s.initial_actions)
                    .chain(s.transitions.iter().flat_map(|t| &t.actions))
                    .chain(s.invokes.iter().flat_map(|i| &i.finalize))
                    .any(caller_send)
            })
    }
    fn marks(chart: &scxml::Statechart) -> Option<bool> {
        let ir = resolve(chart).ok()?;
        let machine = Machine::try_new(&ir).ok()?;
        let n = u32::try_from(ir.actions.len()).expect("a position");
        Some((0..n).any(|i| machine.needs_content(scxml::ActionId::new(i))))
    }

    let mut charts: Vec<(String, scxml::Statechart)> = Vec::new();
    let dir = format!("{}/examples", env!("CARGO_MANIFEST_DIR"));
    let mut paths: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .expect("examples folder readable")
        .map(|entry| entry.expect("examples entry").path())
        .filter(|path| path.extension().is_some_and(|e| e == "scxml"))
        .collect();
    paths.sort();
    for path in paths {
        let text = std::fs::read_to_string(&path).expect("example readable");
        charts.push((
            path.display().to_string(),
            parse_xml(&text).expect("example parses"),
        ));
    }
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let strategy = chart_gen::arb_chart();
    for case in 0..500 {
        let chart = strategy
            .new_tree(&mut runner)
            .expect("the generator draws a chart")
            .current();
        charts.push((format!("generated chart {case}"), chart));
    }
    let mut checked = 0;
    let mut marked = 0;
    for (name, chart) in &charts {
        let Some(found) = marks(chart) else {
            continue;
        };
        assert_eq!(found, expected(chart), "{name}");
        checked += 1;
        marked += usize::from(found);
    }
    eprintln!("{marked} of {checked} charts mark an action");
    assert!(checked >= 400, "{checked} charts checked");
    assert!(marked >= 20, "{marked} of {checked} charts mark an action");
}

// ── Where the content of a history default runs ──────────────────────────────

/// The labels of a step's `<log>` actions, and `raise` with the event for a
/// `<raise>`, in order.
fn labels(ir: &ResolvedChart, actions: &[ActionRef]) -> Vec<String> {
    actions
        .iter()
        .map(|a| match ir.action(a.id).map(|x| &x.kind) {
            Some(scxml::ActionKind::Log { label, .. }) => {
                label.clone().unwrap_or_default().to_string()
            }
            Some(scxml::ActionKind::Raise { event }) => format!("raise {event}"),
            other => format!("{other:?}"),
        })
        .collect()
}

/// `out` enters `p`'s history `h` on `go`; with nothing recorded, `h` takes
/// its default to `c`, whose content logs `h`. `p` logs `p` on entry, `c`
/// logs `c`, and `leave` takes `p` back to `out`.
const HISTORY_CONTENT: &str = r#"<state id="out"><transition event="go" target="h"/></state>
   <state id="p" initial="a">
       <onentry><log label="p"/></onentry>
       <history id="h"><transition target="c"><log label="h"/></transition></history>
       <state id="a"><transition event="back" target="h"/></state>
       <state id="c"><onentry><log label="c"/></onentry></state>
       <transition event="leave" target="out"/>
   </state>"#;

#[test]
fn default_history_content_runs_after_its_parents_entry_and_before_its_childs() {
    // Appendix D, enterStates: for each state in entry order, its onentry,
    // then "executeContent(defaultHistoryContent[s.id])".
    let ir = lower(HISTORY_CONTENT, "out");
    let next = send(&ir, &start(&ir), "go");
    assert_eq!(active(&next.configuration), ["p", "c"]);
    assert_eq!(labels(&ir, &next.actions), ["p", "h", "c"]);
    let owners: Vec<(Phase, &str)> = next
        .actions
        .iter()
        .map(|a| (a.phase, a.state.as_str()))
        .collect();
    assert_eq!(
        owners,
        [
            (Phase::Entry, "p"),
            (Phase::Transition, "h"),
            (Phase::Entry, "c")
        ]
    );
}

#[test]
fn an_event_raised_by_default_history_content_is_dequeued_before_the_childs_raise() {
    let ir = lower(
        r#"<state id="out"><transition event="go" target="h"/></state>
           <state id="p">
               <history id="h"><transition target="c"><raise event="first"/></transition></history>
               <state id="c">
                   <onentry><raise event="second"/></onentry>
                   <transition event="first" target="x"/>
                   <transition event="second" target="y"/>
               </state>
               <state id="x"/>
               <state id="y"/>
           </state>"#,
        "out",
    );
    let next = send(&ir, &start(&ir), "go");
    assert_eq!(labels(&ir, &next.actions), ["raise first", "raise second"]);
    assert_eq!(active(&next.configuration), ["p", "x"]);
}

#[test]
fn default_history_content_does_not_run_when_a_record_exists() {
    let ir = lower(HISTORY_CONTENT, "out");
    let cfg = drive(&ir, &["go", "leave"]);
    assert_eq!(active(&cfg), ["out"]);
    let back = send(&ir, &cfg, "go");
    assert_eq!(active(&back.configuration), ["p", "c"]);
    assert_eq!(labels(&ir, &back.actions), ["p", "c"]);
}

#[test]
fn default_history_content_does_not_run_when_the_parent_is_not_entered() {
    let ir = lower(HISTORY_CONTENT, "p");
    let inside = start(&ir);
    assert_eq!(active(&inside), ["p", "a"]);
    let next = send(&ir, &inside, "back");
    assert_eq!(active(&next.configuration), ["p", "c"]);
    assert_eq!(labels(&ir, &next.actions), ["c"]);
}

// ── The check of a configuration, and its stored forms ───────────────────────

/// A compound state with a shallow and a deep history state, a parallel
/// state of two regions, and a third top-level state.
const SHAPES: &str = r#"<state id="c" initial="c1">
       <history id="hs" type="shallow"><transition target="c1"/></history>
       <history id="hd" type="deep"><transition target="c1"/></history>
       <state id="c1"/>
       <state id="c2" initial="c2a"><state id="c2a"/><final id="c2f"/></state>
   </state>
   <parallel id="p">
       <state id="r1" initial="r1a"><state id="r1a"/></state>
       <state id="r2" initial="r2a"><state id="r2a"/></state>
   </parallel>
   <state id="other"/>"#;

/// One illegal configuration: its active states, its records, and the
/// reason and the state of its refusal.
type Shape = (
    &'static [&'static str],
    &'static [(&'static str, &'static [&'static str])],
    &'static str,
    Option<&'static str>,
);

/// A configuration of these active states and records.
fn cfg_of(active: &[&str], history: &[(&str, &[&str])]) -> Configuration {
    Configuration {
        active: active.iter().map(|s| (*s).into()).collect(),
        history: history
            .iter()
            .map(|(h, record)| ((*h).into(), record.iter().map(|s| (*s).into()).collect()))
            .collect(),
    }
}

#[test]
fn an_illegal_configuration_is_refused_by_name() {
    let ir = lower(SHAPES, "c");
    let machine = machine(&ir);
    let rows: [Shape; 12] = [
        (&[], &[], "no state is active", None),
        (
            &["c", "ghost"],
            &[],
            "a state the chart does not have",
            Some("ghost"),
        ),
        (
            &["c", "c1", "hs"],
            &[],
            "an active history state",
            Some("hs"),
        ),
        (
            &["c1"],
            &[],
            "a state whose parent is not active",
            Some("c1"),
        ),
        (
            &["c", "c1", "other"],
            &[],
            "a second active top-level state",
            Some("other"),
        ),
        (
            &["c"],
            &[],
            "a compound state without exactly one active child",
            Some("c"),
        ),
        (
            &["c", "c1", "c2", "c2a"],
            &[],
            "a compound state without exactly one active child",
            Some("c"),
        ),
        (
            &["p", "r1", "r1a"],
            &[],
            "a parallel state without every region active",
            Some("p"),
        ),
        (
            &["c", "c1"],
            &[("c1", &["c1"])],
            "a record of a state that is not a history state",
            Some("c1"),
        ),
        (
            &["c", "c1"],
            &[("hs", &["c2a"])],
            "a recorded state that its history state does not record",
            Some("c2a"),
        ),
        (
            &["c", "c1"],
            &[("hd", &["c2"])],
            "a recorded state that its history state does not record",
            Some("c2"),
        ),
        (
            &["c", "c1"],
            &[("hs", &["ghost"])],
            "a state the chart does not have",
            Some("ghost"),
        ),
    ];
    for (active, history, reason, state) in rows {
        let cfg = cfg_of(active, history);
        let refusal = Err(StepError::Configuration {
            reason,
            state: state.map(Into::into),
        });
        assert_eq!(machine.check(&cfg), refusal, "{active:?} {history:?}");
        assert_eq!(
            machine.step(&cfg, &Event::new("e"), &env()).map(|_| ()),
            refusal,
            "{active:?} {history:?}"
        );
        assert_eq!(
            machine.candidates(&cfg).map(|_| ()),
            refusal,
            "{active:?} {history:?}"
        );
    }
    let legal = cfg_of(&["c", "c1", "c1"], &[("hs", &["c2"]), ("hd", &["c2a"])]);
    assert_eq!(machine.check(&legal), Ok(()));
    let reordered = cfg_of(&["r2a", "p", "r1a", "r2", "r1"], &[]);
    assert_eq!(machine.check(&reordered), Ok(()));
}

#[test]
fn a_deep_record_of_a_final_descendant_is_legal() {
    let ir = lower(SHAPES, "c");
    let machine = machine(&ir);
    let cfg = cfg_of(&["c", "c1"], &[("hs", &["c2"]), ("hd", &["c2f"])]);
    assert_eq!(machine.check(&cfg), Ok(()));
    assert!(machine.step(&cfg, &Event::new("e"), &env()).is_ok());
}

/// `P` holds the deep history state `hp`, the compound state `Q`, which
/// holds the shallow history state `hq` and `q1` and `q2`, and `R`; `o` is
/// the other top-level state.
const NESTED_RECORDS: &str = r#"<state id="o"/>
   <state id="P" initial="Q">
       <history id="hp" type="deep"/>
       <state id="Q" initial="q1"><history id="hq"/><state id="q1"/><state id="q2"/></state>
       <state id="R"/>
   </state>"#;

/// Records no run leaves are refused: a shallow record of two children of a
/// compound state; a deep record of two children of one; a shallow and a
/// deep history state of one parent recorded from two configurations, or
/// one recorded and the other not; and below the inactive `P`, a record of
/// `hq` while `hp` records nothing, or one that is not the part below `Q`
/// of `hp`'s record. Records each exit could leave pass.
#[test]
fn records_no_run_leaves_are_refused() {
    let reason = "history records that no run leaves";
    let shapes = lower(SHAPES, "c");
    let shapes = machine(&shapes);
    for (history, state) in [
        (&[("hs", &["c1", "c2"][..]), ("hd", &["c2a"])][..], "hs"),
        (&[("hs", &["c2"][..]), ("hd", &["c1", "c2a"])], "hd"),
        (&[("hs", &["c1"][..]), ("hd", &["c2a"])], "hs"),
        (&[("hd", &["c2a"][..])], "hs"),
    ] {
        let cfg = cfg_of(&["other"], history);
        assert_eq!(
            shapes.check(&cfg),
            Err(StepError::Configuration {
                reason,
                state: Some(state.into()),
            }),
            "{history:?}"
        );
    }
    let ir = lower(NESTED_RECORDS, "o");
    let nested = machine(&ir);
    for history in [
        &[("hq", &["q1"][..])][..],
        &[("hp", &["q1"][..]), ("hq", &["q2"])],
    ] {
        assert_eq!(
            nested.check(&cfg_of(&["o"], history)),
            Err(StepError::Configuration {
                reason,
                state: Some("hq".into()),
            }),
            "{history:?}"
        );
    }
    for history in [
        &[("hp", &["q1"][..]), ("hq", &["q1"])][..],
        &[("hp", &["R"][..]), ("hq", &["q2"])],
        &[("hp", &["R"][..])],
        &[("hq", &["q2"][..])],
    ] {
        let active: &[&str] = if history.iter().any(|(h, _)| *h == "hp") {
            &["o"]
        } else {
            &["P", "R"]
        };
        assert_eq!(
            nested.check(&cfg_of(active, history)),
            Ok(()),
            "{history:?}"
        );
    }
}

/// Whether the records of `cfg` are records some run leaves, read naively
/// pair by pair: the history children of each parent hold records of one
/// legal configuration of its subtree (shallow ones its children there,
/// deep ones its atomic states there) or none; and for each parent `p` not
/// active and each parent `q` of history states strictly inside it, `q`
/// holds no record when `p` holds none, holds the part of `p`'s configuration
/// below it when `p` holds a deep record whose configuration holds `q`, and
/// is not read against `p` when `p` holds shallow records only. An empty
/// record counts as none.
fn naive_records(ir: &ResolvedChart, cfg: &Configuration) -> bool {
    let n = ir.states.len();
    let find = |id: &str| ir.states.iter().position(|s| s.id == id);
    let parent = |i: usize| ir.states[i].parent.map(|p| p.index());
    let below = |i: usize, p: usize| {
        let mut at = parent(i);
        while let Some(a) = at {
            if a == p {
                return true;
            }
            at = parent(a);
        }
        false
    };
    let history = |i: usize| match ir.states[i].kind {
        StateKind::History(kind) => Some(kind),
        _ => None,
    };
    let atomic = |i: usize| matches!(ir.states[i].kind, StateKind::Atomic | StateKind::Final);
    let kids = |p: usize| (0..n).filter(move |&k| parent(k) == Some(p));
    let real_kids = |p: usize| {
        kids(p)
            .filter(|&k| history(k).is_none())
            .collect::<Vec<_>>()
    };
    let mut record: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    for (h, states) in &cfg.history {
        let (Some(h), Some(states)) = (
            find(h),
            states
                .iter()
                .map(|s| find(s))
                .collect::<Option<BTreeSet<_>>>(),
        ) else {
            return false;
        };
        if !states.is_empty() {
            record.insert(h, states);
        }
    }
    // The configuration each parent's records show: `(states, whole)`.
    let mut shown: BTreeMap<usize, (BTreeSet<usize>, bool)> = BTreeMap::new();
    for p in 0..n {
        let hs: Vec<usize> = kids(p).filter(|&k| history(k).is_some()).collect();
        let recorded: Vec<usize> = hs
            .iter()
            .copied()
            .filter(|h| record.contains_key(h))
            .collect();
        if recorded.is_empty() {
            continue;
        }
        if recorded.len() != hs.len() {
            return false;
        }
        let of = |kind: scxml::HistoryKind| {
            let mut rs = hs
                .iter()
                .filter(|&&h| history(h) == Some(kind))
                .map(|h| &record[h]);
            let first = rs.next();
            if rs.any(|r| Some(r) != first) {
                Err(())
            } else {
                Ok(first.cloned())
            }
        };
        let (Ok(shallow), Ok(deep)) = (
            of(scxml::HistoryKind::Shallow),
            of(scxml::HistoryKind::Deep),
        ) else {
            return false;
        };
        if let Some(sh) = &shallow {
            let fine = match ir.states[p].kind {
                StateKind::Parallel => *sh == real_kids(p).into_iter().collect(),
                _ => sh.len() == 1,
            };
            if !fine {
                return false;
            }
        }
        let Some(deep) = deep else {
            shown.insert(p, (shallow.unwrap_or_default(), false));
            continue;
        };
        let mut states: BTreeSet<usize> = BTreeSet::from([p]);
        for &r in &deep {
            let mut at = Some(r);
            while let Some(a) = at.filter(|&a| a != p) {
                states.insert(a);
                at = parent(a);
            }
        }
        for &x in &states {
            let held = kids(x).filter(|k| states.contains(k)).count();
            let fine = match ir.states[x].kind {
                StateKind::Compound => held == 1,
                StateKind::Parallel => held == real_kids(x).len(),
                _ => true,
            };
            if !fine {
                return false;
            }
        }
        if let Some(sh) = &shallow
            && *sh != kids(p).filter(|k| states.contains(k)).collect()
        {
            return false;
        }
        shown.insert(p, (states, true));
    }
    let active = |i: usize| cfg.is_active(&ir.states[i].id);
    for p in 0..n {
        if active(p) || kids(p).all(|k| history(k).is_none()) {
            continue;
        }
        for q in (0..n).filter(|&q| below(q, p) && kids(q).any(|k| history(k).is_some())) {
            match shown.get(&p) {
                None => {
                    if shown.contains_key(&q) {
                        return false;
                    }
                }
                Some((states, true)) if states.contains(&q) => {
                    for h in kids(q).filter(|&k| history(k).is_some()) {
                        let expected: BTreeSet<usize> = states
                            .iter()
                            .copied()
                            .filter(|&x| match history(h) {
                                Some(scxml::HistoryKind::Shallow) => parent(x) == Some(q),
                                _ => below(x, q) && atomic(x),
                            })
                            .collect();
                        if record.get(&h) != Some(&expected) {
                            return false;
                        }
                    }
                }
                Some(_) => {}
            }
        }
    }
    true
}

/// The legal configurations of section 3.11 of the Recommendation, read
/// naively over every state of the chart, with the records a history state
/// keeps (section 3.10): the reference the check is held to.
fn naive_legal(ir: &ResolvedChart, cfg: &Configuration) -> bool {
    let find = |id: &str| ir.states.iter().position(|s| s.id == id);
    let mut on = vec![false; ir.states.len()];
    for id in &cfg.active {
        match find(id) {
            Some(i) => on[i] = true,
            None => return false,
        }
    }
    let real = |i: usize| !matches!(ir.states[i].kind, StateKind::History(_));
    let kids = |p: usize| -> Vec<usize> {
        (0..ir.states.len())
            .filter(|&k| ir.states[k].parent.map(|x| x.index()) == Some(p))
            .collect()
    };
    let top = (0..on.len())
        .filter(|&i| on[i] && ir.states[i].parent.is_none())
        .count();
    if top != 1 {
        return false;
    }
    for i in (0..on.len()).filter(|&i| on[i]) {
        if !real(i) {
            return false;
        }
        if ir.states[i].parent.is_some_and(|p| !on[p.index()]) {
            return false;
        }
        let active_kids = kids(i).into_iter().filter(|&k| on[k]).count();
        match ir.states[i].kind {
            StateKind::Compound if active_kids != 1 => return false,
            StateKind::Parallel if kids(i).into_iter().any(|k| real(k) && !on[k]) => {
                return false;
            }
            _ => {}
        }
    }
    for (h, record) in &cfg.history {
        let Some(h) = find(h) else { return false };
        let StateKind::History(kind) = ir.states[h].kind else {
            return false;
        };
        let Some(parent) = ir.states[h].parent.map(|p| p.index()) else {
            return false;
        };
        for r in record {
            let Some(r) = find(r) else { return false };
            let below = {
                let mut at = ir.states[r].parent.map(|p| p.index());
                let mut found = false;
                while let Some(a) = at {
                    if a == parent {
                        found = true;
                        break;
                    }
                    at = ir.states[a].parent.map(|p| p.index());
                }
                found
            };
            let fits = match kind {
                scxml::HistoryKind::Shallow => {
                    ir.states[r].parent.map(|p| p.index()) == Some(parent) && real(r)
                }
                scxml::HistoryKind::Deep => {
                    below && matches!(ir.states[r].kind, StateKind::Atomic | StateKind::Final)
                }
            };
            if !fits {
                return false;
            }
        }
    }
    naive_records(ir, cfg)
}

/// The configuration a macrostep that starts with `first` ends in, every
/// microstep taken through `resume` with no event raised by the caller, so
/// that content the caller runs is returned rather than refused; `None` when
/// a call refuses.
fn settled(
    machine: &Machine<&ResolvedChart>,
    first: Result<scxml::interpret::Micro, StepError>,
    env: &Env<'_>,
) -> Option<Configuration> {
    let mut micro = first.ok()?;
    loop {
        let here = micro.configuration().clone();
        match machine.resume(micro, &[], env) {
            Ok(Some(next)) => micro = next,
            Ok(None) => return Some(here),
            Err(_) => return None,
        }
    }
}

/// The configurations of a run of `ir`: the first, then one per event of
/// fifty, the event drawn from the chart's names by `draw`, guards holding on
/// odd steps only. A run ends at the first refusal.
fn run_configurations(
    ir: &ResolvedChart,
    draw: &mut impl FnMut(usize) -> usize,
) -> Vec<Configuration> {
    let Ok(machine) = Machine::try_new(ir) else {
        return Vec::new();
    };
    let hold = guards_by_text(|_| true, |_| true);
    let refuse = guards_by_text(|_| false, |_| false);
    let Some(first) = settled(
        &machine,
        machine.begin_initial(&Env::new(&refuse)),
        &Env::new(&refuse),
    ) else {
        return Vec::new();
    };
    let mut out = vec![first];
    let names: Vec<&str> = ir
        .events
        .iter()
        .map(|e| e.as_str())
        .chain(["no.row"])
        .collect();
    for i in 0..50 {
        let guards: &(dyn GuardEvaluator + Sync) = if i % 2 == 0 { &refuse } else { &hold };
        let env = Env::new(guards);
        let name = names[draw(names.len())];
        let Some(last) = out.last() else { break };
        match settled(&machine, machine.begin(last, &Event::new(name), &env), &env) {
            Some(next) => out.push(next),
            None => break,
        }
    }
    out
}

/// A draw from a fixed sequence: the next index below `n`.
fn drawer(seed: u64) -> impl FnMut(usize) -> usize {
    let mut x = seed;
    move |n| {
        x = x
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from((x >> 33) % (n as u64)).unwrap_or(0)
    }
}

/// The examples and 500 charts of the generator on a fixed seed, each
/// resolved; a generated chart `resolve` refuses is left out.
fn checked_charts() -> Vec<(String, ResolvedChart)> {
    use proptest::strategy::{Strategy, ValueTree};
    use proptest::test_runner::{Config, RngAlgorithm, TestRng, TestRunner};
    let mut charts = examples();
    let mut runner = TestRunner::new_with_rng(
        Config::default(),
        TestRng::deterministic_rng(RngAlgorithm::ChaCha),
    );
    let strategy = chart_gen::arb_chart();
    for case in 0..500 {
        let chart = strategy
            .new_tree(&mut runner)
            .expect("the generator draws a chart")
            .current();
        if let Ok(ir) = resolve(&chart) {
            charts.push((format!("generated chart {case}"), ir));
        }
    }
    charts
}

#[test]
fn the_check_agrees_with_a_naive_reading_of_legal_configurations() {
    let mut draw = drawer(0x5eed);
    let mut runs = 0;
    let mut compared = 0;
    for (name, ir) in checked_charts() {
        let Ok(machine) = Machine::try_new(&ir) else {
            continue;
        };
        let configurations = run_configurations(&ir, &mut draw);
        runs += usize::from(!configurations.is_empty());
        for cfg in configurations {
            assert!(naive_legal(&ir, &cfg), "{name}: the run reached {cfg:?}");
            assert_eq!(machine.check(&cfg), Ok(()), "{name}: {cfg:?}");
            let ids: Vec<&str> = ir.states.iter().map(|s| s.id.as_str()).collect();
            let mut mutations = Vec::new();
            let mut dropped = cfg.clone();
            dropped.active.remove(draw(cfg.active.len()));
            mutations.push(dropped);
            let mut added = cfg.clone();
            added.active.push(ids[draw(ids.len())].into());
            mutations.push(added);
            let mut swapped = cfg.clone();
            let at = draw(cfg.active.len());
            swapped.active[at] = ids[draw(ids.len())].into();
            mutations.push(swapped);
            let mut recorded = cfg.clone();
            recorded.history.insert(
                ids[draw(ids.len())].into(),
                vec![ids[draw(ids.len())].into()],
            );
            mutations.push(recorded);
            let mut reversed = cfg.clone();
            reversed.active.reverse();
            mutations.push(reversed);
            for m in mutations {
                assert_eq!(
                    machine.check(&m).is_ok(),
                    naive_legal(&ir, &m),
                    "{name}: {m:?} from {cfg:?}"
                );
                compared += 1;
            }
        }
    }
    eprintln!("{runs} charts run, {compared} configurations compared");
    assert!(runs >= 150, "{runs} charts run");
    assert!(compared >= 5_000, "{compared} configurations compared");
}

#[test]
fn configurations_round_trip_through_json_and_step_alike() {
    for (name, events) in [
        ("parallel_checks", &["sanctions_clear", "risk_low"][..]),
        (
            "history_modes",
            &[
                "assign",
                "evidence_complete",
                "interrupt",
                "resume_deep",
                "interrupt",
            ][..],
        ),
    ] {
        let ir = example(name);
        let machine = machine(&ir);
        let env = env();
        let mut cfg = machine.initial(&env).expect("initial").configuration;
        let mut seen = vec![cfg.clone()];
        for e in events {
            cfg = machine
                .step(&cfg, &Event::new(*e), &env)
                .expect("step")
                .configuration;
            seen.push(cfg.clone());
        }
        if name == "history_modes" {
            assert!(
                seen.iter().any(|c| !c.history.is_empty()),
                "{name}: some history is recorded"
            );
        }
        for cfg in seen {
            let json = serde_json::to_string(&cfg).expect("serialises");
            let back: Configuration = serde_json::from_str(&json).expect("reads back");
            assert_eq!(back, cfg, "{name}");
            for e in ir.events.iter() {
                let event = Event::new(e.as_str());
                assert_eq!(
                    machine.step(&back, &event, &env),
                    machine.step(&cfg, &event, &env),
                    "{name} on {e}"
                );
            }
        }
    }
}

#[test]
fn every_step_value_reads_against_the_configuration_schema() {
    use serde_json::{Value, json};
    let path = format!(
        "{}/schema/configuration.schema.json",
        env!("CARGO_MANIFEST_DIR")
    );
    let root: Value =
        serde_json::from_str(&std::fs::read_to_string(path).expect("schema readable"))
            .expect("schema parses");
    let ir = lower_ext(
        r#"<state id="w">
               <transition event="go" cond="ok" target="x" delay="PT5M"><log label="t"/></transition>
               <transition event="slow" target="x" gnomes:quorum="2"/>
           </state>
           <state id="x"><onentry><log label="x"/></onentry></state>"#,
        "w",
    );
    let machine = machine(&ir);
    let env = env();
    let first = machine.initial(&env).expect("initial");
    let went = machine
        .step(&first.configuration, &Event::new("go"), &env)
        .expect("go");
    let blocked = guards_by_text(|_| false, |_| false);
    let held = machine
        .step(
            &first.configuration,
            &Event::new("slow"),
            &Env::new(&blocked),
        )
        .expect("slow");
    let diagnosis = machine
        .diagnose(&first.configuration, &Event::new("go"), &Env::new(&blocked))
        .expect("diagnose");
    let snapshot = machine.snapshot(&went.configuration).expect("snapshot");
    let start = first.timers(&ir).remove(0);
    let cancel = went.timers(&ir).remove(0);
    let values: [(&str, Value, &str); 14] = [
        ("configuration", json!(first.configuration), "/active"),
        (
            "configuration",
            json!({ "active": ["w"], "history": { "h": ["w"] } }),
            "/history/h",
        ),
        ("snapshot", json!(snapshot), "/fingerprint"),
        ("event", json!(Event::new("go")), "/name"),
        ("action_ref", json!(went.actions[0]), "/phase"),
        ("phase", json!(Phase::Entry), ""),
        ("outcome", json!(Outcome::NoTransition), ""),
        ("step_result", json!(went), "/outcome"),
        ("step_result", json!(held), "/blocked/0/required"),
        ("blocked", json!(held.blocked[0]), "/kind"),
        ("microstep", json!(went.microsteps[0]), "/transitions"),
        ("diagnosis", json!(diagnosis), "/fires"),
        ("timer_request", json!(start), "/delay"),
        ("timer_request", json!(cancel), "/state"),
    ];
    for (def, doc, mutate) in values {
        let schema = json_schema::resolve_ref(&root, &format!("#/$defs/{def}"));
        let mut errs = Vec::new();
        json_schema::check(&root, schema, &doc, "", &mut errs);
        assert!(errs.is_empty(), "{def}: {errs:?} in {doc}");
        let mut wrong = doc.clone();
        match wrong.pointer_mut(mutate) {
            Some(slot) => *slot = json!({ "unexpected": true }),
            None => panic!("{def}: no {mutate} in {doc}"),
        }
        let mut errs = Vec::new();
        json_schema::check(&root, schema, &wrong, "", &mut errs);
        assert!(!errs.is_empty(), "{def}: the mutated {wrong} is accepted");
        let mut extra = doc.clone();
        if let Some(object) = extra.as_object_mut() {
            object.insert("unexpected".into(), json!(1));
            let mut errs = Vec::new();
            json_schema::check(&root, schema, &extra, "", &mut errs);
            assert!(!errs.is_empty(), "{def}: an unknown property is accepted");
        }
    }
}

#[test]
fn from_leaves_rebuilds_every_configuration_of_the_examples() {
    let mut rebuilt = 0;
    for (name, ir) in examples() {
        let machine = machine(&ir);
        let mut cfg = machine.initial(&env()).expect("initial").configuration;
        let mut seen = vec![cfg.clone()];
        for event in rounds(&ir) {
            cfg = machine
                .step(&cfg, &event, &env())
                .expect("step")
                .configuration;
            seen.push(cfg.clone());
        }
        for cfg in seen {
            let leaves: Vec<&str> = cfg.leaves(&machine).collect();
            let back = Configuration::from_leaves(&machine, &leaves, cfg.history.clone())
                .expect("the leaves rebuild it");
            assert_eq!(back, cfg, "{name}");
            rebuilt += 1;
            let empty: [&str; 0] = [];
            assert!(
                Configuration::from_leaves(&machine, &empty, Default::default()).is_err(),
                "{name}"
            );
            if leaves.len() > 1 {
                assert!(
                    matches!(
                        Configuration::from_leaves(&machine, &leaves[1..], cfg.history.clone()),
                        Err(StepError::Configuration { .. })
                    ),
                    "{name}: {leaves:?} without its first leaf"
                );
            }
        }
    }
    assert!(rebuilt >= 50, "{rebuilt} configurations rebuilt");
}

#[test]
fn restore_refuses_another_charts_snapshot() {
    let one = example("parallel_checks");
    let other = example("history_modes");
    let (m1, m2) = (machine(&one), machine(&other));
    let cfg = m1.initial(&env()).expect("initial").configuration;
    let snapshot = m1.snapshot(&cfg).expect("snapshot");
    assert_eq!(snapshot.fingerprint, one.fingerprint());
    assert_eq!(snapshot.fingerprint_version, scxml::FINGERPRINT_VERSION);
    assert_eq!(m1.restore(&snapshot), Ok(cfg.clone()));
    assert_eq!(
        m2.restore(&snapshot),
        Err(StepError::SnapshotMismatch {
            expected: other.fingerprint(),
            found: one.fingerprint(),
            version: scxml::FINGERPRINT_VERSION,
        })
    );
    let mut older = snapshot.clone();
    older.fingerprint_version = scxml::FINGERPRINT_VERSION.wrapping_sub(1);
    assert!(matches!(
        m1.restore(&older),
        Err(StepError::SnapshotMismatch { .. })
    ));
    // Previously: with this chart's fingerprint the text named it twice and
    // not the version that differs.
    let refused = m1.restore(&older).map(drop).unwrap_err().to_string();
    let version = format!("version {}", older.fingerprint_version);
    assert!(refused.contains(&version), "{refused}");
    let mut ghost = snapshot;
    ghost.active.push("ghost".into());
    assert!(matches!(
        m1.restore(&ghost),
        Err(StepError::Configuration { .. })
    ));
}

#[cfg(feature = "rkyv")]
#[test]
fn a_snapshot_round_trips_through_rkyv() {
    let ir = example("history_modes");
    let machine = machine(&ir);
    let cfg = machine.initial(&env()).expect("initial").configuration;
    let snapshot = machine.snapshot(&cfg).expect("snapshot");
    let bytes = rkyv::to_bytes::<rkyv::rancor::Error>(&snapshot).expect("archives");
    let back = rkyv::from_bytes::<scxml::interpret::Snapshot, rkyv::rancor::Error>(&bytes)
        .expect("reads back");
    assert_eq!(back, snapshot);
    assert_eq!(machine.restore(&back), Ok(cfg));
}

// ── The domain of a transition into a history state ──────────────────────────
//
// A row into a history state from inside that state's parent takes its domain
// as Appendix D's getTransitionDomain does, from the effective targets
// (getEffectiveTargetStates), and the microstep enters only proper
// descendants of that domain, as computeEntrySet's prose reads: "Ancestors
// outside of the domain of the transition will not have been exited."

/// Every action of `result` as (phase, owning state, the `<log>` label).
fn logged(ir: &ResolvedChart, result: &StepResult) -> Vec<(Phase, String, String)> {
    result
        .actions
        .iter()
        .map(|a| {
            let label = match ir.action(a.id).map(|x| &x.kind) {
                Some(scxml::ActionKind::Log { label, .. }) => {
                    label.clone().unwrap_or_default().to_string()
                }
                other => format!("{other:?}"),
            };
            (a.phase, a.state.to_string(), label)
        })
        .collect()
}

fn entry(state: &str, label: &str) -> (Phase, String, String) {
    (Phase::Entry, state.to_owned(), label.to_owned())
}

fn exit(state: &str, label: &str) -> (Phase, String, String) {
    (Phase::Exit, state.to_owned(), label.to_owned())
}

/// Whether `cfg` is a legal configuration of section 3.11 of `ir`: a top
/// state, the parent of every active state active, one active child of each
/// active compound state, every region of each active parallel state, and
/// no history state.
fn is_legal(ir: &ResolvedChart, cfg: &Configuration) -> bool {
    let on = |id: StateId| cfg.is_active(&ir.states[id.index()].id);
    let mut top = 0;
    for name in &cfg.active {
        let Some(at) = ir.state_id(name) else {
            return false;
        };
        let state = &ir.states[at.index()];
        let kids = state
            .children
            .iter()
            .filter(|k| !matches!(ir.states[k.index()].kind, StateKind::History(_)));
        let ok = match state.kind {
            StateKind::History(_) => false,
            StateKind::Compound => kids.filter(|k| on(**k)).count() == 1,
            StateKind::Parallel => kids.copied().all(on),
            _ => true,
        };
        match state.parent {
            None => top += 1,
            Some(p) if !on(p) => return false,
            Some(_) => {}
        }
        if !ok {
            return false;
        }
    }
    top == 1
}

/// `C` holds the deep history `h` and `m`, whose `x` goes to `h` on `e`;
/// the effective target `y` lies below `m`. `HISTORY_DEFAULT` is the
/// history state's content.
fn restored_below(history_default: &str) -> ResolvedChart {
    lower(
        &format!(
            r#"<state id="C" initial="m">
                 <onentry><log label="C in"/></onentry>
                 <history id="h" type="deep">{history_default}</history>
                 <state id="m" initial="x">
                   <onentry><log label="m in"/></onentry>
                   <onexit><log label="m out"/></onexit>
                   <state id="x">
                     <onexit><log label="x out"/></onexit>
                     <transition event="e" target="h"/>
                     <transition event="to_y" target="y"/>
                   </state>
                   <state id="y"><onentry><log label="y in"/></onentry></state>
                 </state>
                 <transition event="out" target="z"/>
               </state>
               <state id="z"><transition event="back_x" target="x"/></state>"#
        ),
        "C",
    )
}

#[test]
fn a_transition_into_a_recorded_history_exits_and_enters_only_below_the_restored_states_domain() {
    let ir = restored_below("");
    let cfg = drive(&ir, &["to_y", "out", "back_x"]);
    assert_eq!(active(&cfg), ["C", "m", "x"]);
    assert_eq!(cfg.history.get("h").map(Vec::len), Some(1));
    // Appendix D, getTransitionDomain: the effective target `y` and the
    // source `x` give `m`, which is neither exited nor entered.
    let e = send(&ir, &cfg, "e");
    assert_eq!(active(&e.configuration), ["C", "m", "y"]);
    assert_eq!(logged(&ir, &e), [exit("x", "x out"), entry("y", "y in")]);
}

#[test]
fn a_transition_into_a_history_with_no_record_takes_the_domain_of_its_default() {
    let ir = restored_below(r#"<transition target="y"/>"#);
    let cfg = start(&ir);
    assert_eq!(active(&cfg), ["C", "m", "x"]);
    // Appendix D, getEffectiveTargetStates: with no record, the targets of
    // the default, here `y`, so the domain is `m`.
    let e = send(&ir, &cfg, "e");
    assert_eq!(active(&e.configuration), ["C", "m", "y"]);
    assert_eq!(logged(&ir, &e), [exit("x", "x out"), entry("y", "y in")]);
}

#[test]
fn an_internal_transition_into_a_history_keeps_its_compound_source() {
    let ir = lower(
        r#"<state id="Q" initial="S">
             <history id="h" type="deep"/>
             <state id="S" initial="s1">
               <onentry><log label="S in"/></onentry>
               <onexit><log label="S out"/></onexit>
               <transition event="e" type="internal" target="h"/>
               <state id="s1"><transition event="to_s2" target="s2"/></state>
               <state id="s2"/>
             </state>
             <transition event="out" target="z"/>
           </state>
           <state id="z"><transition event="back" target="s1"/></state>"#,
        "Q",
    );
    let cfg = drive(&ir, &["to_s2", "out", "back"]);
    assert_eq!(active(&cfg), ["Q", "S", "s1"]);
    // Appendix D, getTransitionDomain: an internal row whose effective
    // targets all lie below its compound source has the source as domain.
    let e = send(&ir, &cfg, "e");
    assert_eq!(active(&e.configuration), ["Q", "S", "s2"]);
    assert_eq!(logged(&ir, &e), Vec::<(Phase, String, String)>::new());
}

#[test]
fn a_default_below_the_sources_parent_leaves_that_parent_active() {
    let ir = lower(
        r#"<state id="p" initial="a">
             <history id="h"/>
             <state id="q">
               <onentry><log label="q in"/></onentry>
               <onexit><log label="q out"/></onexit>
               <state id="a"><transition event="to_b" target="b"/></state>
               <state id="b"><transition event="go" target="h"/></state>
             </state>
           </state>"#,
        "p",
    );
    let cfg = drive(&ir, &["to_b"]);
    assert_eq!(active(&cfg), ["p", "q", "b"]);
    // Appendix D, getEffectiveTargetStates: nothing recorded and no written
    // default, so the parent's default entry, `a`; with `b` it gives `q`.
    let go = send(&ir, &cfg, "go");
    assert_eq!(active(&go.configuration), ["p", "q", "a"]);
    assert!(
        logged(&ir, &go).iter().all(|(_, state, _)| state != "q"),
        "{:?}",
        logged(&ir, &go)
    );
}

/// The entries of `s` and `a` over a run in which `b` returns to the deep
/// history state `h` of `p` four times. With no record, the effective
/// target is `h`'s default `a`, so the row's domain is `s`, below `p`.
/// Section 3.10.2 of the Recommendation has the transition behave as if it
/// had taken the default configuration as its target, and section 3.13
/// enters only the states of the target set that are not active or that
/// the transition exits. `s` stays active and is not exited, so its entry
/// action runs once, at the start, while `a`'s runs on every return.
/// Appendix D's pseudocode, which is informative, walks the restored
/// state's ancestors up to `p` and would enter `s` again without exiting
/// it.
#[test]
fn a_history_row_below_the_domain_enters_no_state_between_the_domain_and_the_parent() {
    let ir = lower(
        r#"<state id="p" initial="s">
             <history id="h" type="deep"><transition target="a"/></history>
             <state id="s" initial="a">
               <onentry><log label="s in"/></onentry>
               <state id="a">
                 <onentry><log label="a in"/></onentry>
                 <transition event="next" target="b"/>
               </state>
               <state id="b"><transition event="back" target="h"/></state>
             </state>
           </state>"#,
        "p",
    );
    let mut results = vec![initial(&ir, &env()).expect("initial settles")];
    for event in [
        "next", "back", "next", "back", "next", "back", "next", "back",
    ] {
        let next = send(&ir, &results[results.len() - 1].configuration, event);
        results.push(next);
    }
    let count = |label: &str| {
        results
            .iter()
            .flat_map(|r| logged(&ir, r))
            .filter(|(_, _, l)| l == label)
            .count()
    };
    assert_eq!(count("s in"), 1);
    assert_eq!(count("a in"), 5);
    assert_eq!(
        active(&results[results.len() - 1].configuration),
        ["p", "s", "a"]
    );
}

/// `P` holds the shallow history states `h1` and `h2`, both without a
/// record, each with a default to `a` that logs its name, and `out` enters
/// both through one transition, its target list in `order`.
fn two_defaults(order: &str) -> ResolvedChart {
    lower(
        &format!(
            r#"<state id="out"><transition event="go" target="{order}"/></state>
               <state id="P">
                 <history id="h1"><transition target="a"><log label="one"/></transition></history>
                 <history id="h2"><transition target="a"><log label="two"/></transition></history>
                 <state id="a"><transition event="leave" target="out"/></state>
               </state>"#
        ),
        "out",
    )
}

/// When two history states of one parent both take their defaults, the
/// content of each default runs, in the document order of the history
/// states, whichever order the target list writes them in: section 3.10.2
/// of the Recommendation takes each history state's default transition,
/// with its content. Appendix D's pseudocode, which is informative, keeps
/// one default content per parent, so the one written last would replace
/// the other. Once both hold a record, neither content runs.
#[test]
fn two_history_states_of_one_parent_each_run_their_default_content() {
    for order in ["h1 h2", "h2 h1"] {
        let ir = two_defaults(order);
        let go = send(&ir, &start(&ir), "go");
        assert_eq!(active(&go.configuration), ["P", "a"], "{order}");
        assert_eq!(
            logged(&ir, &go),
            [
                (Phase::Transition, "h1".to_owned(), "one".to_owned()),
                (Phase::Transition, "h2".to_owned(), "two".to_owned()),
            ],
            "{order}"
        );
        let again = send(
            &ir,
            &send(&ir, &go.configuration, "leave").configuration,
            "go",
        );
        assert_eq!(
            logged(&ir, &again),
            Vec::<(Phase, String, String)>::new(),
            "{order}"
        );
    }
}

/// `P` holds the deep history states `h2` and then `h1`, in that document
/// order; `h1`'s default names `h2`, and `h2`'s names `p1`. `go` enters
/// `h1` with nothing recorded, so both defaults are taken, `h1`'s first.
/// The content of each runs in the document order of the history states,
/// as the content of several transitions taken together does (section
/// 3.13), not in the order the defaults were taken: `h2` raises `b`, then
/// `h1` raises `a`, and `b`, dequeued first, takes `p1` to `y`.
#[test]
fn a_history_default_that_names_an_earlier_history_state_runs_its_content_after_it() {
    let ir = lower(
        r#"<state id="out"><transition event="go" target="h1"/></state>
           <state id="P">
             <history id="h2" type="deep"><transition target="p1"><raise event="b"/></transition></history>
             <history id="h1" type="deep"><transition target="h2"><raise event="a"/></transition></history>
             <state id="p1">
               <transition event="a" target="x"/>
               <transition event="b" target="y"/>
             </state>
             <state id="x"/>
             <state id="y"/>
           </state>"#,
        "out",
    );
    let go = send(&ir, &start(&ir), "go");
    let raised: Vec<(Phase, String, String)> = go
        .actions
        .iter()
        .map(|a| {
            let event = match ir.action(a.id).map(|x| &x.kind) {
                Some(scxml::ActionKind::Raise { event }) => event.to_string(),
                other => format!("{other:?}"),
            };
            (a.phase, a.state.to_string(), event)
        })
        .collect();
    assert_eq!(
        raised,
        [
            (Phase::Transition, "h2".to_owned(), "b".to_owned()),
            (Phase::Transition, "h1".to_owned(), "a".to_owned()),
        ]
    );
    assert_eq!(active(&go.configuration), ["P", "y"]);
}

#[test]
fn a_history_row_in_one_region_and_a_row_in_another_both_fire() {
    let ir = lower(
        r#"<state id="C">
             <history id="h" type="deep"><transition target="a1b"/></history>
             <parallel id="P">
               <state id="R1">
                 <state id="a1"><transition event="e" target="h"/></state>
                 <state id="a1b"/>
               </state>
               <state id="R2">
                 <state id="a2"><transition event="e" target="a2b"/></state>
                 <state id="a2b"/>
               </state>
             </parallel>
           </state>"#,
        "C",
    );
    let cfg = start(&ir);
    assert_eq!(active(&cfg), ["C", "P", "R1", "a1", "R2", "a2"]);
    // Appendix D, removeConflictingTransitions: the domains `R1` and `R2`
    // do not nest, so the exit sets do not intersect.
    let e = send(&ir, &cfg, "e");
    assert_eq!(
        active(&e.configuration),
        ["C", "P", "R1", "a1b", "R2", "a2b"]
    );
}

#[test]
fn a_history_row_enters_no_state_outside_its_domain() {
    let ir = lower(
        r#"<state id="s0"><transition event="go" target="a1"/></state>
           <state id="P">
             <transition event="quit" target="end"/>
             <history id="h" type="deep"><transition target="b1"/></history>
             <parallel id="Q">
               <state id="R1" initial="a2">
                 <state id="a1"/>
                 <state id="a2"/>
               </state>
               <state id="R2">
                 <state id="b1">
                   <transition event="again" target="h"/>
                   <transition event="next" target="b2"/>
                 </state>
                 <state id="b2"/>
               </state>
             </parallel>
           </state>
           <final id="end"/>"#,
        "s0",
    );
    let cfg = drive(&ir, &["go"]);
    assert_eq!(active(&cfg), ["P", "Q", "R1", "a1", "R2", "b1"]);
    // Appendix D, getTransitionDomain: the default's target `b1` and the
    // source `b1` give `R2`; `R1` is neither exited nor entered by default.
    let again = send(&ir, &cfg, "again").configuration;
    assert_eq!(active(&again), ["P", "Q", "R1", "a1", "R2", "b1"]);
    assert!(is_legal(&ir, &again), "{again:?}");
}

#[test]
fn a_history_row_whose_restored_states_lie_beside_the_source_keeps_the_upper_domain() {
    let ir = lower(
        r#"<state id="C">
             <onentry><log label="C in"/></onentry>
             <onexit><log label="C out"/></onexit>
             <history id="h"/>
             <state id="a">
               <onentry><log label="a in"/></onentry>
               <onexit><log label="a out"/></onexit>
               <transition event="go" target="h"/>
               <transition event="to_b" target="b"/>
             </state>
             <state id="b">
               <onentry><log label="b in"/></onentry>
               <onexit><log label="b out"/></onexit>
             </state>
             <transition event="out" target="z"/>
           </state>
           <state id="z"><transition event="back" target="a"/></state>"#,
        "C",
    );
    let cfg = drive(&ir, &["to_b", "out", "back"]);
    assert_eq!(active(&cfg), ["C", "a"]);
    // Appendix D, findLCCA: the restored `b` and the source `a` give `C`.
    let go = send(&ir, &cfg, "go");
    assert_eq!(active(&go.configuration), ["C", "b"]);
    assert_eq!(logged(&ir, &go), [exit("a", "a out"), entry("b", "b in")]);
}

#[test]
fn a_history_default_deep_in_one_region_leaves_the_other_region_as_it_is() {
    let ir = lower(
        r#"<state id="P" initial="Q">
             <onentry><log label="P in"/></onentry>
             <onexit><log label="P out"/></onexit>
             <history id="h" type="deep"><transition target="A1"/></history>
             <parallel id="Q">
               <onentry><log label="Q in"/></onentry>
               <onexit><log label="Q out"/></onexit>
               <state id="R1">
                 <onentry><log label="R1 in"/></onentry>
                 <onexit><log label="R1 out"/></onexit>
                 <state id="A">
                   <onentry><log label="A in"/></onentry>
                   <onexit><log label="A out"/></onexit>
                   <state id="A1">
                     <onentry><log label="A1 in"/></onentry>
                     <onexit><log label="A1 out"/></onexit>
                     <transition event="g" target="A2"/>
                   </state>
                   <state id="A2">
                     <onentry><log label="A2 in"/></onentry>
                     <onexit><log label="A2 out"/></onexit>
                     <transition event="e" target="h"/>
                   </state>
                 </state>
               </state>
               <state id="R2">
                 <onentry><log label="R2 in"/></onentry>
                 <onexit><log label="R2 out"/></onexit>
                 <state id="B1">
                   <onentry><log label="B1 in"/></onentry>
                   <onexit><log label="B1 out"/></onexit>
                   <transition event="f" target="B2"/>
                 </state>
                 <state id="B2">
                   <onentry><log label="B2 in"/></onentry>
                   <onexit><log label="B2 out"/></onexit>
                 </state>
               </state>
             </parallel>
           </state>"#,
        "P",
    );
    let cfg = drive(&ir, &["f", "g"]);
    assert_eq!(active(&cfg), ["P", "Q", "R1", "A", "A2", "R2", "B2"]);
    // Appendix D, getTransitionDomain: the default's target `A1` and the
    // source `A2` give `A`, so the step exits `A2` and enters `A1` and
    // nothing else: `R2` keeps `B2`, and no state above `A` is exited or
    // entered again.
    let step = send(&ir, &cfg, "e");
    assert_eq!(
        logged(&ir, &step),
        [exit("A2", "A2 out"), entry("A1", "A1 in")]
    );
    let cfg = step.configuration;
    assert_eq!(active(&cfg), ["P", "Q", "R1", "A", "A1", "R2", "B2"]);
    assert!(is_legal(&ir, &cfg), "{cfg:?}");
}

#[test]
fn a_history_default_through_a_second_history_leaves_the_other_region_as_it_is() {
    let ir = lower(
        r#"<parallel id="Z">
             <onentry><log label="Z in"/></onentry>
             <onexit><log label="Z out"/></onexit>
             <state id="P" initial="A">
               <onentry><log label="P in"/></onentry>
               <onexit><log label="P out"/></onexit>
               <history id="h" type="deep"><transition target="h2"/></history>
               <history id="h2" type="deep"><transition target="A1"/></history>
               <state id="A">
                 <onentry><log label="A in"/></onentry>
                 <onexit><log label="A out"/></onexit>
                 <state id="A1">
                   <onentry><log label="A1 in"/></onentry>
                   <onexit><log label="A1 out"/></onexit>
                   <transition event="g" target="A2"/>
                 </state>
                 <state id="A2">
                   <onentry><log label="A2 in"/></onentry>
                   <onexit><log label="A2 out"/></onexit>
                   <transition event="e" target="h"/>
                 </state>
               </state>
             </state>
             <state id="R">
               <onentry><log label="R in"/></onentry>
               <onexit><log label="R out"/></onexit>
               <state id="B1">
                 <onentry><log label="B1 in"/></onentry>
                 <onexit><log label="B1 out"/></onexit>
                 <transition event="f" target="B2"/>
               </state>
               <state id="B2">
                 <onentry><log label="B2 in"/></onentry>
                 <onexit><log label="B2 out"/></onexit>
               </state>
             </state>
           </parallel>"#,
        "Z",
    );
    let cfg = drive(&ir, &["f", "g"]);
    assert_eq!(active(&cfg), ["Z", "P", "A", "A2", "R", "B2"]);
    // The default of `h` is `h2`, whose default is `A1`: with the source
    // `A2` the domain is `A`, so the step exits `A2` and enters `A1` and
    // nothing else. A domain of `P` would leave the same configuration,
    // since `R` lies outside `P`, but would exit and enter `A` again.
    let step = send(&ir, &cfg, "e");
    assert_eq!(
        logged(&ir, &step),
        [exit("A2", "A2 out"), entry("A1", "A1 in")]
    );
    let cfg = step.configuration;
    assert_eq!(active(&cfg), ["Z", "P", "A", "A1", "R", "B2"]);
    assert!(is_legal(&ir, &cfg), "{cfg:?}");
}

#[test]
fn a_through_history_row_whose_defaults_name_each_other_ends() {
    let ir = with_defaults_in_a_cycle(
        r#"<state id="p">
             <history id="h1"><transition target="h2"/></history>
             <history id="h2"><transition target="h1"/></history>
             <state id="a"/>
             <state id="b"><transition event="go" target="h1"/></state>
           </state>"#,
        "b",
    );
    let (refused, took) = within_a_minute("defaults naming each other from inside", move || {
        let cfg = start(&ir);
        assert_eq!(active(&cfg), ["p", "b"]);
        step(&ir, &cfg, &Event::new("go"), &env()).map(|r| r.configuration)
    });
    println!("refused in {took:?}");
    // The replacement of `h1` ends with no state, and the stored entry holds
    // no state below the domain `p`: the step would exit `b` and enter
    // nothing, leaving `p` without an active child, so it is refused. The
    // full tier refuses the IR.
    assert!(
        matches!(&refused, Err(StepError::IllegalEntry { state: Some(s), .. }) if s == "p"),
        "{refused:?}"
    );
}

// ── A first resume into a history state ──────────────────────────────────────

/// `main` (entered at `a`, paused on `PAUSE`) holds the history state `hist`
/// of `kind`, whose content is `default`, and `a` and `b`; the chart starts
/// in `paused`, whose `RESUME` enters `hist`.
fn paused_first(kind: &str, default: &str) -> ResolvedChart {
    lower(
        &format!(
            r#"<state id="main" initial="a">
                 <history id="hist" type="{kind}">{default}</history>
                 <state id="a"/>
                 <state id="b"/>
                 <transition event="PAUSE" target="paused"/>
               </state>
               <state id="paused"><transition event="RESUME" target="hist"/></state>"#
        ),
        "paused",
    )
}

#[test]
fn a_first_resume_into_a_history_without_a_default_enters_the_parents_initial_child() {
    for kind in ["shallow", "deep"] {
        let ir = paused_first(kind, "");
        let resumed = drive(&ir, &["RESUME"]);
        assert_eq!(active(&resumed), ["main", "a"], "{kind}");
    }
}

#[test]
fn a_written_history_default_is_entered_and_its_content_runs_once() {
    for kind in ["shallow", "deep"] {
        let ir = paused_first(
            kind,
            r#"<transition target="b"><log label="defaulted"/></transition>"#,
        );
        let resumed = send(&ir, &start(&ir), "RESUME");
        assert_eq!(active(&resumed.configuration), ["main", "b"], "{kind}");
        let ran = logged(&ir, &resumed)
            .into_iter()
            .filter(|(_, _, label)| label == "defaulted")
            .count();
        assert_eq!(ran, 1, "{kind}");
    }
}

#[cfg(feature = "xstate")]
#[test]
fn an_imported_xstate_history_resumes_its_parents_initial_or_its_target() {
    for kind in ["shallow", "deep"] {
        for (target, entered) in [("", "a"), (r#","target":"b""#, "b")] {
            let json = format!(
                r##"{{"id":"m","initial":"paused","states":{{
                     "main":{{"initial":"a","on":{{"PAUSE":"paused"}},"states":{{
                       "hist":{{"type":"history","history":"{kind}"{target}}},
                       "a":{{}},
                       "b":{{}}}}}},
                     "paused":{{"on":{{"RESUME":"#m.main.hist"}}}}}}}}"##
            );
            let chart = scxml::parse_xstate(&json).expect("the machine imports");
            let ir = resolve(&chart).expect("the machine resolves");
            let resumed = drive(&ir, &["RESUME"]);
            assert_eq!(active(&resumed), ["main", entered], "{kind} {target}");
        }
    }
}

// ── No history state in a run of the two history charts ──────────────────────

/// Whether every active state of `cfg` is a state of `ir` that is not a
/// history state, and every active state with no active child is atomic or
/// final.
fn holds_no_history_and_atomic_leaves(ir: &ResolvedChart, cfg: &Configuration) -> bool {
    cfg.active.iter().all(|name| {
        let Some(at) = ir.state_id(name) else {
            return false;
        };
        let state = &ir.states[at.index()];
        let leaf = !state
            .children
            .iter()
            .any(|k| cfg.is_active(&ir.states[k.index()].id));
        match state.kind {
            StateKind::History(_) => false,
            StateKind::Atomic | StateKind::Final => true,
            StateKind::Compound | StateKind::Parallel => !leaf,
        }
    })
}

#[test]
fn no_run_of_the_two_history_charts_holds_a_history_state() {
    // A compound state whose initial names a history state, and history
    // states with no default transition entered with nothing recorded.
    let initial_history = lower(
        r#"<state id="p" initial="h0">
             <history id="h0"/>
             <history id="h1"/>
             <history id="h2" type="deep"/>
             <parallel id="w">
               <state id="r0"><state id="c0"/></state>
               <state id="r1"><state id="c1"/></state>
               <state id="r2"><state id="c2"/></state>
             </parallel>
             <transition event="out" target="x"/>
           </state>
           <state id="x"><transition event="back" target="p"/></state>"#,
        "p",
    );
    let bare_history = lower(
        r#"<state id="x">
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
           </state>"#,
        "x",
    );
    let script = [
        "go", "next", "out", "deep", "next", "next", "out", "go", "back", "out", "back", "next",
        "out", "deep",
    ];
    for (name, ir) in [
        ("initial_history", initial_history),
        ("bare_history", bare_history),
    ] {
        let mut cfg = start(&ir);
        assert!(
            holds_no_history_and_atomic_leaves(&ir, &cfg),
            "{name} at the start: {cfg:?}"
        );
        for event in script {
            cfg = send(&ir, &cfg, event).configuration;
            assert!(
                holds_no_history_and_atomic_leaves(&ir, &cfg),
                "{name} after {event}: {cfg:?}"
            );
        }
    }
}

// ── The check against the shared table of hostile charts ─────────────────────

#[test]
fn try_new_admits_the_structure_of_every_full_tier_row() {
    let rows: Vec<hostile_ir::Hostile> = hostile_ir::hostile()
        .into_iter()
        .filter(|row| row.tier == hostile_ir::Tier::Full)
        .collect();
    assert!(!rows.is_empty());
    println!("{} full-tier rows", rows.len());
    for row in &rows {
        assert!(
            Machine::try_new(&row.chart).is_ok(),
            "{}: {:?}",
            row.what,
            Machine::try_new(&row.chart).err()
        );
    }
}

/// A chart of `n` states, each the parent of the next, with true depths.
fn parent_chain(n: usize) -> ResolvedChart {
    let mut ir = lower(r#"<state id="s"/>"#, "s");
    let template = ir.states[0].clone();
    let at = |i: usize| StateId::new(u32::try_from(i).expect("a position"));
    ir.states = (0..n)
        .map(|i| {
            let mut s = template.clone();
            s.id = format!("s{i}").into();
            s.parent = i.checked_sub(1).map(at);
            s.depth = u32::try_from(i).expect("a depth");
            if i + 1 < n {
                s.kind = StateKind::Compound;
                s.children = vec![at(i + 1)];
                s.initial = vec![at(i + 1)];
            }
            s
        })
        .collect();
    ir.initial = vec![at(0)];
    ir
}

/// The shared table holds a chain one state past the depth limit; a chain
/// of 100,000 is refused at the same state, before any walk takes time in
/// its length.
#[test]
fn a_parent_chain_of_a_hundred_thousand_states_is_refused_within_a_minute() {
    let ir = parent_chain(100_000);
    let (answer, took) = within_a_minute("a parent chain of 100,000", move || {
        Machine::try_new(&ir).err()
    });
    println!("a parent chain of 100,000: refused in {took:?}");
    assert_eq!(
        answer,
        Some(IrError::TooDeep {
            state: StateId::new(65),
            limit: 64,
        })
    );
}

/// The shared table refuses an empty chart initial; one that names a state
/// past the table is refused by the same rule.
#[test]
fn a_chart_initial_past_the_states_is_refused() {
    let mut ir = example("history_modes");
    ir.initial = vec![StateId::new(
        u32::try_from(ir.states.len()).expect("a position"),
    )];
    assert_eq!(
        Machine::try_new(&ir).err(),
        Some(IrError::Initial { state: None })
    );
}

// ── Where initial content runs ───────────────────────────────────────────────

/// `out` enters `p` on `go`, `p`'s initial child `a` on `to_a`, and `p`'s
/// history `h`, which writes no transition, on `to_h`. `p`'s `<initial>`
/// logs `init`; `p` and `a` log their ids on entry.
const INITIAL_CONTENT: &str = r#"<state id="out">
       <transition event="go" target="p"/>
       <transition event="to_a" target="a"/>
       <transition event="to_h" target="h"/>
   </state>
   <state id="p">
       <onentry><log label="p"/></onentry>
       <initial><transition target="a"><log label="init"/></transition></initial>
       <history id="h"/>
       <state id="a"><onentry><log label="a"/></onentry></state>
   </state>"#;

#[test]
fn initial_content_runs_after_the_parents_entry_and_before_the_childs() {
    // Appendix D, enterStates: "if statesForDefaultEntry.isMember(s):
    // executeContent(s.initial.transition)", after the state's onentry.
    let ir = lower(INITIAL_CONTENT, "out");
    let next = send(&ir, &start(&ir), "go");
    assert_eq!(active(&next.configuration), ["p", "a"]);
    assert_eq!(labels(&ir, &next.actions), ["p", "init", "a"]);
    let owners: Vec<(Phase, &str)> = next
        .actions
        .iter()
        .map(|a| (a.phase, a.state.as_str()))
        .collect();
    assert_eq!(
        owners,
        [
            (Phase::Entry, "p"),
            (Phase::Transition, "p"),
            (Phase::Entry, "a")
        ]
    );
}

#[test]
fn initial_content_runs_on_the_first_entry() {
    let ir = lower(INITIAL_CONTENT, "p");
    let first = initial(&ir, &env()).expect("initial");
    assert_eq!(active(&first.configuration), ["p", "a"]);
    assert_eq!(labels(&ir, &first.actions), ["p", "init", "a"]);
}

#[test]
fn a_transition_to_the_initial_child_runs_no_initial_content() {
    let ir = lower(INITIAL_CONTENT, "out");
    let next = send(&ir, &start(&ir), "to_a");
    assert_eq!(active(&next.configuration), ["p", "a"]);
    assert_eq!(labels(&ir, &next.actions), ["p", "a"]);
}

#[test]
fn a_history_without_a_transition_runs_no_initial_content() {
    let ir = lower(INITIAL_CONTENT, "out");
    let next = send(&ir, &start(&ir), "to_h");
    assert_eq!(active(&next.configuration), ["p", "a"]);
    assert_eq!(labels(&ir, &next.actions), ["p", "a"]);
}

#[test]
fn a_compound_whose_initial_names_its_history_runs_initial_then_history_content() {
    let ir = lower(
        r#"<state id="out"><transition event="go" target="p"/></state>
           <state id="p">
               <onentry><log label="p"/></onentry>
               <initial><transition target="h"><log label="init"/></transition></initial>
               <history id="h"><transition target="a"><log label="hist"/></transition></history>
               <state id="a"><onentry><log label="a"/></onentry></state>
           </state>"#,
        "out",
    );
    let next = send(&ir, &start(&ir), "go");
    assert_eq!(active(&next.configuration), ["p", "a"]);
    assert_eq!(labels(&ir, &next.actions), ["p", "init", "hist", "a"]);
}

#[test]
fn a_compound_initial_list_of_two_regions_enters_both_leaves() {
    let ir = lower(
        r#"<state id="c" initial="x2 y2">
               <parallel id="q">
                   <state id="x"><state id="x1"/><state id="x2"/></state>
                   <state id="y"><state id="y1"/><state id="y2"/></state>
               </parallel>
           </state>"#,
        "c",
    );
    assert_eq!(active(&start(&ir)), ["c", "q", "x", "x2", "y", "y2"]);
}

// ── The schema validator on extra properties ─────────────────────────────────

/// A schema-valued `additionalProperties` is checked against each property
/// the schema does not list, as a history record's values are.
#[test]
fn the_schema_validator_checks_extra_properties_against_their_schema() {
    use serde_json::json;
    let schema = json!({
        "type": "object",
        "properties": { "named": { "type": "string" } },
        "additionalProperties": { "type": "array", "items": { "type": "string" } }
    });
    let check = |doc: serde_json::Value| json_schema::errors(&schema, &doc);
    assert!(check(json!({ "named": "x", "h": ["a", "b"] })).is_empty());
    assert!(!check(json!({ "named": "x", "h": "a" })).is_empty());
    assert!(!check(json!({ "h": [1] })).is_empty());
    assert!(!check(json!({ "named": ["a"] })).is_empty());
}

// ── A failing quorum ─────────────────────────────────────────────────────────

/// A quorum whose answer fails is refused as a guard failure that names no
/// guard: the guard held, and asking a quorum is not evaluating a guard.
#[test]
fn a_failing_quorum_names_no_guard() {
    let ir = lower_ext(
        r#"<state id="a"><transition event="go" cond="ok" target="b" gnomes:quorum="2"/></state>
           <state id="b"/>"#,
        "a",
    );
    let machine = machine(&ir);
    let guards = guard_fn(
        |_, _, _| Ok(true),
        |_, _, _| Err(GuardError::new("the approvals are not readable")),
    );
    let env = Env::new(&guards);
    let at = machine.initial(&env).expect("initial").configuration;
    let refused = machine
        .step(&at, &Event::new("go"), &env)
        .expect_err("the quorum fails");
    assert!(
        matches!(
            refused,
            StepError::Guard {
                transition,
                guard: None,
                ..
            } if transition == TransitionId::new(0)
        ),
        "{refused:?}"
    );
    assert!(matches!(
        machine.fire(&at, TransitionId::new(0), &env),
        Err(StepError::Guard { guard: None, .. })
    ));
}

/// A parallel state of two regions, one with a deep history, beside a
/// top-level `done`: enough to step through history records and a halt.
fn held_chart() -> ResolvedChart {
    lower(
        r#"<parallel id="p">
             <state id="left" initial="l1">
               <history id="lh" type="deep"/>
               <state id="l1"><transition event="next" target="l2"/></state>
               <state id="l2"><transition event="next" target="l1"/></state>
             </state>
             <state id="right" initial="r1">
               <state id="r1"><transition event="next" target="r2"/></state>
               <state id="r2"><transition event="stop" target="done"/></state>
             </state>
           </parallel>
           <final id="done"/>"#,
        "p",
    )
}

#[test]
fn a_step_from_a_held_configuration_gives_the_step_from_its_ids() {
    let ir = held_chart();
    let machine = Machine::try_new(&ir).expect("admitted");
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let first = machine.initial(&env).expect("initial");
    let held_first = machine.initial_held(&env).expect("initial");
    assert_eq!(
        machine.configuration_of(&held_first.held).expect("its own"),
        first.configuration
    );
    let mut at = first.configuration;
    let mut held = held_first.held;
    for name in ["next", "next", "other", "stop", "next"] {
        let event = Event::new(name);
        let step = machine.step(&at, &event, &env).expect("step");
        let held_step = machine.step_held(held, &event, &env).expect("held step");
        assert_eq!(held_step.actions, step.actions, "{name}");
        assert_eq!(held_step.outcome, step.outcome, "{name}");
        assert_eq!(held_step.halted, step.halted, "{name}");
        assert_eq!(held_step.blocked, step.blocked, "{name}");
        assert_eq!(held_step.microsteps, step.microsteps, "{name}");
        assert_eq!(held_step.fired(), step.fired(), "{name}");
        assert_eq!(
            machine.configuration_of(&held_step.held).expect("its own"),
            step.configuration,
            "{name}"
        );
        assert_eq!(
            machine.snapshot_of(&held_step.held).expect("its own"),
            machine.snapshot(&step.configuration).expect("checked"),
            "{name}"
        );
        at = step.configuration;
        held = held_step.held;
    }
    assert_eq!(at.active, ["done"]);
}

#[test]
fn a_held_configuration_is_read_by_the_machine_that_checked_it_alone() {
    let ir = held_chart();
    let machine = Machine::try_new(&ir).expect("admitted");
    let other = Machine::try_new(&ir).expect("admitted");
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let at = machine.initial(&env).expect("initial").configuration;
    let held = machine.hold(&at).expect("checked");
    for refusal in [
        other.configuration_of(&held).map(|_| ()),
        other.snapshot_of(&held).map(|_| ()),
        other
            .step_held(held.clone(), &Event::new("next"), &env)
            .map(|_| ()),
    ] {
        assert!(
            matches!(refusal, Err(StepError::Configuration { state: None, .. })),
            "{refusal:?}"
        );
    }
    assert!(machine.step_held(held, &Event::new("next"), &env).is_ok());
}

#[test]
fn a_snapshot_is_held_with_the_refusals_of_restore_and_check() {
    let ir = held_chart();
    let machine = Machine::try_new(&ir).expect("admitted");
    let guards = guards_by_text(|_| true, |_| true);
    let env = Env::new(&guards);
    let at = machine.initial(&env).expect("initial").configuration;
    let snapshot = machine.snapshot(&at).expect("checked");
    let held = machine.hold_snapshot(&snapshot).expect("its own chart");
    assert_eq!(machine.configuration_of(&held).expect("its own"), at);
    let mut foreign = snapshot.clone();
    foreign.fingerprint_version = scxml::FINGERPRINT_VERSION.wrapping_sub(1);
    assert!(matches!(
        machine.hold_snapshot(&foreign),
        Err(StepError::SnapshotMismatch { .. })
    ));
    let mut orphan = snapshot;
    orphan.active.retain(|id| id != "p");
    assert!(matches!(
        machine.hold_snapshot(&orphan),
        Err(StepError::Configuration { .. })
    ));
}

#[test]
fn a_chart_the_full_check_refuses_holds_no_configuration() {
    // The entry set of `assign` names two siblings: a derived field that
    // disagrees with the primary ones, which the structural tier admits. A
    // step taking it would give `working` two active children and is
    // refused. Each call that holds a configuration refuses the chart with
    // the full check's refusal.
    let base = example("history_modes");
    let at = |name: &str| base.state_id(name).expect("a state of the example");
    let mut ir = base.clone();
    let assign = row_on(&ir, "assign");
    ir.transitions[assign].exit_entry.entry = vec![at("gathering"), at("analysis")];
    let refusal = ir.check().expect_err("the full tier refuses it");
    let machine = Machine::try_new(&ir).expect("the structural tier admits it");
    let env = env();
    let start = machine.initial(&env).expect("initial").configuration;
    let refused = machine.step(&start, &Event::new("assign"), &env);
    assert!(
        matches!(&refused, Err(StepError::IllegalEntry { state: Some(s), .. }) if s == "working"),
        "{refused:?}"
    );
    let snapshot = machine.snapshot(&start).expect("checked");
    for held in [
        machine.initial_held(&env).map(|_| ()),
        machine.hold(&start).map(|_| ()),
        machine.hold_snapshot(&snapshot).map(|_| ()),
    ] {
        assert_eq!(held, Err(StepError::Ir(refusal.clone())));
    }
}

#[test]
fn a_refused_first_entry_is_named_as_the_first_entry() {
    // The stored first entry names both top-level states, which the
    // structural tier admits. The first entry has no transitions, so its
    // refusal names it as the first entry.
    let mut ir = lower(r#"<state id="a"/><state id="b"/>"#, "a");
    let both = ["a", "b"].map(|name| ir.state_id(name).expect("a state of the chart"));
    ir.initial_entry.entry = both.to_vec();
    let machine = Machine::try_new(&ir).expect("the structural tier admits it");
    let refused = machine.initial(&env()).map(|r| r.configuration);
    assert!(
        matches!(&refused, Err(StepError::IllegalEntry { transitions, state: None, .. }) if transitions.is_empty()),
        "{refused:?}"
    );
    let text = refused.map_err(|e| e.to_string()).expect_err("refused");
    assert!(
        text.starts_with("the first entry enters a configuration that is not legal: "),
        "{text}"
    );
}

/// An evaluator whose guard holds when the state its text names is active,
/// asked through the context, and which keeps whether that answer agreed
/// with the configuration's.
struct ActiveByContext {
    agreed: Mutex<Vec<(String, bool, bool)>>,
}

impl GuardEvaluator for ActiveByContext {
    fn holds(&self, _: GuardId, text: &str, ctx: &GuardContext<'_>) -> Result<bool, GuardError> {
        let answer = ctx.is_active(text);
        let by_ids = ctx.configuration().is_active(text);
        if let Ok(mut agreed) = self.agreed.lock() {
            agreed.push((text.to_string(), answer, by_ids));
        }
        Ok(answer)
    }

    fn quorum_met(
        &self,
        _: TransitionId,
        _: u32,
        _: &GuardContext<'_>,
    ) -> Result<bool, GuardError> {
        Ok(true)
    }
}

#[test]
fn a_guard_context_tells_an_active_state_as_its_configuration_does() {
    // `go` from `a` asks whether `b`, inactive in the other region, then
    // `x`, active, and an unknown id are active; each answer through the
    // context equals the configuration's, and so does that of a context
    // built by `new`.
    let ir = lower(
        r#"<parallel id="p">
             <state id="r" initial="a">
               <state id="a">
                 <transition event="go" cond="b" target="c"/>
                 <transition event="go" cond="x" target="c"/>
                 <transition event="go" cond="nowhere" target="c"/>
               </state>
               <state id="c"/>
             </state>
             <state id="s" initial="x"><state id="x"/><state id="b"/></state>
           </parallel>"#,
        "p",
    );
    let machine = Machine::try_new(&ir).expect("admitted");
    let asking = ActiveByContext {
        agreed: Mutex::new(Vec::new()),
    };
    let env = Env::new(&asking);
    let start = machine.initial(&env).expect("initial").configuration;
    let next = machine.step(&start, &Event::new("go"), &env).expect("go");
    assert!(next.configuration.is_active("c"));
    let asked = asking.agreed.lock().expect("unpoisoned").clone();
    assert_eq!(
        asked,
        [
            ("b".to_string(), false, false),
            ("x".to_string(), true, true)
        ]
    );
    let built = GuardContext::new(None, &start, TransitionId::new(0), StateId::new(0), None);
    for id in ["p", "a", "b", "x", "nowhere"] {
        assert_eq!(built.is_active(id), start.is_active(id), "{id}");
    }
}

#[test]
fn a_lean_step_gives_what_a_step_gives_but_its_microsteps() {
    // `go` from `a` is held back under `no` and taken to `b`, whose eventless
    // row raises `next` on its way to `c`, which `next` takes to the final
    // state `d`. The step records three microsteps; the lean step records
    // none and gives the same configuration, actions, outcome, halted state
    // and blocked rows.
    let ir = lower(
        r#"<state id="a">
             <transition event="go" cond="no" target="d"/>
             <transition event="go" target="b"/>
           </state>
           <state id="b"><transition target="c"><raise event="next"/></transition></state>
           <state id="c"><onentry><log expr="'c'"/></onentry><transition event="next" target="d"/></state>
           <final id="d"/>"#,
        "a",
    );
    let machine = machine(&ir);
    let evaluator = guards_by_text(|text: &str| text != "no", |_| true);
    let env = Env::new(&evaluator);
    let at = start(&ir);
    let recorded = machine.step(&at, &Event::new("go"), &env).expect("step");
    let lean = machine
        .step_lean(&at, &Event::new("go"), &env)
        .expect("lean step");
    assert_eq!(recorded.microsteps.len(), 3, "{:?}", recorded.microsteps);
    assert_eq!(lean.configuration, recorded.configuration);
    assert_eq!(lean.actions, recorded.actions);
    assert_eq!(lean.outcome, recorded.outcome);
    assert_eq!(lean.halted, recorded.halted);
    assert_eq!(lean.blocked, recorded.blocked);
    assert!(lean.fired());
    assert!(lean.halted.is_some());
}

// ── Guard errors taken as false ──────────────────────────────────────────────

/// Guards that fail for the text `bad` and hold otherwise, and quorums that
/// fail when `quorums_fail`, else are met.
fn failing_bad(quorums_fail: bool) -> impl GuardEvaluator + Sync {
    guard_fn(
        |_, text: &str, _| match text {
            "bad" => Err(GuardError::new("unreadable")),
            _ => Ok(true),
        },
        move |_, _, _| {
            if quorums_fail {
                Err(GuardError::new("unreadable"))
            } else {
                Ok(true)
            }
        },
    )
}

/// The limits of the standard mode, in which a guard error counts as false.
fn standard() -> Limits {
    Limits::default().with_guard_errors_as_false(true)
}

#[test]
fn the_default_limits_refuse_a_guard_error() {
    assert!(!Limits::default().guard_errors_as_false());
    assert!(standard().guard_errors_as_false());
    assert!(
        !standard()
            .with_guard_errors_as_false(false)
            .guard_errors_as_false()
    );
}

#[test]
fn a_guard_error_counts_as_false_and_queues_error_execution_in_the_standard_mode() {
    // The failing row is skipped for the next one, recorded as blocked by
    // its guard, and the chart's own error transition takes the event in
    // the same macrostep.
    let ir = lower(
        r#"<state id="review">
             <transition event="approve" cond="bad" target="approved"/>
             <transition event="approve" target="rejected"/>
           </state>
           <state id="approved"/>
           <state id="rejected"><transition event="error.execution" target="failed"/></state>
           <state id="failed"/>"#,
        "review",
    );
    let machine = machine(&ir);
    let guards = failing_bad(false);
    let env = Env::new(&guards).with_limits(standard());
    let at = machine.initial(&env).expect("initial").configuration;
    let result = machine
        .step(&at, &Event::new("approve"), &env)
        .expect("a guard error is no refusal in the standard mode");
    assert_eq!(active(&result.configuration), ["failed"]);
    assert_eq!(result.outcome, Outcome::Taken);
    assert_eq!(microstep_events(&result), ["approve", "error.execution"]);
    assert_eq!(
        result.blocked,
        [Blocked::Guard {
            transition: TransitionId::new(0),
            guard: GuardId::new(0),
        }]
    );
    // The default refuses the same step.
    let refused = machine
        .step(&at, &Event::new("approve"), &Env::new(&guards))
        .expect_err("the default refuses a guard error");
    assert!(matches!(refused, StepError::Guard { .. }), "{refused:?}");
}

#[test]
fn a_guard_error_on_an_event_that_enables_nothing_else_is_still_handled() {
    let ir = lower(
        r#"<state id="a">
             <transition event="go" cond="bad" target="b"/>
             <transition event="error.execution" target="e"/>
           </state>
           <state id="b"/>
           <state id="e"/>"#,
        "a",
    );
    let machine = machine(&ir);
    let guards = failing_bad(false);
    let env = Env::new(&guards).with_limits(standard());
    let at = machine.initial(&env).expect("initial").configuration;
    let result = machine.step(&at, &Event::new("go"), &env).expect("step");
    assert_eq!(result.outcome, Outcome::NoTransition);
    assert_eq!(active(&result.configuration), ["e"]);
    let lean = machine
        .step_lean(&at, &Event::new("go"), &env)
        .expect("lean step");
    assert_eq!(lean.configuration, result.configuration);
    // Through begin and resume: the event enables nothing, and the error
    // waits in the queue the resume takes.
    let micro = machine.begin(&at, &Event::new("go"), &env).expect("begin");
    assert_eq!(micro.outcome(), Outcome::NoTransition);
    let next = machine
        .resume(micro, &[], &env)
        .expect("resume")
        .expect("the error transition is a microstep");
    assert_eq!(active(next.configuration()), ["e"]);
    assert!(machine.resume(next, &[], &env).expect("resume").is_none());
}

/// A chart whose `go` row with a failing guard loses to one that enters a
/// compound state straight into its final child, raising `r`: the microstep
/// queues `r` and `done.state.p`, and the error comes before both.
const ERROR_FIRST: &str = r#"<state id="a">
       <transition event="go" cond="bad" target="x"/>
       <transition event="go" target="p"><raise event="r"/></transition>
     </state>
     <state id="p" initial="f">
       <final id="f"/>
       <transition event="error.execution" target="e"/>
       <transition event="done.state.p" target="d"/>
       <transition event="r" target="rr"/>
     </state>
     <state id="x"/>
     <state id="e"/>
     <state id="d"/>
     <state id="rr"/>"#;

#[test]
fn a_guard_error_is_queued_ahead_of_what_the_chosen_microstep_queues() {
    let ir = lower(ERROR_FIRST, "a");
    let machine = machine(&ir);
    let guards = failing_bad(false);
    let env = Env::new(&guards).with_limits(standard());
    let at = machine.initial(&env).expect("initial").configuration;
    let result = machine.step(&at, &Event::new("go"), &env).expect("step");
    assert_eq!(active(&result.configuration), ["e"]);
    assert_eq!(microstep_events(&result), ["go", "error.execution"]);
    // An event the caller reports raised after the first action of the
    // microstep comes after the error as well.
    let micro = machine.begin(&at, &Event::new("go"), &env).expect("begin");
    let reported = [Raised {
        after: 0,
        event: Event::new("q"),
    }];
    let next = machine
        .resume(micro, &reported, &env)
        .expect("resume")
        .expect("a microstep");
    assert_eq!(active(next.configuration()), ["e"]);
    assert_eq!(
        next.microstep().and_then(|m| m.event.as_ref()),
        Some(&Event::new("error.execution"))
    );
}

#[test]
fn a_failing_eventless_guard_after_the_last_microstep_is_handled_in_the_same_macrostep() {
    let ir = lower(
        r#"<state id="a"><transition event="go" target="b"/></state>
           <state id="b">
             <transition cond="bad" target="c"/>
             <transition event="error.execution" target="e"/>
           </state>
           <state id="c"/>
           <state id="e"/>"#,
        "a",
    );
    let machine = machine(&ir);
    let guards = failing_bad(false);
    let env = Env::new(&guards).with_limits(standard());
    let at = machine.initial(&env).expect("initial").configuration;
    let result = machine.step(&at, &Event::new("go"), &env).expect("step");
    assert_eq!(active(&result.configuration), ["e"]);
    assert_eq!(microstep_events(&result), ["go", "error.execution"]);
    let micro = machine.begin(&at, &Event::new("go"), &env).expect("begin");
    assert_eq!(active(micro.configuration()), ["b"]);
    let next = machine
        .resume(micro, &[], &env)
        .expect("resume")
        .expect("the error is taken before the macrostep ends");
    assert_eq!(active(next.configuration()), ["e"]);
    assert!(machine.resume(next, &[], &env).expect("resume").is_none());
}

#[test]
fn a_guard_that_keeps_failing_is_refused_at_the_microstep_bound() {
    // An eventless row whose guard fails queues an error at each selection,
    // and nothing takes it.
    let eventless = lower(
        r#"<state id="a"><transition cond="bad" target="b"/></state><state id="b"/>"#,
        "a",
    );
    let guards = failing_bad(false);
    let env = Env::new(&guards).with_limits(standard().with_max_microsteps(10));
    let refused = machine(&eventless)
        .initial(&env)
        .expect_err("a guard that keeps failing does not settle");
    assert!(
        matches!(refused, StepError::Livelock { bound: 10, .. }),
        "{refused:?}"
    );
    // An error row whose own guard fails queues the next error.
    let on_errors = lower(
        r#"<state id="a">
             <transition event="go" cond="bad" target="b"/>
             <transition event="error.execution" cond="bad" target="b"/>
           </state>
           <state id="b"/>"#,
        "a",
    );
    let machine = machine(&on_errors);
    let at = machine.initial(&env).expect("initial").configuration;
    let refused = machine
        .step(&at, &Event::new("go"), &env)
        .expect_err("errors that keep failing do not settle");
    assert!(
        matches!(refused, StepError::Livelock { bound: 10, .. }),
        "{refused:?}"
    );
    // At the default bound as well.
    let env = Env::new(&guards).with_limits(standard());
    let refused = machine
        .step(&at, &Event::new("go"), &env)
        .expect_err("errors that keep failing do not settle");
    assert!(
        matches!(refused, StepError::Livelock { bound, .. } if bound == Limits::default().max_microsteps()),
        "{refused:?}"
    );
}

#[test]
fn a_quorum_error_counts_as_an_unmet_quorum_in_the_standard_mode() {
    let ir = lower_ext(
        r#"<state id="a">
             <transition event="go" target="b" gnomes:quorum="2"/>
             <transition event="go" target="c"/>
             <transition event="error.execution" target="e"/>
           </state>
           <state id="b"/>
           <state id="c"><transition event="error.execution" target="e"/></state>
           <state id="e"/>"#,
        "a",
    );
    let machine = machine(&ir);
    let guards = failing_bad(true);
    let env = Env::new(&guards).with_limits(standard());
    let at = machine.initial(&env).expect("initial").configuration;
    let result = machine.step(&at, &Event::new("go"), &env).expect("step");
    assert_eq!(active(&result.configuration), ["e"]);
    assert_eq!(microstep_events(&result), ["go", "error.execution"]);
    assert_eq!(
        result.blocked,
        [Blocked::Quorum {
            transition: TransitionId::new(0),
            required: 2,
        }]
    );
}

#[test]
fn available_diagnose_and_fire_take_a_guard_error_as_false_in_the_standard_mode() {
    let ir = lower(
        r#"<state id="a">
             <transition event="go" cond="bad" target="b"/>
             <transition event="go" target="c"/>
           </state>
           <state id="b"/>
           <state id="c"/>"#,
        "a",
    );
    let machine = machine(&ir);
    let guards = failing_bad(false);
    let env = Env::new(&guards).with_limits(standard());
    let at = machine.initial(&env).expect("initial").configuration;
    let blocked = Blocked::Guard {
        transition: TransitionId::new(0),
        guard: GuardId::new(0),
    };
    let rows = machine.available(&at, &env).expect("available");
    assert_eq!(rows[0].verdict, Verdict::Blocked(blocked));
    assert_eq!(rows[1].verdict, Verdict::Holds);
    let diagnosis = machine
        .diagnose(&at, &Event::new("go"), &env)
        .expect("diagnose");
    assert!(diagnosis.fires);
    assert_eq!(diagnosis.blocked, [blocked]);
    assert_eq!(
        machine.fire(&at, TransitionId::new(0), &env),
        Err(StepError::Blocked {
            transition: TransitionId::new(0)
        })
    );
    // The default refuses each.
    let plain = Env::new(&guards);
    assert!(matches!(
        machine.available(&at, &plain),
        Err(StepError::Guard { .. })
    ));
    assert!(matches!(
        machine.fire(&at, TransitionId::new(0), &plain),
        Err(StepError::Guard { .. })
    ));
}

#[test]
fn diagnose_queues_nothing_for_a_guard_error_in_the_standard_mode() {
    // A run that holds no room for an internal event: a step queues
    // `error.execution` and is refused at the bound, but a diagnosis takes
    // no step and answers the failing row as blocked.
    let ir = lower(
        r#"<state id="a">
             <transition event="go" cond="bad" target="b"/>
             <transition event="go" target="c"/>
           </state>
           <state id="b"/>
           <state id="c"/>"#,
        "a",
    );
    let machine = machine(&ir);
    let guards = failing_bad(false);
    let env = Env::new(&guards).with_limits(standard().with_max_queued_events(0));
    let at = machine.initial(&env).expect("initial").configuration;
    let diagnosis = machine
        .diagnose(&at, &Event::new("go"), &env)
        .expect("a diagnosis queues no event");
    assert!(diagnosis.fires);
    assert_eq!(
        diagnosis.blocked,
        [Blocked::Guard {
            transition: TransitionId::new(0),
            guard: GuardId::new(0),
        }]
    );
    assert_eq!(
        machine.step(&at, &Event::new("go"), &env).map(|_| ()),
        Err(StepError::TooManyQueuedEvents { bound: 0 })
    );
}

// ── The order of the content of the transitions one microstep takes ─────────

/// A parallel state `P` whose targetless `go`, written before region `a`,
/// is taken with the `go` of `a1`, which `a` holds: `b1` has no `go` of its
/// own and selects `P`'s. Each transition logs the name of its source.
const CONTENT_BEFORE_REGION: &str = r#"<parallel id="P">
       <transition event="go"><log label="P"/></transition>
       <state id="a"><state id="a1"><transition event="go"><log label="a"/></transition></state></state>
       <state id="b"><state id="b1"/></state>
   </parallel>"#;

/// The same chart with `P`'s transition written after both regions.
const CONTENT_AFTER_REGIONS: &str = r#"<parallel id="P">
       <state id="a"><state id="a1"><transition event="go"><log label="a"/></transition></state></state>
       <state id="b"><state id="b1"/></state>
       <transition event="go"><log label="P"/></transition>
   </parallel>"#;

#[test]
fn the_content_of_a_microsteps_transitions_runs_in_their_document_order() {
    // Section 3.13: "It MUST then execute the executable content contained
    // in the transitions in document order." `a1` selects its own `go`
    // first and `b1` selects `P`'s, which is written first.
    let ir = lower(CONTENT_BEFORE_REGION, "P");
    let next = send(&ir, &start(&ir), "go");
    assert_eq!(active(&next.configuration), ["P", "a", "a1", "b", "b1"]);
    assert_eq!(labels(&ir, &next.actions), ["P", "a"]);
    let taken: Vec<&str> = next.microsteps[0]
        .transitions
        .iter()
        .map(|&t| {
            ir.states[ir.transitions[t.index()].source.index()]
                .id
                .as_str()
        })
        .collect();
    assert_eq!(
        taken,
        ["a1", "P"],
        "the microstep lists the transitions in selection order"
    );
}

/// The mirror of `CONTENT_BEFORE_REGION`: `a1` has no `go` and selects `P`'s,
/// written after region `b`, whose `b1` takes its own.
const CONTENT_AFTER_REGION: &str = r#"<parallel id="P">
       <state id="a"><state id="a1"/></state>
       <state id="b"><state id="b1"><transition event="go"><log label="b"/></transition></state></state>
       <transition event="go"><log label="P"/></transition>
   </parallel>"#;

#[test]
fn the_content_runs_in_document_order_where_the_outer_transition_is_selected_first() {
    // `a1` selects `P`'s `go` before `b1` selects its own, but `b1`'s is
    // written first, so its content runs first.
    let ir = lower(CONTENT_AFTER_REGION, "P");
    let next = send(&ir, &start(&ir), "go");
    assert_eq!(active(&next.configuration), ["P", "a", "a1", "b", "b1"]);
    assert_eq!(labels(&ir, &next.actions), ["b", "P"]);
    let taken: Vec<&str> = next.microsteps[0]
        .transitions
        .iter()
        .map(|&t| {
            ir.states[ir.transitions[t.index()].source.index()]
                .id
                .as_str()
        })
        .collect();
    assert_eq!(
        taken,
        ["P", "b1"],
        "the microstep lists the transitions in selection order"
    );
}

#[test]
fn the_content_runs_in_selection_order_where_document_order_agrees() {
    let ir = lower(CONTENT_AFTER_REGIONS, "P");
    let next = send(&ir, &start(&ir), "go");
    assert_eq!(labels(&ir, &next.actions), ["a", "P"]);
}

#[test]
fn a_targeted_transition_taken_with_a_targetless_one_runs_its_content_in_document_order() {
    // `a1`'s `go` exits nothing, so it conflicts with no transition and is
    // taken with `P`'s, which leaves `P` for `out`: the exits first, then
    // the content of `P`'s transition, written first, then `a1`'s.
    let ir = lower(
        r#"<parallel id="P">
               <transition event="go" target="out"><log label="P"/></transition>
               <state id="a"><state id="a1"><onexit><log label="exit a1"/></onexit>
                   <transition event="go"><log label="a"/></transition></state></state>
               <state id="b"><state id="b1"/></state>
           </parallel>
           <state id="out"/>"#,
        "P",
    );
    let next = send(&ir, &start(&ir), "go");
    assert_eq!(active(&next.configuration), ["out"]);
    assert_eq!(labels(&ir, &next.actions), ["exit a1", "P", "a"]);
}
